//! Quantum Key Distribution (QKD), Pluggable Hardware Entropy, and High-Throughput Key Pools
//! for Vernam (VRNM).
//!
//! Zero external crates, zero computational cryptography (no SHA, AES, RSA, ECDSA, or ChaCha).
//! All security rests on information-theoretic primitives:
//! - Pluggable hardware/OS true random entropy sources (`EntropySource`) with online health checks
//! - Standard ETSI GS QKD 014-style key delivery interface (`QkdKeyProvider`)
//! - Blazing-fast word-level (`u64`) 2-universal Toeplitz privacy amplification (`toeplitz_hash_u64`)
//! - Simulated BB84 + Weak/Vacuum Decoy-State QKD channel (`Bb84Channel`) with QBER eavesdropper
//!   detection (`qber > 0.11`) and Photon-Number-Splitting (PNS) decoy anomaly detection
//! - Pre-buffered multi-channel high-throughput OTP key pool (`BufferedQkdPool`) serving bursts at
//!   RAM speed with automatic background replenishment and volatile memory zeroization.

use std::error::Error;
use std::fmt;
use std::fs::{File, OpenOptions};
use std::io::{ErrorKind, Read};
use std::path::{Path, PathBuf};
use std::sync::atomic::{Ordering, compiler_fence};
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use std::sync::{Arc, Condvar, Mutex};
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use std::thread::JoinHandle;
use std::thread;
use std::time::{Duration, Instant};

#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
use crate::field::{add_mod, ct_eq_16, mul_mod, reduce, zeroize_u128};
use crate::field::{PRIME_P, fill_os_random, zeroize_slice};

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    )
))]
const UNIX_O_NOFOLLOW: i32 = 0o100000;

#[cfg(all(
    target_os = "linux",
    not(any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64"
    ))
))]
const UNIX_O_NOFOLLOW: i32 = 0o400000;

#[cfg(any(
    target_os = "macos",
    target_os = "freebsd",
    target_os = "openbsd",
    target_os = "netbsd",
    target_os = "dragonfly"
))]
const UNIX_O_NOFOLLOW: i32 = 0x0100;

#[cfg(all(
    unix,
    not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))
))]
const UNIX_O_NOFOLLOW: i32 = 0;

#[cfg(target_os = "linux")]
const UNIX_O_NONBLOCK: i32 = 0o4000;

#[cfg(any(
    target_os = "macos",
    target_os = "freebsd",
    target_os = "openbsd",
    target_os = "netbsd",
    target_os = "dragonfly"
))]
const UNIX_O_NONBLOCK: i32 = 0x0004;

#[cfg(all(
    unix,
    not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly"
    ))
))]
const UNIX_O_NONBLOCK: i32 = 0;

/// Maximum chunk size gated per continuous health-monitor call in [`HardwareQrngAdapter`] (`M-27`).
const QRNG_MAX_CHUNK_BYTES: usize = 4_096;
/// Wall-clock timeout for reading from a hardware QRNG character device (`M-27`).
const QRNG_READ_TIMEOUT: Duration = Duration::from_secs(5);

/// Shor-Preskill unconditional security QBER threshold for BB84 (11%).
pub const BB84_QBER_ABORT_THRESHOLD: f64 = 0.11;

/// Default privacy amplification block size in output bytes (256 bytes = 2048 bits).
/// Chunking large exchanges into independent Toeplitz blocks keeps L1 cache hot and
/// scales linearly O(N) while maintaining <= 2^-100 trace distance per block.
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
const PA_OUTPUT_BLOCK_BYTES: usize = 256;

/// Errors returned by QKD, entropy, privacy amplification, and key pool operations.
#[derive(Debug, Clone, PartialEq)]
pub enum QkdError {
    /// Failed to open or read from an entropy device.
    EntropyFailure(String),
    /// Hardware QRNG output failed online monobit or stuck-output health checks.
    EntropyHealthCheckFailed {
        ones: usize,
        total_bits: usize,
        reason: String,
    },
    /// Quantum Bit Error Rate exceeded the Shor-Preskill security bound.
    EavesdropperDetected { qber: f64, threshold: f64 },
    /// Decoy-state yield statistics indicate a Photon-Number-Splitting (PNS)
    /// or selective signal attenuation attack.
    DecoyAnomalyDetected {
        signal_yield: f64,
        decoy_yield: f64,
        ratio: f64,
    },
    /// Not enough sifted bits remained after QBER sampling and reconciliation.
    InsufficientSiftedBits { needed: usize, obtained: usize },
    /// Toeplitz seed slice was shorter than `raw_bits + out_bits - 1` bits.
    InsufficientSeedBits { needed: usize, provided: usize },
    /// Invalid configuration or argument supplied by caller.
    InvalidParameter(String),
    /// Buffered key pool could not satisfy the request (e.g., shut down).
    PoolExhausted { requested: usize, available: usize },
    /// Post-reconciliation universal Carter-Wegman confirmation tag failed (residual key mismatch).
    ReconciliationFailed(String),
    /// Requested QKD peer link is unavailable.
    PeerUnavailable(String),
}

impl fmt::Display for QkdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            QkdError::EntropyFailure(msg) => write!(f, "entropy source failure: {msg}"),
            QkdError::EntropyHealthCheckFailed {
                ones,
                total_bits,
                reason,
            } => write!(
                f,
                "entropy health check failed ({ones}/{total_bits} ones): {reason}"
            ),
            QkdError::EavesdropperDetected { qber, threshold } => write!(
                f,
                "eavesdropper detected: QBER {:.4} exceeds threshold {:.4}",
                qber, threshold
            ),
            QkdError::DecoyAnomalyDetected {
                signal_yield,
                decoy_yield,
                ratio,
            } => write!(
                f,
                "decoy-state PNS anomaly detected: Q_mu={:.5}, Q_nu={:.5}, normalized ratio={:.4}",
                signal_yield, decoy_yield, ratio
            ),
            QkdError::InsufficientSiftedBits { needed, obtained } => write!(
                f,
                "insufficient sifted bits: needed {needed}, obtained {obtained}"
            ),
            QkdError::InsufficientSeedBits { needed, provided } => write!(
                f,
                "insufficient Toeplitz seed bits: needed {needed}, provided {provided}"
            ),
            QkdError::InvalidParameter(msg) => write!(f, "invalid QKD parameter: {msg}"),
            QkdError::PoolExhausted {
                requested,
                available,
            } => write!(
                f,
                "QKD key pool exhausted: requested {requested} bytes, available {available} bytes"
            ),
            QkdError::ReconciliationFailed(msg) => {
                write!(f, "QKD post-reconciliation confirmation failed: {msg}")
            }
            QkdError::PeerUnavailable(peer) => write!(f, "QKD peer unavailable: {peer}"),
        }
    }
}

impl Error for QkdError {}

/// Volatile wipe for `u64` secret buffers so the compiler cannot elide zeroing.
#[inline(never)]
pub fn zeroize_u64_slice(buf: &mut [u64]) {
    for word in buf.iter_mut() {
        // SAFETY: `word` is a valid mutable reference to an initialized `u64`.
        unsafe { std::ptr::write_volatile(word, 0u64) };
    }
    compiler_fence(Ordering::SeqCst);
}

// ============================================================================
// 1. Pluggable Hardware Entropy Traits & Sources
// ============================================================================

/// Pluggable physical or OS entropy source for QKD bases, decoy choices, and OTP keys.
pub trait EntropySource {
    /// Fill `buf` completely with fresh random bytes.
    fn fill_random(&mut self, buf: &mut [u8]) -> Result<(), QkdError>;
}

/// Operating system entropy source reading `/dev/urandom` via `crate::field::fill_os_random`.
#[derive(Debug, Default, Clone, Copy)]
pub struct OsEntropySource;

impl OsEntropySource {
    /// Create a new OS entropy source backed by `/dev/urandom`.
    pub const fn new() -> Self {
        Self
    }
}

impl EntropySource for OsEntropySource {
    fn fill_random(&mut self, buf: &mut [u8]) -> Result<(), QkdError> {
        if buf.is_empty() {
            return Ok(());
        }
        fill_os_random(buf);
        Ok(())
    }
}

/// Summary statistics from an online entropy health check.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct EntropyHealthStats {
    pub total_bits: usize,
    pub ones: usize,
    pub ones_ratio: f64,
    pub z_score: f64,
}

/// Run NIST SP 800-90B + runs + lag-8/16 autocorrelation + distinct-byte + chi-square health
/// checks on a hardware RNG or composed OTP byte sample (H-08).
///
/// - Rejects samples of `>= 16` bytes with stuck output, `< 4` distinct bytes (`< 8` for `>= 32 B`),
///   or NIST SP 800-90B repetition count `>= 8` consecutive identical bytes.
/// - For samples of `>= 32` bytes (`256+` bits), verifies:
///   1. Monobit balance `|2 * ones - n| / sqrt(n) <= max_z_score`,
///   2. Wald-Wolfowitz bit runs z-score `<= max_z_score` (rejects `[0xAA, 0x55, ...]`),
///   3. Lag-8 and lag-16 bit autocorrelation z-scores `<= max_z_score`,
///   4. Byte frequency / Adaptive Proportion ceiling and Pearson chi-square (`len >= 512`).
pub fn check_entropy_health(
    data: &[u8],
    max_z_score: f64,
) -> Result<EntropyHealthStats, QkdError> {
    if !max_z_score.is_finite() || max_z_score <= 0.0 {
        return Err(QkdError::InvalidParameter(
            "max_z_score must be finite and > 0.0".into(),
        ));
    }
    let total_bits = data.len() * 8;
    if total_bits == 0 {
        return Ok(EntropyHealthStats {
            total_bits: 0,
            ones: 0,
            ones_ratio: 0.5,
            z_score: 0.0,
        });
    }

    let ones: usize = data.iter().map(|b| b.count_ones() as usize).sum();
    let ones_ratio = ones as f64 / total_bits as f64;
    let diff = (2.0 * ones as f64) - (total_bits as f64);
    let z_score = diff.abs() / (total_bits as f64).sqrt();

    if data.len() >= 16 {
        let first = data[0];
        if data.iter().all(|&b| b == first) {
            return Err(QkdError::EntropyHealthCheckFailed {
                ones,
                total_bits,
                reason: format!(
                    "stuck output detected: all {} bytes equal 0x{first:02x}",
                    data.len()
                ),
            });
        }
        // Distinct byte alphabet & NIST SP 800-90B Repetition Count Test (RCT).
        let mut counts = [0usize; 256];
        let mut run_len = 1usize;
        let mut prev = data[0];
        counts[prev as usize] += 1;
        for &b in &data[1..] {
            counts[b as usize] += 1;
            if b == prev {
                run_len += 1;
                if run_len >= 8 {
                    return Err(QkdError::EntropyHealthCheckFailed {
                        ones,
                        total_bits,
                        reason: format!(
                            "NIST SP 800-90B RCT failed: byte 0x{b:02x} repeated {run_len} times"
                        ),
                    });
                }
            } else {
                prev = b;
                run_len = 1;
            }
        }
        let distinct = counts.iter().filter(|&&c| c > 0).count();
        let min_distinct = if data.len() >= 32 { 8 } else { 4 };
        if distinct < min_distinct {
            return Err(QkdError::EntropyHealthCheckFailed {
                ones,
                total_bits,
                reason: format!(
                    "low byte alphabet: only {distinct} distinct byte values (< {min_distinct}) in {} bytes",
                    data.len()
                ),
            });
        }
        // M-27: NIST SP 800-90B Adaptive Proportion Test (APT): enforce fixed 512-byte windows
        // with cutoff 24 (never scale freq_limit to 25% of large buffers!).
        if data.len() >= 64 {
            if data.len() < 512 {
                let max_freq = counts.iter().copied().max().unwrap_or(0);
                let freq_limit = 16usize;
                if max_freq > freq_limit {
                    return Err(QkdError::EntropyHealthCheckFailed {
                        ones,
                        total_bits,
                        reason: format!(
                            "NIST SP 800-90B APT failed: max byte frequency {max_freq} > {freq_limit} in {} B",
                            data.len()
                        ),
                    });
                }
            } else {
                for win in data.chunks(512) {
                    if win.len() < 64 {
                        continue;
                    }
                    let mut wcounts = [0usize; 256];
                    for &b in win {
                        wcounts[b as usize] += 1;
                    }
                    let wmax = wcounts.iter().copied().max().unwrap_or(0);
                    let wlimit = if win.len() >= 256 { 24usize } else { 16usize };
                    if wmax > wlimit {
                        return Err(QkdError::EntropyHealthCheckFailed {
                            ones,
                            total_bits,
                            reason: format!(
                                "NIST SP 800-90B APT failed (M-27): window max byte frequency {wmax} > {wlimit} in {}-byte window",
                                win.len()
                            ),
                        });
                    }
                }
            }
        }
        // Pearson chi-square uniformity check over 256 byte bins for samples >= 512 bytes.
        if data.len() >= 512 {
            let expected = (data.len() as f64) / 256.0;
            let mut chi2 = 0.0f64;
            for &c in &counts {
                let d = (c as f64) - expected;
                chi2 += (d * d) / expected;
            }
            if chi2 > 420.0 {
                return Err(QkdError::EntropyHealthCheckFailed {
                    ones,
                    total_bits,
                    reason: format!("byte chi-square uniformity failed: chi2={chi2:.2} > 420.0"),
                });
            }
        }
    }

    if total_bits >= 256 {
        if z_score > max_z_score {
            return Err(QkdError::EntropyHealthCheckFailed {
                ones,
                total_bits,
                reason: format!(
                    "monobit imbalance: ones_ratio={ones_ratio:.4}, z={z_score:.2} > {max_z_score:.2}"
                ),
            });
        }

        // Wald-Wolfowitz bit runs test (catches alternating 0xAA/0x55 and sticky bit streams).
        let mut transitions = 0usize;
        let mut prev_bit = data[0] & 1;
        for (byte_idx, &b) in data.iter().enumerate() {
            let start_bit = if byte_idx == 0 { 1 } else { 0 };
            for bit in start_bit..8 {
                let cur = (b >> bit) & 1;
                if cur != prev_bit {
                    transitions += 1;
                    prev_bit = cur;
                }
            }
        }
        let runs = (transitions + 1) as f64;
        let n_f = total_bits as f64;
        let p = ones_ratio;
        let pq = p * (1.0 - p);
        let expected_runs = 2.0 * n_f * pq + 1.0;
        // Exact Wald-Wolfowitz asymptotic standard deviation: 2 * sqrt(n) * p * (1 - p) (L-01).
        let std_runs = 2.0 * n_f.sqrt() * pq;
        if std_runs <= 1e-12 || ((runs - expected_runs).abs() / std_runs) > max_z_score {
            let rz = if std_runs > 1e-12 {
                (runs - expected_runs).abs() / std_runs
            } else {
                f64::INFINITY
            };
            return Err(QkdError::EntropyHealthCheckFailed {
                ones,
                total_bits,
                reason: format!(
                    "bit runs test failed: runs={runs:.0}, expected={expected_runs:.1}, z={rz:.2} > {max_z_score:.2}"
                ),
            });
        }

        // Lag-8 and lag-16 bit autocorrelation checks (catches byte-periodic patterns like [0xAA, 0x55, ...]).
        for lag_bytes in [1usize, 2usize] {
            if data.len() > lag_bytes {
                let pair_bits = (data.len() - lag_bytes) * 8;
                let mut matches = 0usize;
                for i in 0..(data.len() - lag_bytes) {
                    matches += (!(data[i] ^ data[i + lag_bytes])).count_ones() as usize;
                }
                let lag_z = ((2.0 * matches as f64) - (pair_bits as f64)).abs()
                    / (pair_bits as f64).sqrt();
                if lag_z > max_z_score {
                    return Err(QkdError::EntropyHealthCheckFailed {
                        ones,
                        total_bits,
                        reason: format!(
                            "lag-{} bit autocorrelation failed: z={lag_z:.2} > {max_z_score:.2}",
                            lag_bytes * 8
                        ),
                    });
                }
            }
        }
    }

    Ok(EntropyHealthStats {
        total_bits,
        ones,
        ones_ratio,
        z_score,
    })
}

/// Hardware Quantum Random Number Generator (QRNG) adapter reading `/dev/hwrng` or a
/// pluggable character device path with continuous cross-call NIST SP 800-90B health gating
/// (`ContinuousHealthMonitor`), `O_NOFOLLOW` + `is_char_device()` enforcement, chunked `<= 4096 B`
/// reads, and stateful fail-closed fault latching (`H-08`, `M-27`).
#[derive(Debug)]
pub struct HardwareQrngAdapter {
    device_path: PathBuf,
    file: Option<File>,
    max_z_score: f64,
    health_window_bytes: usize,
    monitor: crate::hw_entropy::ContinuousHealthMonitor,
    fault_latched: Option<String>,
    #[cfg(test)]
    allow_regular_file_for_test: bool,
}

/// LOW-6: Detect OS pseudo-random or degenerate virtual character devices (`/dev/urandom`,
/// `/dev/random`, `/dev/zero`, `/dev/null`, `/dev/full`, and Linux `st_rdev` major 1 minor 3/5/7/8/9)
/// so `VRNM_QRNG_DEVICE` can NEVER falsely certify `/dev/urandom` as an independent hardware QRNG.
pub(crate) fn is_os_prng_or_virtual_char_device(path: &Path, meta: &std::fs::Metadata) -> bool {
    if let Some(s) = path.to_str() {
        let trimmed = s.trim();
        if matches!(
            trimmed,
            "/dev/urandom"
                | "/dev/random"
                | "/dev/srandom"
                | "/dev/arandom"
                | "/dev/zero"
                | "/dev/null"
                | "/dev/full"
        ) {
            return true;
        }
    }
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::MetadataExt;
        let rdev = meta.rdev();
        let major = ((rdev >> 8) & 0xfff) | ((rdev >> 32) & !0xfff);
        let minor = (rdev & 0xff) | ((rdev >> 12) & !0xff);
        // Linux mem char devices (major 1): 3=null, 5=zero, 7=full, 8=random, 9=urandom.
        if major == 1 && matches!(minor, 3 | 5 | 7 | 8 | 9) {
            return true;
        }
    }
    let _ = meta;
    false
}

impl HardwareQrngAdapter {
    /// Default Linux hardware RNG device path (`/dev/hwrng`).
    pub const DEFAULT_DEVICE_PATH: &'static str = "/dev/hwrng";

    /// Create an adapter targeting `/dev/hwrng` with a 6-sigma monobit health threshold.
    pub fn new() -> Self {
        Self::with_path(Self::DEFAULT_DEVICE_PATH)
    }

    /// Create an adapter targeting a custom hardware QRNG device path (e.g., `/dev/qrandom0`).
    pub fn with_path<P: AsRef<Path>>(path: P) -> Self {
        Self {
            device_path: path.as_ref().to_path_buf(),
            file: None,
            max_z_score: 6.0,
            health_window_bytes: 64,
            monitor: crate::hw_entropy::ContinuousHealthMonitor::new(),
            fault_latched: None,
            #[cfg(test)]
            allow_regular_file_for_test: false,
        }
    }

    #[cfg(test)]
    fn with_regular_file_for_test<P: AsRef<Path>>(path: P) -> Self {
        let mut a = Self::with_path(path);
        a.allow_regular_file_for_test = true;
        a
    }

    /// Returns `true` if a hardware entropy health fault has been permanently latched (H-08).
    #[inline]
    pub fn is_fault_latched(&self) -> bool {
        self.fault_latched.is_some() || !self.monitor.is_healthy()
    }

    fn check_not_faulted(&self) -> Result<(), QkdError> {
        if let Some(ref reason) = self.fault_latched {
            return Err(QkdError::EntropyHealthCheckFailed {
                ones: 0,
                total_bits: 0,
                reason: format!("QRNG adapter permanently fault-latched: {reason}"),
            });
        }
        if let Some(fault) = self.monitor.last_fault() {
            return Err(QkdError::from(fault.clone()));
        }
        Ok(())
    }

    /// Configure the monobit z-score ceiling (default `6.0`).
    pub fn with_max_z_score(mut self, max_z_score: f64) -> Result<Self, QkdError> {
        if !max_z_score.is_finite() || max_z_score <= 0.0 {
            return Err(QkdError::InvalidParameter(
                "max_z_score must be finite and positive".into(),
            ));
        }
        self.max_z_score = max_z_score;
        let mut cfg = crate::hw_entropy::HealthMonitorConfig::default();
        cfg.max_monobit_z = max_z_score;
        cfg.max_runs_z = max_z_score;
        self.monitor = crate::hw_entropy::ContinuousHealthMonitor::with_config(cfg);
        Ok(self)
    }

    /// Return the configured device path.
    pub fn device_path(&self) -> &Path {
        &self.device_path
    }

    /// Open the underlying QRNG character device with `O_NOFOLLOW | O_NONBLOCK` and Unix
    /// `is_char_device()` enforcement (`M-27`).
    fn ensure_open(&mut self) -> Result<&mut File, QkdError> {
        if self.file.is_none() {
            let mut opts = OpenOptions::new();
            opts.read(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                let flags = UNIX_O_NOFOLLOW | UNIX_O_NONBLOCK;
                if flags != 0 {
                    opts.custom_flags(flags);
                }
            }
            let f = opts.open(&self.device_path).map_err(|e| {
                QkdError::EntropyFailure(format!(
                    "failed to open QRNG device '{}': {e}",
                    self.device_path.display()
                ))
            })?;
            #[cfg(unix)]
            {
                let allow_reg = {
                    #[cfg(test)]
                    {
                        self.allow_regular_file_for_test
                    }
                    #[cfg(not(test))]
                    {
                        false
                    }
                };
                if !allow_reg {
                    use std::os::unix::fs::FileTypeExt;
                    let meta = f.metadata().map_err(|e| {
                        QkdError::EntropyFailure(format!(
                            "failed to stat QRNG device '{}': {e}",
                            self.device_path.display()
                        ))
                    })?;
                    if !meta.file_type().is_char_device() {
                        return Err(QkdError::EntropyFailure(format!(
                            "M-27: QRNG device path '{}' is not a Unix character device",
                            self.device_path.display()
                        )));
                    }
                    if is_os_prng_or_virtual_char_device(&self.device_path, &meta) {
                        return Err(QkdError::EntropyFailure(format!(
                            "LOW-6: QRNG device path '{}' is an OS PRNG/virtual device (/dev/urandom, /dev/random, etc.) and cannot serve as an independent hardware QRNG",
                            self.device_path.display()
                        )));
                    }
                }
            }
            self.file = Some(f);
        }
        Ok(self.file.as_mut().expect("file initialized above"))
    }

    fn read_exact_bounded(&mut self, buf: &mut [u8]) -> Result<(), QkdError> {
        let path_display = self.device_path.display().to_string();
        let file = self.ensure_open()?;
        let deadline = Instant::now() + QRNG_READ_TIMEOUT;
        let mut off = 0usize;
        while off < buf.len() {
            match file.read(&mut buf[off..]) {
                Ok(0) => {
                    return Err(QkdError::EntropyFailure(format!(
                        "unexpected EOF reading {} bytes from '{path_display}'",
                        buf.len()
                    )));
                }
                Ok(n) => off += n,
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                Err(e) if e.kind() == ErrorKind::WouldBlock => {
                    if Instant::now() >= deadline {
                        return Err(QkdError::EntropyFailure(format!(
                            "timed out reading {} bytes from '{path_display}' (M-27)",
                            buf.len()
                        )));
                    }
                    thread::sleep(Duration::from_millis(2));
                }
                Err(e) => {
                    return Err(QkdError::EntropyFailure(format!(
                        "failed reading {} bytes from '{path_display}': {e}",
                        buf.len()
                    )));
                }
            }
        }
        Ok(())
    }

    /// Explicitly sample `sample_bytes` from the hardware device, gate through the continuous
    /// NIST SP 800-90B health monitor (`M-27`), and wipe sample.
    pub fn run_health_check(&mut self, sample_bytes: usize) -> Result<EntropyHealthStats, QkdError> {
        self.check_not_faulted()?;
        let len = sample_bytes.max(64);
        let mut sample = vec![0u8; len];
        let res = (|| {
            self.read_exact_bounded(&mut sample)?;
            for chunk in sample.chunks_mut(QRNG_MAX_CHUNK_BYTES) {
                self.monitor.gate(chunk).map_err(QkdError::from)?;
            }
            check_entropy_health(&sample, self.max_z_score)
        })();
        zeroize_slice(&mut sample);
        if let Err(ref err) = res {
            self.fault_latched = Some(err.to_string());
        }
        res
    }
}

impl Default for HardwareQrngAdapter {
    fn default() -> Self {
        Self::new()
    }
}

impl EntropySource for HardwareQrngAdapter {
    fn fill_random(&mut self, buf: &mut [u8]) -> Result<(), QkdError> {
        if let Err(err) = self.check_not_faulted() {
            zeroize_slice(buf);
            return Err(err);
        }
        if buf.is_empty() {
            return Ok(());
        }

        let max_z = self.max_z_score;
        let window = self.health_window_bytes.max(64);

        if buf.len() >= 64 {
            // M-27: Stream in <= 4,096 B chunks gated continuously through `self.monitor` (catching
            // localized APT bias AND cross-call stuck-byte runs!).
            let mut offset = 0usize;
            while offset < buf.len() {
                let remaining = buf.len() - offset;
                let chunk_len = if remaining > QRNG_MAX_CHUNK_BYTES
                    && remaining - QRNG_MAX_CHUNK_BYTES < 64
                {
                    remaining - 64
                } else {
                    remaining.min(QRNG_MAX_CHUNK_BYTES)
                };
                let chunk = &mut buf[offset..offset + chunk_len];
                if let Err(err) = self.read_exact_bounded(chunk) {
                    self.fault_latched = Some(err.to_string());
                    zeroize_slice(buf);
                    return Err(err);
                }
                if let Err(err) = self.monitor.gate(chunk).map_err(QkdError::from) {
                    self.fault_latched = Some(err.to_string());
                    zeroize_slice(buf);
                    return Err(err);
                }
                if let Err(err) = check_entropy_health(chunk, max_z) {
                    self.fault_latched = Some(err.to_string());
                    zeroize_slice(buf);
                    return Err(err);
                }
                offset += chunk_len;
            }
            return Ok(());
        }

        // For small reads (< 64 bytes), read a full health-checked window through the continuous
        // monitor so stuck-byte runs spanning consecutive small reads are caught (M-27)!
        let mut staging = vec![0u8; window.max(buf.len())];
        if let Err(err) = self.read_exact_bounded(&mut staging) {
            self.fault_latched = Some(err.to_string());
            zeroize_slice(&mut staging);
            zeroize_slice(buf);
            return Err(err);
        }
        if let Err(err) = self.monitor.gate(&mut staging).map_err(QkdError::from) {
            self.fault_latched = Some(err.to_string());
            zeroize_slice(&mut staging);
            zeroize_slice(buf);
            return Err(err);
        }
        if let Err(err) = check_entropy_health(&staging, max_z) {
            self.fault_latched = Some(err.to_string());
            zeroize_slice(&mut staging);
            zeroize_slice(buf);
            return Err(err);
        }

        buf.copy_from_slice(&staging[..buf.len()]);
        zeroize_slice(&mut staging);
        Ok(())
    }
}

/// Internal buffered reader over any `EntropySource` to avoid tiny syscalls during photon simulation.
#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
struct EntropyStream<'a, E: EntropySource> {
    source: &'a mut E,
    buf: [u8; 4096],
    pos: usize,
    valid: usize,
}

#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
impl<'a, E: EntropySource> EntropyStream<'a, E> {
    fn new(source: &'a mut E) -> Self {
        Self {
            source,
            buf: [0u8; 4096],
            pos: 0,
            valid: 0,
        }
    }

    #[inline]
    fn refill(&mut self) -> Result<(), QkdError> {
        self.source.fill_random(&mut self.buf)?;
        self.pos = 0;
        self.valid = self.buf.len();
        Ok(())
    }

    #[inline]
    fn next_u64(&mut self) -> Result<u64, QkdError> {
        if self.valid - self.pos < 8 {
            self.refill()?;
        }
        let mut bytes = [0u8; 8];
        bytes.copy_from_slice(&self.buf[self.pos..self.pos + 8]);
        self.pos += 8;
        Ok(u64::from_le_bytes(bytes))
    }

    #[inline]
    fn next_u16(&mut self) -> Result<u16, QkdError> {
        if self.valid - self.pos < 2 {
            self.refill()?;
        }
        let val = u16::from_le_bytes([self.buf[self.pos], self.buf[self.pos + 1]]);
        self.pos += 2;
        Ok(val)
    }

    fn fill_u64s(&mut self, dst: &mut [u64]) -> Result<(), QkdError> {
        for word in dst.iter_mut() {
            *word = self.next_u64()?;
        }
        Ok(())
    }

    /// Generate a 64-bit mask where each bit is 1 independently with probability `p`.
    #[inline]
    fn bernoulli_mask_64(&mut self, p: f64) -> Result<u64, QkdError> {
        if p <= 0.0 {
            return Ok(0u64);
        }
        if p >= 1.0 {
            return Ok(u64::MAX);
        }
        // Fast exact path for p == 0.5
        if (p - 0.5).abs() < 1e-12 {
            return self.next_u64();
        }
        let threshold = (p * 65536.0).round().clamp(0.0, 65536.0) as u32;
        let mut mask = 0u64;
        for bit in 0..64 {
            if (self.next_u16()? as u32) < threshold {
                mask |= 1u64 << bit;
            }
        }
        Ok(mask)
    }
}

#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
impl<E: EntropySource> Drop for EntropyStream<'_, E> {
    fn drop(&mut self) {
        zeroize_slice(&mut self.buf);
    }
}

// ============================================================================
// 2. ETSI GS QKD 014-Style Key Provider Trait
// ============================================================================

/// Operational telemetry for an ETSI GS QKD 014-style QKD key link.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct QkdLinkStatus {
    /// Bytes currently buffered and ready for immediate delivery.
    pub stored_key_bytes: usize,
    /// Maximum buffer capacity in bytes (0 for on-demand links).
    pub max_key_bytes: usize,
    /// Most recently observed Quantum Bit Error Rate.
    pub last_qber: f64,
    /// Total purified key bytes delivered over this link.
    pub total_delivered_bytes: u64,
}

/// Standard **ETSI GS QKD 014**-style key delivery interface.
///
/// Consensus, wallet, and network layers depend only on this trait, allowing real
/// fiber or satellite QKD hardware (KME / HSM endpoints) to drop in seamlessly.
pub trait QkdKeyProvider {
    /// Retrieve `num_bytes` of purified, information-theoretically secure shared key
    /// material associated with `peer_id`.
    fn get_key(&mut self, peer_id: &str, num_bytes: usize) -> Result<Vec<u8>, QkdError>;

    /// Query link health and buffered key depth (ETSI GS QKD 014 `get_status` analogue).
    fn status(&self, _peer_id: &str) -> QkdLinkStatus {
        QkdLinkStatus::default()
    }

    /// Returns `true` if this provider is a single-host simulation (`Bb84Channel` /
    /// `BufferedQkdPool`) rather than a real authenticated peer QKD hardware endpoint (H-10).
    fn is_simulation_only(&self) -> bool {
        false
    }

    /// Derive a uniform random element in `F_(2^127 - 1)` directly from QKD key material
    /// via rejection sampling (zero modulo bias), zeroizing intermediate byte buffers.
    fn get_field_element(&mut self, peer_id: &str) -> Result<u128, QkdError> {
        loop {
            let mut key = self.get_key(peer_id, 16)?;
            if key.len() != 16 {
                zeroize_slice(&mut key);
                return Err(QkdError::InvalidParameter(
                    "provider returned unexpected byte length for field element".into(),
                ));
            }
            let mut arr = [0u8; 16];
            arr.copy_from_slice(&key);
            zeroize_slice(&mut key);
            let v = u128::from_le_bytes(arr) & PRIME_P;
            zeroize_slice(&mut arr);
            if v < PRIME_P {
                return Ok(v);
            }
        }
    }
}

// ============================================================================
// 3. Blazing-Fast Word-Level (u64) Toeplitz 2-Universal Hash Privacy Amplification
// ============================================================================

/// Compute the minimum number of `u64` seed words required for `toeplitz_hash_u64`.
#[inline]
pub const fn toeplitz_seed_words(raw_bits: usize, out_bits: usize) -> usize {
    if raw_bits == 0 || out_bits == 0 {
        return 0;
    }
    raw_bits
        .saturating_add(out_bits)
        .saturating_sub(1)
        .div_ceil(64)
}

/// Blazing-fast word-level (`u64`) 2-universal Toeplitz hash over GF(2) for QKD privacy
/// amplification.
///
/// Computes the exact matrix-vector product `y = T * x (mod 2)` where:
/// - `x` consists of the first `raw_bits` bits of `raw` (LSB-first within each `u64`),
/// - `T` is the `out_bits x raw_bits` binary Toeplitz matrix whose entries satisfy
///   `T[i, j] = seed_bit[(out_bits - 1 - i) + j]` (constant along every diagonal:
///   `T[i, j] == T[i + 1, j + 1]`),
/// - `y` is returned packed into `out_bits.div_ceil(64)` `u64` words with any trailing
///   unused bits in the final word guaranteed to be zero.
///
/// # Performance
/// Operates 64 bits at a time via branchless XOR-accumulation over GF(2) followed by a
/// single hardware `count_ones()` (`POPCNT`) instruction per output bit.
pub fn toeplitz_hash_u64(
    raw: &[u64],
    raw_bits: usize,
    seed: &[u64],
    out_bits: usize,
) -> Result<Vec<u64>, QkdError> {
    if out_bits == 0 {
        return Ok(Vec::new());
    }

    let out_words = out_bits.div_ceil(64);
    if raw_bits == 0 {
        return Ok(vec![0u64; out_words]);
    }

    let needed_raw_words = raw_bits.div_ceil(64);
    if raw.len() < needed_raw_words {
        return Err(QkdError::InvalidParameter(format!(
            "raw slice has {} words, need at least {needed_raw_words} for {raw_bits} bits",
            raw.len()
        )));
    }

    let needed_seed_bits = raw_bits
        .checked_add(out_bits)
        .and_then(|v| v.checked_sub(1))
        .ok_or_else(|| QkdError::InvalidParameter("toeplitz seed bit-length overflow".into()))?;
    let needed_seed_words = needed_seed_bits.div_ceil(64);
    if seed.len() < needed_seed_words {
        return Err(QkdError::InsufficientSeedBits {
            needed: needed_seed_bits,
            provided: seed.len().saturating_mul(64),
        });
    }

    let full_words = raw_bits / 64;
    let rem_bits = raw_bits % 64;
    let tail_mask: u64 = if rem_bits == 0 {
        0
    } else {
        (1u64 << rem_bits) - 1
    };
    let tail_raw = if tail_mask != 0 {
        raw[full_words] & tail_mask
    } else {
        0
    };

    let mut out = vec![0u64; out_words];
    let r = &raw[..full_words];

    for i in 0..out_bits {
        let offset = (out_bits - 1) - i;
        let word_shift = offset / 64;
        let bit_shift = offset % 64;

        let mut acc = 0u64;
        if bit_shift == 0 {
            if full_words > 0 {
                let s = &seed[word_shift..word_shift + full_words];
                for w in 0..full_words {
                    acc ^= s[w] & r[w];
                }
            }
            if tail_mask != 0 {
                acc ^= seed[word_shift + full_words] & tail_raw;
            }
        } else {
            let inv_shift = 64 - bit_shift;
            if full_words > 0 {
                let s0 = &seed[word_shift..word_shift + full_words];
                let s1 = &seed[word_shift + 1..word_shift + 1 + full_words];
                for w in 0..full_words {
                    let sw = (s0[w] >> bit_shift) | (s1[w] << inv_shift);
                    acc ^= sw & r[w];
                }
            }
            if tail_mask != 0 {
                let lo = seed[word_shift + full_words] >> bit_shift;
                let hi = seed
                    .get(word_shift + full_words + 1)
                    .copied()
                    .unwrap_or(0)
                    << inv_shift;
                acc ^= (lo | hi) & tail_raw;
            }
        }

        let parity = (acc.count_ones() & 1) as u64;
        out[i / 64] |= parity << (i % 64);
    }

    Ok(out)
}

/// Convert `u64` words (little-endian) to an exact `num_bytes` byte vector.
pub fn u64s_to_bytes(words: &[u64], num_bytes: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(num_bytes);
    for &w in words {
        let le = w.to_le_bytes();
        let remaining = num_bytes - out.len();
        if remaining == 0 {
            break;
        }
        let take = remaining.min(8);
        out.extend_from_slice(&le[..take]);
    }
    out
}

/// Pack a byte slice into little-endian `u64` words.
pub fn bytes_to_u64s(bytes: &[u8]) -> Vec<u64> {
    let mut words = Vec::with_capacity(bytes.len().div_ceil(8));
    let mut chunks = bytes.chunks_exact(8);
    for chunk in &mut chunks {
        words.push(u64::from_le_bytes(chunk.try_into().expect("8-byte chunk")));
    }
    let rem = chunks.remainder();
    if !rem.is_empty() {
        let mut last = [0u8; 8];
        last[..rem.len()].copy_from_slice(rem);
        words.push(u64::from_le_bytes(last));
    }
    words
}

/// Binary Shannon entropy `h2(p) = -p log2(p) - (1 - p) log2(1 - p)`.
#[inline]
pub fn binary_entropy(p: f64) -> f64 {
    if p <= 0.0 || p >= 1.0 {
        return 0.0;
    }
    -(p * p.log2() + (1.0 - p) * (1.0 - p).log2())
}

// ============================================================================
// 4. High-Speed Simulated BB84 + Decoy-State QKD Channel (HIGH-15: non-mainnet only)
// ============================================================================

#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
mod sim_qkd {
    use super::*;

/// Simulated quantum-channel adversary models for testing eavesdropper and PNS detection.
#[derive(Debug, Clone, PartialEq)]
pub enum AttackProfile {
    /// Honest quantum channel with no adversary present.
    None,
    /// Intercept-resend attack where Eve intercepts `intercept_rate` (0.0..=1.0) of pulses,
    /// measures in a random basis, and resends. Full intercept-resend yields ~25% QBER.
    InterceptResend { intercept_rate: f64 },
    /// Photon-Number-Splitting (PNS) attack: Eve blocks `single_photon_block_rate` of
    /// single-photon pulses while forwarding multi-photon pulses at `multiphoton_transmittance`
    /// after splitting off a photon into quantum memory.
    PhotonNumberSplitting {
        single_photon_block_rate: f64,
        multiphoton_transmittance: f64,
    },
    /// Selective signal attenuation: Eve attenuates signal pulses by `signal_attenuation_factor`
    /// relative to decoy pulses (e.g., 0.4).
    SelectiveSignalAttenuation { signal_attenuation_factor: f64 },
}

impl AttackProfile {
    /// Validate that all attack-profile floating-point parameters are finite and in `[0.0, 1.0]`
    /// so `NaN` / `inf` can never silently disable eavesdropper simulation (H-10).
    pub fn validate(&self) -> Result<(), QkdError> {
        match *self {
            AttackProfile::None => Ok(()),
            AttackProfile::InterceptResend { intercept_rate } => {
                if !intercept_rate.is_finite() || !(0.0..=1.0).contains(&intercept_rate) {
                    return Err(QkdError::InvalidParameter(
                        "InterceptResend.intercept_rate must be finite and in [0.0, 1.0]".into(),
                    ));
                }
                Ok(())
            }
            AttackProfile::PhotonNumberSplitting {
                single_photon_block_rate,
                multiphoton_transmittance,
            } => {
                if !single_photon_block_rate.is_finite()
                    || !(0.0..=1.0).contains(&single_photon_block_rate)
                    || !multiphoton_transmittance.is_finite()
                    || !(0.0..=1.0).contains(&multiphoton_transmittance)
                {
                    return Err(QkdError::InvalidParameter(
                        "PhotonNumberSplitting rates must be finite and in [0.0, 1.0]".into(),
                    ));
                }
                Ok(())
            }
            AttackProfile::SelectiveSignalAttenuation {
                signal_attenuation_factor,
            } => {
                if !signal_attenuation_factor.is_finite()
                    || !(0.0..=1.0).contains(&signal_attenuation_factor)
                {
                    return Err(QkdError::InvalidParameter(
                        "SelectiveSignalAttenuation.signal_attenuation_factor must be finite and in [0.0, 1.0]"
                            .into(),
                    ));
                }
                Ok(())
            }
        }
    }
}

/// Configuration for a simulated BB84 + Weak/Vacuum Decoy-State QKD channel.
#[derive(Debug, Clone)]
pub struct Bb84Config {
    /// Mean photon number `mu` of signal pulses (default: `0.6`).
    pub signal_intensity: f64,
    /// Mean photon number `nu` of weak decoy pulses, `0 < nu < mu` (default: `0.2`).
    pub decoy_intensity: f64,
    /// Baseline channel transmittance `eta` in `(0.0, 1.0]` (default: `0.85`).
    pub transmittance: f64,
    /// Intrinsic optical misalignment bit error rate in `[0.0, 0.5]` (default: `0.0`).
    pub intrinsic_error_rate: f64,
    /// Detector dark count probability per pulse (default: `0.0`).
    pub dark_count_rate: f64,
    /// QBER abort threshold (default: `BB84_QBER_ABORT_THRESHOLD = 0.11`).
    pub max_qber: f64,
    /// Fraction of sifted bits sacrificed for QBER estimation (default: `0.20`).
    pub qber_sample_fraction: f64,
    /// Minimum decoy pulses per exchange for tight yield statistics (default: `10_000`).
    pub min_decoy_pulses: usize,
    /// Minimum vacuum pulses per exchange for dark-count estimation (default: `2_000`).
    pub min_vacuum_pulses: usize,
    /// Extra min-entropy security margin in bits per privacy-amplification block (default: `128`).
    pub pa_security_margin_bits: usize,
    /// Optional simulated adversary profile (default: `AttackProfile::None`).
    pub attack: AttackProfile,
}

impl Default for Bb84Config {
    fn default() -> Self {
        Self {
            signal_intensity: 0.6,
            decoy_intensity: 0.2,
            transmittance: 0.85,
            intrinsic_error_rate: 0.0,
            dark_count_rate: 0.0,
            max_qber: BB84_QBER_ABORT_THRESHOLD,
            qber_sample_fraction: 0.20,
            min_decoy_pulses: 10_000,
            min_vacuum_pulses: 2_000,
            pa_security_margin_bits: 128,
            attack: AttackProfile::None,
        }
    }
}

impl Bb84Config {
    /// Validate physical and protocol parameter bounds (closing M-14).
    pub fn validate(&self) -> Result<(), QkdError> {
        if !self.decoy_intensity.is_finite()
            || !self.signal_intensity.is_finite()
            || !(self.decoy_intensity > 0.0 && self.signal_intensity > self.decoy_intensity)
        {
            return Err(QkdError::InvalidParameter(
                "must satisfy finite 0 < decoy_intensity < signal_intensity".into(),
            ));
        }
        if !self.transmittance.is_finite()
            || !(self.transmittance > 0.0 && self.transmittance <= 1.0)
        {
            return Err(QkdError::InvalidParameter(
                "transmittance must be finite and in (0.0, 1.0]".into(),
            ));
        }
        if !self.intrinsic_error_rate.is_finite()
            || !(0.0..=0.5).contains(&self.intrinsic_error_rate)
        {
            return Err(QkdError::InvalidParameter(
                "intrinsic_error_rate must be finite and in [0.0, 0.5]".into(),
            ));
        }
        if !self.dark_count_rate.is_finite() || !(0.0..0.5).contains(&self.dark_count_rate) {
            return Err(QkdError::InvalidParameter(
                "dark_count_rate must be finite and in [0.0, 0.5)".into(),
            ));
        }
        if !self.max_qber.is_finite()
            || !(0.0 < self.max_qber && self.max_qber <= BB84_QBER_ABORT_THRESHOLD)
        {
            return Err(QkdError::InvalidParameter(format!(
                "max_qber must be finite and in (0.0, {BB84_QBER_ABORT_THRESHOLD}]"
            )));
        }
        if !self.qber_sample_fraction.is_finite()
            || !(0.05..=0.5).contains(&self.qber_sample_fraction)
        {
            return Err(QkdError::InvalidParameter(
                "qber_sample_fraction must be finite and in [0.05, 0.5]".into(),
            ));
        }
        if self.min_decoy_pulses < 500 {
            return Err(QkdError::InvalidParameter(
                "min_decoy_pulses must be at least 500".into(),
            ));
        }
        if self.min_vacuum_pulses < 100 {
            return Err(QkdError::InvalidParameter(
                "min_vacuum_pulses must be at least 100".into(),
            ));
        }
        // M-07: Enforce minimum 64-bit Leftover Hash Lemma privacy-amplification margin and an
        // explicit upper bound (4,096 bits) to prevent zero-margin bypasses and usize overflow.
        if self.pa_security_margin_bits < 64 || self.pa_security_margin_bits > 4_096 {
            return Err(QkdError::InvalidParameter(
                "pa_security_margin_bits must be in [64, 4096]".into(),
            ));
        }
        self.attack.validate()?;
        Ok(())
    }
}

/// One-sided Wilson upper confidence bound for empirical proportion `k / n` (`eps <= 1e-6`, M-08).
#[inline]
fn wilson_upper_1e6(k: usize, n: usize) -> f64 {
    if n == 0 {
        return 1.0;
    }
    let z = 4.7534243088f64; // Phi^{-1}(1 - 1e-6)
    let z2 = z * z;
    let nf = n as f64;
    let kf = (k.min(n)) as f64;
    let p = kf / nf;
    ((kf + 0.5 * z2 + z * (kf * (1.0 - p) + 0.25 * z2).sqrt()) / (nf + z2))
        .max(p)
        .min(1.0)
}

/// One-sided Wilson lower confidence bound for empirical proportion `k / n` (`eps <= 1e-6`, M-08).
#[inline]
fn wilson_lower_1e6(k: usize, n: usize) -> f64 {
    if n == 0 {
        return 0.0;
    }
    let z = 4.7534243088f64; // Phi^{-1}(1 - 1e-6)
    let z2 = z * z;
    let nf = n as f64;
    let kf = (k.min(n)) as f64;
    let p = kf / nf;
    ((kf + 0.5 * z2 - z * (kf * (1.0 - p) + 0.25 * z2).sqrt()) / (nf + z2))
        .min(p)
        .max(0.0)
}

/// Detailed outcome of a BB84 + Decoy-State QKD key exchange.
///
/// Implements redacted [`fmt::Debug`] (never prints OTP key material) and volatile zeroization
/// on [`Drop`] (M-06). Intentionally does not implement `Clone` to prevent untracked copies of
/// one-time-pad key material.
pub struct Bb84ExchangeResult {
    /// Purified OTP key bytes derived by Alice.
    pub alice_key: Vec<u8>,
    /// Purified OTP key bytes derived by Bob (identical to `alice_key` on honest link).
    pub bob_key: Vec<u8>,
    /// Observed Quantum Bit Error Rate on the sacrificed sample.
    pub qber: f64,
    /// Total sifted bits kept after basis reconciliation (including QBER sample).
    pub sifted_bits: usize,
    /// Number of sifted bits sacrificed for QBER estimation.
    pub sampled_bits: usize,
    /// Observed overall gain `Q_mu` of signal pulses.
    pub signal_yield: f64,
    /// Observed overall gain `Q_nu` of decoy pulses.
    pub decoy_yield: f64,
    /// Observed gain `Y_0` of vacuum pulses.
    pub vacuum_yield: f64,
    /// Normalized yield ratio `((Q_mu - Y_0)/mu) / ((Q_nu - Y_0)/nu)`.
    pub decoy_yield_ratio: f64,
    /// Ma-Lo-Chen lower bound `Y_1^L` on single-photon detection yield.
    pub single_photon_yield_lower_bound: f64,
}

impl fmt::Debug for Bb84ExchangeResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Bb84ExchangeResult")
            .field("alice_key_len", &self.alice_key.len())
            .field("alice_key", &"[REDACTED]")
            .field("bob_key_len", &self.bob_key.len())
            .field("bob_key", &"[REDACTED]")
            .field("qber", &self.qber)
            .field("sifted_bits", &self.sifted_bits)
            .field("sampled_bits", &self.sampled_bits)
            .field("signal_yield", &self.signal_yield)
            .field("decoy_yield", &self.decoy_yield)
            .field("vacuum_yield", &self.vacuum_yield)
            .field("decoy_yield_ratio", &self.decoy_yield_ratio)
            .field(
                "single_photon_yield_lower_bound",
                &self.single_photon_yield_lower_bound,
            )
            .finish()
    }
}

impl Drop for Bb84ExchangeResult {
    fn drop(&mut self) {
        zeroize_slice(&mut self.alice_key);
        zeroize_slice(&mut self.bob_key);
        self.alice_key.clear();
        self.bob_key.clear();
    }
}

/// High-speed simulated BB84 + Weak/Vacuum Decoy-State QKD channel.
#[derive(Debug)]
pub struct Bb84Channel<E: EntropySource = OsEntropySource> {
    config: Bb84Config,
    entropy: E,
    last_qber: f64,
    total_delivered_bytes: u64,
}

impl Bb84Channel<OsEntropySource> {
    /// Create a clean BB84 channel with default settings and OS entropy.
    pub fn default_channel() -> Self {
        Self {
            config: Bb84Config::default(),
            entropy: OsEntropySource::new(),
            last_qber: 0.0,
            total_delivered_bytes: 0,
        }
    }

    /// Create a BB84 channel with the given simulated `AttackProfile` and OS entropy.
    pub fn with_attack(attack: AttackProfile) -> Self {
        let config = Bb84Config {
            attack,
            ..Bb84Config::default()
        };
        Self {
            config,
            entropy: OsEntropySource::new(),
            last_qber: 0.0,
            total_delivered_bytes: 0,
        }
    }
}

impl<E: EntropySource> Bb84Channel<E> {
    /// Create a BB84 channel with custom configuration and pluggable `EntropySource`.
    pub fn new(config: Bb84Config, entropy: E) -> Result<Self, QkdError> {
        config.validate()?;
        Ok(Self {
            config,
            entropy,
            last_qber: 0.0,
            total_delivered_bytes: 0,
        })
    }

    /// Borrow the channel configuration.
    pub fn config(&self) -> &Bb84Config {
        &self.config
    }

    /// Update the active attack profile (useful for fault-injection tests).
    pub fn set_attack(&mut self, attack: AttackProfile) {
        self.config.attack = attack;
    }

    /// Compute the effective detection probability of a weak coherent pulse with mean
    /// photon number `lambda`, incorporating Poisson photon statistics and any active attack.
    fn pulse_detection_prob(config: &Bb84Config, lambda: f64, is_signal: bool) -> f64 {
        let dark = config.dark_count_rate;
        if lambda <= 0.0 {
            return dark;
        }

        let eta = match config.attack {
            AttackProfile::SelectiveSignalAttenuation {
                signal_attenuation_factor,
            } if is_signal => (config.transmittance * signal_attenuation_factor).clamp(0.0, 1.0),
            _ => config.transmittance,
        };

        let p_detect_optical = match config.attack {
            AttackProfile::PhotonNumberSplitting {
                single_photon_block_rate,
                multiphoton_transmittance,
            } => {
                // Poissonian photon-number probabilities:
                // P(0) = e^-lambda, P(1) = lambda * e^-lambda, P(>=2) = 1 - (1 + lambda) * e^-lambda
                let exp_neg = (-lambda).exp();
                let p1 = lambda * exp_neg;
                let p_multi = (1.0 - (1.0 + lambda) * exp_neg).max(0.0);

                let single_survival = eta * (1.0 - single_photon_block_rate.clamp(0.0, 1.0));
                let multi_survival = multiphoton_transmittance.clamp(0.0, 1.0);
                (p1 * single_survival + p_multi * multi_survival).clamp(0.0, 1.0)
            }
            _ => {
                // Standard honest beam-splitter gain: Q_lambda = 1 - exp(-eta * lambda)
                (1.0 - (-eta * lambda).exp()).clamp(0.0, 1.0)
            }
        };

        // Combine optical detection with independent dark count floor.
        (1.0 - (1.0 - p_detect_optical) * (1.0 - dark)).clamp(0.0, 1.0)
    }

    /// Simulate `count` independent Bernoulli trials with probability `prob` using the
    /// channel's physical entropy stream (zero PRNGs).
    fn count_detections(
        stream: &mut EntropyStream<'_, E>,
        count: usize,
        prob: f64,
    ) -> Result<usize, QkdError> {
        if count == 0 || prob <= 0.0 {
            return Ok(0);
        }
        if prob >= 1.0 {
            return Ok(count);
        }
        let threshold = (prob * 65536.0).round().clamp(0.0, 65536.0) as u32;
        let mut hits = 0usize;
        for _ in 0..count {
            if (stream.next_u16()? as u32) < threshold {
                hits += 1;
            }
        }
        Ok(hits)
    }

    /// Run decoy-state signal/decoy/vacuum yield verification to detect PNS or selective
    /// attenuation attacks before accepting sifted key material.
    fn verify_decoy_states(
        config: &Bb84Config,
        stream: &mut EntropyStream<'_, E>,
        signal_pulses: usize,
    ) -> Result<(f64, f64, f64, f64, f64, f64), QkdError> {
        let mu = config.signal_intensity;
        let nu = config.decoy_intensity;
        let eta = config.transmittance;

        let n_sig = signal_pulses.max(config.min_decoy_pulses);
        let n_dec = config.min_decoy_pulses;
        let n_vac = config.min_vacuum_pulses;

        let p_sig = Self::pulse_detection_prob(config, mu, true);
        let p_dec = Self::pulse_detection_prob(config, nu, false);
        let p_vac = Self::pulse_detection_prob(config, 0.0, false);

        let sig_hits = Self::count_detections(stream, n_sig, p_sig)?;
        let dec_hits = Self::count_detections(stream, n_dec, p_dec)?;
        let vac_hits = Self::count_detections(stream, n_vac, p_vac)?;

        let q_mu = sig_hits as f64 / n_sig as f64;
        let q_nu = dec_hits as f64 / n_dec as f64;
        let y_0 = vac_hits as f64 / n_vac as f64;

        let net_mu = (q_mu - y_0).max(0.0);
        let net_nu = (q_nu - y_0).max(0.0);

        if net_nu <= 1e-9 {
            return Err(QkdError::DecoyAnomalyDetected {
                signal_yield: q_mu,
                decoy_yield: q_nu,
                ratio: f64::INFINITY,
            });
        }

        let ratio = (net_mu / mu) / (net_nu / nu);

        // Theoretical honest ratio R_honest(eta) = ((1 - e^(-eta*mu))/mu) / ((1 - e^(-eta*nu))/nu).
        // Because 1 - e^-x is strictly concave, R_honest <= 1.0 for every honest channel.
        let honest_mu = 1.0 - (-eta * mu).exp();
        let honest_nu = 1.0 - (-eta * nu).exp();
        let honest_ratio = (honest_mu / mu) / (honest_nu / nu);

        // M-08: Apply one-sided eps <= 1e-6 Wilson finite-size confidence bounds
        // (q_nu_lower, q_mu_upper, y_0_upper) to the Ma-Lo-Chen (2005) Weak+Vacuum decoy-state
        // lower bound on single-photon yield Y_1^L and clamp to [0.0, 1.0].
        let q_mu_upper = wilson_upper_1e6(sig_hits, n_sig);
        let q_nu_lower = wilson_lower_1e6(dec_hits, n_dec);
        let y_0_upper = wilson_upper_1e6(vac_hits, n_vac);
        let y1_lower = ((mu / (mu * nu - nu * nu))
            * (q_nu_lower * nu.exp()
                - q_mu_upper * mu.exp() * (nu * nu) / (mu * mu)
                - ((mu * mu - nu * nu) / (mu * mu)) * y_0_upper))
            .clamp(0.0, 1.0);

        // Upper bound (> 1.08 violates beam-splitter concavity -> classic PNS attack).
        // Lower bound (< 0.72 * R_honest -> selective signal attenuation vs decoy yield).
        let upper_ratio_bound = 1.08;
        let lower_ratio_bound = (honest_ratio * 0.72).min(0.65);

        if ratio > upper_ratio_bound
            || ratio < lower_ratio_bound
            || (eta >= 0.2 && y1_lower <= 0.0)
        {
            return Err(QkdError::DecoyAnomalyDetected {
                signal_yield: q_mu,
                decoy_yield: q_nu,
                ratio,
            });
        }

        Ok((q_mu, q_mu_upper, q_nu, y_0, ratio, y1_lower))
    }

    /// Execute a full BB84 + Decoy-State QKD exchange and distill `num_bytes` of purified
    /// shared OTP key material via word-level `toeplitz_hash_u64` privacy amplification.
    ///
    /// H-10: Rejects `num_bytes == 0` and non-finite `AttackProfile` values (`NaN`), and models
    /// `dark_count_rate` random bit-flip noise in QBER estimation.
    pub fn exchange_key(&mut self, num_bytes: usize) -> Result<Bb84ExchangeResult, QkdError> {
        if num_bytes == 0 {
            return Err(QkdError::InvalidParameter(
                "exchange_key requires num_bytes > 0".into(),
            ));
        }
        self.config.validate()?;

        let out_bits_total = num_bytes
            .checked_mul(8)
            .ok_or_else(|| QkdError::InvalidParameter("num_bytes bit-length overflow".into()))?;
        let num_blocks = num_bytes.div_ceil(PA_OUTPUT_BLOCK_BYTES);

        // Plan per-block raw sifted bits accounting for finite-size GLLP single-photon fraction
        // Delta_1, finite-size QBER upper bound, per-block confirmation tag leakage (128 bits),
        // and privacy-amplification security margin (closing H-14 / M-14 / M-07 / M-08).
        let margin = self.config.pa_security_margin_bits;
        let mu = self.config.signal_intensity;
        let nu = self.config.decoy_intensity;
        let eta = self.config.transmittance;
        let est_n_dec = self.config.min_decoy_pulses;
        let est_n_vac = self.config.min_vacuum_pulses;
        let est_p_sig = Self::pulse_detection_prob(&self.config, mu, true);
        let est_p_dec = Self::pulse_detection_prob(&self.config, nu, false);
        let est_p_vac = Self::pulse_detection_prob(&self.config, 0.0, false);
        // Size the raw sifted block budget conservatively for worst-case honest binomial
        // fluctuations in (sig_hits, dec_hits, vac_hits) PLUS the one-sided eps <= 1e-6 Wilson
        // finite-size bounds applied in Step 1 (M-08), without relaxing Step 1 verification.
        let est_sig_hi = ((wilson_upper_1e6(
            ((est_p_sig * est_n_dec as f64).round() as usize).min(est_n_dec),
            est_n_dec,
        ) * est_n_dec as f64)
            .ceil() as usize)
            .min(est_n_dec);
        let est_dec_lo = ((wilson_lower_1e6(
            ((est_p_dec * est_n_dec as f64).round() as usize).min(est_n_dec),
            est_n_dec,
        ) * est_n_dec as f64)
            .floor() as usize)
            .min(est_n_dec);
        let est_vac_hi = ((wilson_upper_1e6(
            ((est_p_vac * est_n_vac as f64).round() as usize).min(est_n_vac),
            est_n_vac,
        ) * est_n_vac as f64)
            .ceil() as usize)
            .min(est_n_vac);
        let est_q_mu_upper = wilson_upper_1e6(est_sig_hi, est_n_dec).max(1e-9);
        let est_q_nu_lower = wilson_lower_1e6(est_dec_lo, est_n_dec);
        let est_y0_upper = wilson_upper_1e6(est_vac_hi, est_n_vac);
        let est_y1_lower = ((mu / (mu * nu - nu * nu))
            * (est_q_nu_lower * nu.exp()
                - est_q_mu_upper * mu.exp() * (nu * nu) / (mu * mu)
                - ((mu * mu - nu * nu) / (mu * mu)) * est_y0_upper))
            .clamp(0.0, 1.0);
        let expected_delta_1 = ((mu * (-mu).exp() * est_y1_lower) / est_q_mu_upper).clamp(0.05, 1.0);
        // Include conservative finite-size QBER slack (+0.025) when sizing raw sifted blocks so
        // honest noisy channels satisfy the strict GLLP + finite-size min-entropy bound.
        let expected_qber_upper = (self.config.intrinsic_error_rate + 0.025).min(0.45);
        let expected_e1 = (expected_qber_upper / expected_delta_1).min(0.45);
        let expected_net_rate = (expected_delta_1 * (1.0 - binary_entropy(expected_e1))
            - 1.35 * binary_entropy(self.config.intrinsic_error_rate.max(0.005)))
        .clamp(0.04, 0.60);

        let mut block_out_bits = Vec::with_capacity(num_blocks);
        let mut block_raw_bits = Vec::with_capacity(num_blocks);
        let mut total_pa_raw_bits = 0usize;

        let mut remaining_bytes = num_bytes;
        for _block_idx in 0..num_blocks {
            let chunk_bytes = remaining_bytes.min(PA_OUTPUT_BLOCK_BYTES);
            remaining_bytes -= chunk_bytes;
            let ob = chunk_bytes
                .checked_mul(8)
                .ok_or_else(|| QkdError::InvalidParameter("PA block output bit overflow".into()))?;
            // M-07: Use checked arithmetic for 128-bit confirmation tag + PA security margin.
            let target_out_with_margins = ob
                .checked_add(margin)
                .and_then(|v| v.checked_add(128))
                .ok_or_else(|| {
                    QkdError::InvalidParameter("PA block target_out_with_margins overflow".into())
                })?;
            let planned = ((target_out_with_margins as f64) / (expected_net_rate * 0.65)).ceil() as usize;
            let rb = planned
                .max(1024)
                .div_ceil(64)
                .checked_mul(64)
                .ok_or_else(|| QkdError::InvalidParameter("PA raw block bit overflow".into()))?;
            block_out_bits.push(ob);
            block_raw_bits.push(rb);
            total_pa_raw_bits = total_pa_raw_bits
                .checked_add(rb)
                .ok_or_else(|| QkdError::InvalidParameter("total_pa_raw_bits overflow".into()))?;
        }

        let frac = self.config.qber_sample_fraction;
        let sample_bits = (((total_pa_raw_bits as f64) * frac / (1.0 - frac)).ceil() as usize)
            .max(1024)
            .div_ceil(64)
            .checked_mul(64)
            .ok_or_else(|| QkdError::InvalidParameter("sample_bits overflow".into()))?;
        let total_sifted_bits = total_pa_raw_bits
            .checked_add(sample_bits)
            .ok_or_else(|| QkdError::InvalidParameter("total_sifted_bits overflow".into()))?;
        let total_sifted_words = total_sifted_bits / 64;

        let eve_intercept_rate = match self.config.attack {
            AttackProfile::InterceptResend { intercept_rate } => intercept_rate.clamp(0.0, 1.0),
            _ => 0.0,
        };
        let intrinsic_err = self.config.intrinsic_error_rate;
        // H-10: Model detector dark-count bit-flip noise in Step 2 (a dark count fires a random
        // detector bit -> 50% bit error rate conditioned on the click being a dark count).
        let dark = self.config.dark_count_rate;
        let dark_flip_prob = if dark > 0.0 {
            let signal_photon_prob = (1.0 - (-eta * mu).exp()).clamp(0.0, 1.0);
            let total_click_prob = dark + (1.0 - dark) * signal_photon_prob;
            if total_click_prob > 0.0 {
                0.5 * (dark / total_click_prob)
            } else {
                0.5
            }
        } else {
            0.0
        };

        let mut stream = EntropyStream::new(&mut self.entropy);

        // Step 1: Decoy-state yield analysis (catches PNS & selective attenuation attacks).
        let (signal_yield, signal_yield_upper, decoy_yield, vacuum_yield, decoy_yield_ratio, y1_lower) =
            Self::verify_decoy_states(
                &self.config,
                &mut stream,
                total_sifted_bits.saturating_mul(2),
            )?;

        // Drop-zeroizing guard ensures `alice_sifted` and `bob_sifted` are ALWAYS wiped on any
        // early `?` error path mid-sifting or reconciliation (closing L-01).
        struct ZeroizeU64Vec(Vec<u64>);
        impl Drop for ZeroizeU64Vec {
            fn drop(&mut self) {
                zeroize_u64_slice(&mut self.0);
            }
        }

        // Step 2: High-speed 64-photon bit-sliced BB84 transmission & basis sifting.
        let mut alice_sifted_guard = ZeroizeU64Vec(Vec::with_capacity(total_sifted_words));
        let mut bob_sifted_guard = ZeroizeU64Vec(Vec::with_capacity(total_sifted_words));
        let mut a_acc = 0u64;
        let mut b_acc = 0u64;
        let mut acc_bits = 0u32;

        while alice_sifted_guard.0.len() < total_sifted_words {
            let alice_bits = stream.next_u64()?;
            let alice_bases = stream.next_u64()?;
            let bob_bases = stream.next_u64()?;

            // Rectilinear/Diagonal basis sifting: keep only photons where bases match.
            let mut matched = !(alice_bases ^ bob_bases);
            if matched == 0 {
                continue;
            }

            let mut bob_bits = alice_bits;

            // Simulate Intercept-Resend eavesdropper: when Eve intercepts and picks the
            // wrong basis (50% probability), Bob's matched-basis outcome is randomized
            // (introducing 25% QBER at 100% intercept rate).
            if eve_intercept_rate > 0.0 {
                let eve_mask = stream.bernoulli_mask_64(eve_intercept_rate)?;
                let eve_bases = stream.next_u64()?;
                let wrong_eve_basis = eve_mask & (alice_bases ^ eve_bases);
                if wrong_eve_basis != 0 {
                    let eve_disturbance = stream.next_u64()?;
                    bob_bits = (bob_bits & !wrong_eve_basis) | (eve_disturbance & wrong_eve_basis);
                }
            }

            // Simulate optional intrinsic optical misalignment noise.
            if intrinsic_err > 0.0 {
                let flip_mask = stream.bernoulli_mask_64(intrinsic_err)?;
                bob_bits ^= flip_mask;
            }
            // H-10: Simulate detector dark-count random bit flips.
            if dark_flip_prob > 0.0 {
                let dark_mask = stream.bernoulli_mask_64(dark_flip_prob)?;
                bob_bits ^= dark_mask;
            }

            // Pack matched bits tightly into 64-bit sifted words.
            while matched != 0 {
                let tz = matched.trailing_zeros();
                let a_bit = (alice_bits >> tz) & 1;
                let b_bit = (bob_bits >> tz) & 1;
                a_acc |= a_bit << acc_bits;
                b_acc |= b_bit << acc_bits;
                acc_bits += 1;
                if acc_bits == 64 {
                    alice_sifted_guard.0.push(a_acc);
                    bob_sifted_guard.0.push(b_acc);
                    a_acc = 0;
                    b_acc = 0;
                    acc_bits = 0;
                    if alice_sifted_guard.0.len() == total_sifted_words {
                        break;
                    }
                }
                matched &= matched - 1; // Clear lowest set bit
            }
        }

        // Step 3: Randomized QBER estimation across the entire sifted key (M-11: Fisher-Yates
        // partial shuffle selects `sample_words` uniformly from `0..total_sifted_words` so a
        // selective adversary targeting the tail cannot evade QBER estimation).
        let sample_words = sample_bits / 64;
        for w in 0..sample_words {
            let rem = total_sifted_words - w;
            let pick = w + ((stream.next_u64()? as usize) % rem);
            alice_sifted_guard.0.swap(w, pick);
            bob_sifted_guard.0.swap(w, pick);
        }
        let mut errors = 0usize;
        for w in 0..sample_words {
            errors += (alice_sifted_guard.0[w] ^ bob_sifted_guard.0[w]).count_ones() as usize;
        }
        let qber = errors as f64 / sample_bits as f64;
        self.last_qber = qber;

        if qber > self.config.max_qber {
            return Err(QkdError::EavesdropperDetected {
                qber,
                threshold: self.config.max_qber,
            });
        }

        // Step 4: Discard sacrificed QBER sample words; reconcile each PA block independently so
        // per-block reconciliation leakage is bounded accurately (M-11 / M-14: include
        // `dark_flip_prob > 0.0` so dark-count bit flips are always reconciled!).
        let alice_pa = &mut alice_sifted_guard.0[sample_words..];
        let bob_pa = &mut bob_sifted_guard.0[sample_words..];
        let mut block_reconcil_leak = vec![0usize; num_blocks];
        let mut total_reconcil_leak = 0usize;
        if qber > 0.0 || intrinsic_err > 0.0 || dark_flip_prob > 0.0 {
            let mut cursor = 0usize;
            for (idx, &rb) in block_raw_bits.iter().enumerate() {
                let rw = rb / 64;
                let leaked = reconcile_words_cascade(
                    &mut alice_pa[cursor..cursor + rw],
                    &mut bob_pa[cursor..cursor + rw],
                    qber.max(intrinsic_err).max(dark_flip_prob),
                );
                block_reconcil_leak[idx] = leaked;
                total_reconcil_leak += leaked;
                cursor += rw;
            }
        }

        // Step 4b: ALWAYS run a 128-bit universal Carter-Wegman confirmation tag comparing
        // `alice_pa` and `bob_pa` BEFORE privacy amplification (aborting on any residual mismatch).
        let mut confirm_r = (((stream.next_u64()? as u128) | ((stream.next_u64()? as u128) << 64))
            & PRIME_P)
            .max(1);
        if confirm_r >= PRIME_P {
            confirm_r = 1;
        }
        let mut confirm_s =
            reduce((stream.next_u64()? as u128) | ((stream.next_u64()? as u128) << 64));
        let alice_confirm = cw_confirm_tag_u64(alice_pa, confirm_r, confirm_s);
        let bob_confirm = cw_confirm_tag_u64(bob_pa, confirm_r, confirm_s);
        zeroize_u128(&mut confirm_r);
        zeroize_u128(&mut confirm_s);

        if !ct_eq_16(&alice_confirm, &bob_confirm) {
            return Err(QkdError::ReconciliationFailed(
                "post-reconciliation universal confirmation tag mismatch".into(),
            ));
        }

        // Step 4c: GLLP multi-photon tagging (Delta_1) and finite-size single-photon phase error
        // rate e_1 privacy-amplification min-entropy verification (closing H-14 / M-14 / M-07 / M-08).
        //
        // M-08: Use finite-size lower bound Y_1^L and finite-size upper bound Q_mu^U:
        // Delta_1^L = (mu * exp(-mu) * Y_1^L) / Q_mu^U.
        let delta_1 = if signal_yield_upper > 0.0 && y1_lower > 0.0 {
            ((mu * (-mu).exp() * y1_lower) / signal_yield_upper).clamp(0.0, 1.0)
        } else {
            0.0
        };
        // One-sided finite-size QBER upper confidence bound (Wilson/Chernoff, eps_pe <= 1e-6).
        let qber_upper = wilson_upper_1e6(errors, sample_bits)
            .max(qber)
            .max(intrinsic_err)
            .min(0.5);
        let e1 = if delta_1 > 0.0 {
            (qber_upper / delta_1).min(0.5)
        } else {
            0.5
        };
        let gllp_rate = if delta_1 > 0.0 {
            (delta_1 * (1.0 - binary_entropy(e1))).max(0.0)
        } else {
            0.0
        };

        // M-07: Verify per-block min-entropy (including 128-bit confirmation margin on EVERY block)
        // AND aggregate min-entropy with checked_add / checked_mul before releasing any Toeplitz PA output.
        let mut total_secure_capacity = 0usize;
        for idx in 0..num_blocks {
            let rb = block_raw_bits[idx];
            let ob = block_out_bits[idx];
            let block_cap = ((rb as f64) * gllp_rate).floor() as usize;
            let block_needed = ob
                .checked_add(block_reconcil_leak[idx])
                .and_then(|v| v.checked_add(128))
                .and_then(|v| v.checked_add(margin))
                .ok_or_else(|| QkdError::InvalidParameter("PA block_needed overflow".into()))?;
            if block_cap < block_needed {
                return Err(QkdError::InsufficientSiftedBits {
                    needed: block_needed,
                    obtained: block_cap,
                });
            }
            total_secure_capacity = total_secure_capacity.checked_add(block_cap).ok_or_else(|| {
                QkdError::InvalidParameter("PA total_secure_capacity overflow".into())
            })?;
        }
        let confirm_overhead = 128usize
            .checked_mul(num_blocks)
            .ok_or_else(|| QkdError::InvalidParameter("PA confirm_overhead overflow".into()))?;
        let margin_overhead = margin
            .checked_mul(num_blocks)
            .ok_or_else(|| QkdError::InvalidParameter("PA margin_overhead overflow".into()))?;
        let needed_capacity = out_bits_total
            .checked_add(total_reconcil_leak)
            .and_then(|v| v.checked_add(confirm_overhead))
            .and_then(|v| v.checked_add(margin_overhead))
            .ok_or_else(|| QkdError::InvalidParameter("PA needed_capacity overflow".into()))?;
        if total_secure_capacity < needed_capacity {
            return Err(QkdError::InsufficientSiftedBits {
                needed: needed_capacity,
                obtained: total_secure_capacity,
            });
        }

        // Step 5: Privacy amplification via word-level Toeplitz 2-universal hashing.
        // Guard accumulated keys so any `?` error path wipes partial OTP material (M-06).
        struct KeyVecZeroizeGuard(Vec<u8>);
        impl Drop for KeyVecZeroizeGuard {
            fn drop(&mut self) {
                zeroize_slice(&mut self.0);
                self.0.clear();
            }
        }
        let mut alice_key = KeyVecZeroizeGuard(Vec::with_capacity(num_bytes));
        let mut bob_key = KeyVecZeroizeGuard(Vec::with_capacity(num_bytes));
        let mut word_cursor = 0usize;

        for (&rb, &ob) in block_raw_bits.iter().zip(block_out_bits.iter()) {
            let rw = rb / 64;
            let seed_words = toeplitz_seed_words(rb, ob);
            let mut seed = vec![0u64; seed_words];
            if let Err(e) = stream.fill_u64s(&mut seed) {
                zeroize_u64_slice(&mut seed);
                return Err(e);
            }

            let a_res = toeplitz_hash_u64(&alice_pa[word_cursor..word_cursor + rw], rb, &seed, ob);
            let mut a_hash = match a_res {
                Ok(h) => h,
                Err(e) => {
                    zeroize_u64_slice(&mut seed);
                    return Err(e);
                }
            };
            let b_res = toeplitz_hash_u64(&bob_pa[word_cursor..word_cursor + rw], rb, &seed, ob);
            zeroize_u64_slice(&mut seed);
            let mut b_hash = match b_res {
                Ok(h) => h,
                Err(e) => {
                    zeroize_u64_slice(&mut a_hash);
                    return Err(e);
                }
            };
            word_cursor += rw;

            let chunk_bytes = ob / 8;
            let mut a_bytes = u64s_to_bytes(&a_hash, chunk_bytes);
            let mut b_bytes = u64s_to_bytes(&b_hash, chunk_bytes);
            alice_key.0.extend_from_slice(&a_bytes);
            bob_key.0.extend_from_slice(&b_bytes);
            zeroize_slice(&mut a_bytes);
            zeroize_slice(&mut b_bytes);

            zeroize_u64_slice(&mut a_hash);
            zeroize_u64_slice(&mut b_hash);
        }

        // Explicit drop wipes all intermediate raw sifted material before returning.
        drop(alice_sifted_guard);
        drop(bob_sifted_guard);

        self.total_delivered_bytes += num_bytes as u64;

        Ok(Bb84ExchangeResult {
            alice_key: std::mem::take(&mut alice_key.0),
            bob_key: std::mem::take(&mut bob_key.0),
            qber,
            sifted_bits: total_sifted_bits,
            sampled_bits: sample_bits,
            signal_yield,
            decoy_yield,
            vacuum_yield,
            decoy_yield_ratio,
            single_photon_yield_lower_bound: y1_lower,
        })
    }
}

/// 128-bit universal Carter-Wegman confirmation tag over `u64` sifted key words in `F_(2^127 - 1)`.
pub(super) fn cw_confirm_tag_u64(words: &[u64], r: u128, s: u128) -> [u8; 16] {
    let r = reduce(r);
    let s = reduce(s);
    let mut acc = mul_mod(reduce(words.len() as u128), r);
    for &w in words {
        acc = mul_mod(add_mod(acc, w as u128), r);
    }
    add_mod(acc, s).to_le_bytes()
}

/// Cascade-style strided binary-search parity reconciliation for slightly noisy
/// honest channels (`0 < qber <= 0.11`). Scales initial block size with observed QBER,
/// uses coprime strides to permute bit positions across passes, and backtracks across
/// `&strides[..=pass_idx]` on each correction, returning the exact number of parity bits
/// leaked on the public classical channel.
fn reconcile_words_cascade(alice: &[u64], bob: &mut [u64], observed_qber: f64) -> usize {
    let total_bits = alice.len() * 64;
    if total_bits == 0 {
        return 0;
    }

    let est_qber = observed_qber.clamp(0.005, 0.25);
    let block_size = ((0.73 / est_qber).round() as usize)
        .clamp(8, 64)
        .min(total_bits);
    let candidate_strides = [1usize, 17, 53, 109, 227];
    let mut strides = Vec::with_capacity(4);
    for &s in &candidate_strides {
        if gcd(s, total_bits) == 1 {
            strides.push(s);
            if strides.len() == 4 {
                break;
            }
        }
    }
    if strides.is_empty() {
        strides.push(1);
    }

    let mut leaked = 0usize;
    let mut fixed_indices = Vec::new();

    for (pass_idx, &stride) in strides.iter().enumerate() {
        fixed_indices.clear();
        let mut start = 0usize;
        while start < total_bits {
            let end = (start + block_size).min(total_bits);
            leaked += 1;
            if strided_parity_diff(alice, bob, start, end, stride, total_bits) {
                let (fixed_pos, bits_leaked) =
                    strided_binary_search_fix(alice, bob, start, end, stride, total_bits);
                leaked += bits_leaked;
                fixed_indices.push(fixed_pos);
            }
            start = end;
        }

        // Cascade backtracking: whenever pass `pass_idx` flips a bit, re-check its
        // containing block across `&strides[..=pass_idx]` (no extra top-level parity bit
        // leaked since those block parities were already exchanged).
        if !fixed_indices.is_empty() {
            let mut worklist = fixed_indices.clone();
            while let Some(bit_pos) = worklist.pop() {
                for &prev_stride in &strides[..=pass_idx] {
                    // Find `t` such that `(t * prev_stride) % total_bits == bit_pos`.
                    let inv = mod_inverse(prev_stride, total_bits);
                    let t = ((bit_pos as u128 * inv as u128) % total_bits as u128) as usize;
                    let b_start = (t / block_size) * block_size;
                    let b_end = (b_start + block_size).min(total_bits);
                    if strided_parity_diff(alice, bob, b_start, b_end, prev_stride, total_bits) {
                        let (new_fix, bits_leaked) = strided_binary_search_fix(
                            alice,
                            bob,
                            b_start,
                            b_end,
                            prev_stride,
                            total_bits,
                        );
                        leaked += bits_leaked;
                        worklist.push(new_fix);
                    }
                }
            }
        }
    }

    leaked
}

const fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Modular inverse of `a` modulo `m` (assuming `gcd(a, m) == 1`) via extended Euclid.
fn mod_inverse(a: usize, m: usize) -> usize {
    let (mut t, mut new_t) = (0i128, 1i128);
    let (mut r, mut new_r) = (m as i128, (a % m) as i128);
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if t < 0 {
        t += m as i128;
    }
    t as usize
}

#[inline]
fn get_bit(words: &[u64], idx: usize) -> u64 {
    (words[idx / 64] >> (idx % 64)) & 1
}

#[inline]
fn flip_bit(words: &mut [u64], idx: usize) {
    words[idx / 64] ^= 1u64 << (idx % 64);
}

#[inline]
pub(super) fn strided_index(t: usize, stride: usize, total_bits: usize) -> usize {
    if stride == 1 {
        t
    } else {
        (((t as u128) * (stride as u128)) % (total_bits as u128)) as usize
    }
}

fn strided_parity_diff(
    alice: &[u64],
    bob: &[u64],
    start: usize,
    end: usize,
    stride: usize,
    total_bits: usize,
) -> bool {
    let mut diff = 0u64;
    for t in start..end {
        let pos = strided_index(t, stride, total_bits);
        diff ^= get_bit(alice, pos) ^ get_bit(bob, pos);
    }
    diff != 0
}

fn strided_binary_search_fix(
    alice: &[u64],
    bob: &mut [u64],
    mut lo: usize,
    mut hi: usize,
    stride: usize,
    total_bits: usize,
) -> (usize, usize) {
    let mut leaked = 0usize;
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        leaked += 1;
        if strided_parity_diff(alice, bob, lo, mid, stride, total_bits) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    let pos = strided_index(lo, stride, total_bits);
    if get_bit(alice, pos) != get_bit(bob, pos) {
        flip_bit(bob, pos);
    }
    (pos, leaked)
}

impl<E: EntropySource> QkdKeyProvider for Bb84Channel<E> {
    fn get_key(&mut self, _peer_id: &str, num_bytes: usize) -> Result<Vec<u8>, QkdError> {
        let mut result = self.exchange_key(num_bytes)?;
        zeroize_slice(&mut result.bob_key);
        Ok(std::mem::take(&mut result.alice_key))
    }

    fn status(&self, _peer_id: &str) -> QkdLinkStatus {
        QkdLinkStatus {
            stored_key_bytes: 0,
            max_key_bytes: 0,
            last_qber: self.last_qber,
            total_delivered_bytes: self.total_delivered_bytes,
        }
    }

    fn is_simulation_only(&self) -> bool {
        true
    }
}

// ============================================================================
// 5. Pre-Buffered Multi-Channel High-Throughput QKD Key Pool
// ============================================================================

/// Configuration for `BufferedQkdPool`.
#[derive(Debug, Clone)]
pub struct PoolConfig {
    /// Total ring buffer capacity in purified key bytes (default: 256 KiB).
    pub capacity_bytes: usize,
    /// Automatic background replenishment threshold in bytes (default: 64 KiB).
    pub low_watermark_bytes: usize,
    /// Key bytes generated per individual channel refill batch (default: 16 KiB).
    pub refill_chunk_bytes: usize,
    /// Number of parallel QKD channel worker threads (default: 4).
    pub num_channels: usize,
    /// Underlying BB84 + Decoy-State configuration shared by all parallel channels.
    pub channel_config: Bb84Config,
}

impl Default for PoolConfig {
    fn default() -> Self {
        Self {
            capacity_bytes: 256 * 1024,
            low_watermark_bytes: 64 * 1024,
            refill_chunk_bytes: 16 * 1024,
            num_channels: 4,
            channel_config: Bb84Config::default(),
        }
    }
}

impl PoolConfig {
    /// Validate pool sizing and channel configuration.
    pub fn validate(&self) -> Result<(), QkdError> {
        if self.capacity_bytes == 0 {
            return Err(QkdError::InvalidParameter(
                "capacity_bytes must be > 0".into(),
            ));
        }
        if self.low_watermark_bytes > self.capacity_bytes {
            return Err(QkdError::InvalidParameter(
                "low_watermark_bytes cannot exceed capacity_bytes".into(),
            ));
        }
        if self.refill_chunk_bytes == 0 {
            return Err(QkdError::InvalidParameter(
                "refill_chunk_bytes must be > 0".into(),
            ));
        }
        if self.num_channels == 0 {
            return Err(QkdError::InvalidParameter(
                "num_channels must be >= 1".into(),
            ));
        }
        self.channel_config.validate()
    }
}

struct PoolInner {
    ring: Vec<u8>,
    capacity: usize,
    head: usize,
    len: usize,
    in_flight_bytes: usize,
    low_watermark: usize,
    refill_chunk: usize,
    refilling: bool,
    shutdown: bool,
    last_error: Option<QkdError>,
    last_qber: f64,
    total_served: u64,
    total_generated: u64,
    refill_batches: u64,
}

impl PoolInner {
    fn push_bytes(&mut self, src: &[u8]) -> usize {
        let free = self.capacity - self.len;
        let to_write = free.min(src.len());
        if to_write == 0 {
            return 0;
        }
        let tail = (self.head + self.len) % self.capacity;
        let first_part = to_write.min(self.capacity - tail);
        self.ring[tail..tail + first_part].copy_from_slice(&src[..first_part]);
        if first_part < to_write {
            let second_part = to_write - first_part;
            self.ring[..second_part].copy_from_slice(&src[first_part..to_write]);
        }
        self.len += to_write;
        to_write
    }

    fn pop_and_zeroize(&mut self, dst: &mut [u8]) -> usize {
        let to_read = self.len.min(dst.len());
        if to_read == 0 {
            return 0;
        }
        let first_part = to_read.min(self.capacity - self.head);
        dst[..first_part].copy_from_slice(&self.ring[self.head..self.head + first_part]);
        zeroize_slice(&mut self.ring[self.head..self.head + first_part]);

        if first_part < to_read {
            let second_part = to_read - first_part;
            dst[first_part..to_read].copy_from_slice(&self.ring[..second_part]);
            zeroize_slice(&mut self.ring[..second_part]);
        }

        self.head = (self.head + to_read) % self.capacity;
        self.len -= to_read;
        self.total_served += to_read as u64;
        to_read
    }
}

struct SharedPool {
    state: Mutex<PoolInner>,
    refill_cv: Condvar,
    data_cv: Condvar,
}

/// Pre-buffered, multi-channel QKD OTP key pool for high-TPS bursts.
///
/// Serves purified OTP key bytes directly from RAM with zero live photon latency,
/// immediately wipes every consumed ring-buffer segment using `zeroize_slice`, and
/// automatically replenishes across multiple parallel `Bb84Channel` workers whenever
/// available key material drops below `low_watermark_bytes`.
pub struct BufferedQkdPool {
    shared: Arc<SharedPool>,
    workers: Vec<JoinHandle<()>>,
}

#[cfg(test)]
impl BufferedQkdPool {
    pub(super) fn set_test_last_error(&self, err: QkdError) {
        let mut st = self.shared.state.lock().unwrap();
        st.last_error = Some(err);
    }
}

impl BufferedQkdPool {
    /// Construct a new `BufferedQkdPool`, launch `config.num_channels` parallel QKD worker
    /// threads, and pre-fill the ring buffer to full capacity before returning.
    pub fn new(config: PoolConfig) -> Result<Self, QkdError> {
        config.validate()?;

        let shared = Arc::new(SharedPool {
            state: Mutex::new(PoolInner {
                ring: vec![0u8; config.capacity_bytes],
                capacity: config.capacity_bytes,
                head: 0,
                len: 0,
                in_flight_bytes: 0,
                low_watermark: config.low_watermark_bytes,
                refill_chunk: config.refill_chunk_bytes.min(config.capacity_bytes),
                refilling: true,
                shutdown: false,
                last_error: None,
                last_qber: 0.0,
                total_served: 0,
                total_generated: 0,
                refill_batches: 0,
            }),
            refill_cv: Condvar::new(),
            data_cv: Condvar::new(),
        });

        let mut workers = Vec::with_capacity(config.num_channels);
        for idx in 0..config.num_channels {
            let shared_clone = Arc::clone(&shared);
            let ch_cfg = config.channel_config.clone();
            match thread::Builder::new()
                .name(format!("vernam-qkd-ch-{idx}"))
                .spawn(move || Self::worker_loop(shared_clone, ch_cfg))
            {
                Ok(handle) => workers.push(handle),
                Err(e) => {
                    {
                        let mut guard = shared.state.lock().expect("pool mutex poisoned");
                        guard.shutdown = true;
                        shared.refill_cv.notify_all();
                        shared.data_cv.notify_all();
                    }
                    for h in workers.drain(..) {
                        let _ = h.join();
                    }
                    let mut guard = shared.state.lock().expect("pool mutex poisoned");
                    zeroize_slice(&mut guard.ring);
                    return Err(QkdError::EntropyFailure(format!(
                        "failed to spawn QKD worker thread: {e}"
                    )));
                }
            }
        }

        let pool = Self { shared, workers };

        // Wait until the initial pre-fill completes (or a channel error occurs).
        let mut guard = pool.shared.state.lock().expect("pool mutex poisoned");
        while guard.len < guard.capacity && guard.last_error.is_none() {
            guard = pool.shared.data_cv.wait(guard).expect("pool mutex poisoned");
        }
        if let Some(err) = guard.last_error.clone() {
            drop(guard);
            // `pool` drops here, shutting down workers and zeroizing buffer cleanly.
            return Err(err);
        }
        drop(guard);

        Ok(pool)
    }

    fn worker_loop(shared: Arc<SharedPool>, channel_config: Bb84Config) {
        let mut channel = match Bb84Channel::new(channel_config, OsEntropySource::new()) {
            Ok(ch) => ch,
            Err(err) => {
                let mut guard = shared.state.lock().expect("pool mutex poisoned");
                guard.last_error = Some(err);
                guard.refilling = false;
                shared.data_cv.notify_all();
                return;
            }
        };

        loop {
            let to_generate = {
                let mut guard = shared.state.lock().expect("pool mutex poisoned");
                loop {
                    if guard.shutdown {
                        return;
                    }
                    let projected = guard.len + guard.in_flight_bytes;
                    if projected < guard.low_watermark {
                        guard.refilling = true;
                    }
                    let deficit = guard.capacity.saturating_sub(projected);
                    if guard.refilling && deficit > 0 && guard.last_error.is_none() {
                        let batch = deficit.min(guard.refill_chunk);
                        guard.in_flight_bytes += batch;
                        break batch;
                    }
                    guard = shared.refill_cv.wait(guard).expect("pool mutex poisoned");
                }
            };

            // Generate purified QKD key material outside the lock for true multi-channel speed.
            let res = channel.exchange_key(to_generate);

            let mut guard = shared.state.lock().expect("pool mutex poisoned");
            guard.in_flight_bytes = guard.in_flight_bytes.saturating_sub(to_generate);

            match res {
                Ok(mut exchange) => {
                    zeroize_slice(&mut exchange.bob_key);
                    // H-10: Check latched `last_error` / `shutdown` BEFORE writing any in-flight
                    // completion bytes into the ring buffer or overwriting `last_qber`!
                    if guard.shutdown || guard.last_error.is_some() {
                        zeroize_slice(&mut exchange.alice_key);
                        shared.data_cv.notify_all();
                    } else {
                        let written = guard.push_bytes(&exchange.alice_key);
                        zeroize_slice(&mut exchange.alice_key);

                        guard.last_qber = exchange.qber;
                        guard.total_generated += written as u64;
                        guard.refill_batches += 1;

                        if guard.len >= guard.capacity {
                            guard.refilling = false;
                        }
                        shared.data_cv.notify_all();
                    }
                }
                Err(err) => {
                    // H-09 / H-10: Fail closed immediately on eavesdropper/decoy error by
                    // zeroizing and discarding ALL buffered ring keys and recording eavesdropper
                    // QBER before waking waiters!
                    if let QkdError::EavesdropperDetected { qber, .. } = &err {
                        guard.last_qber = *qber;
                    }
                    zeroize_slice(&mut guard.ring);
                    guard.head = 0;
                    guard.len = 0;
                    guard.last_error = Some(err);
                    guard.refilling = false;
                    shared.data_cv.notify_all();
                }
            }
        }
    }

    /// Allocate `num_bytes` of purified OTP key material from the pre-buffered RAM pool.
    pub fn allocate(&self, num_bytes: usize) -> Result<Vec<u8>, QkdError> {
        let mut out = vec![0u8; num_bytes];
        if let Err(err) = self.allocate_into(&mut out) {
            zeroize_slice(&mut out);
            return Err(err);
        }
        Ok(out)
    }

    /// Zero-allocation fast path: fill `dst` directly from the pre-buffered RAM ring,
    /// wiping consumed ring regions via `zeroize_slice` and waking background workers
    /// if the buffer drops below `low_watermark_bytes`.
    pub fn allocate_into(&self, dst: &mut [u8]) -> Result<(), QkdError> {
        if dst.is_empty() {
            return Ok(());
        }

        let mut offset = 0usize;
        let mut guard = self.shared.state.lock().expect("pool mutex poisoned");

        while offset < dst.len() {
            // H-09: Check latched channel error BEFORE serving any buffered ring bytes!
            if let Some(err) = guard.last_error.clone() {
                zeroize_slice(&mut guard.ring);
                guard.head = 0;
                guard.len = 0;
                zeroize_slice(&mut dst[..offset]);
                return Err(err);
            }
            if guard.len > 0 {
                let taken = guard.pop_and_zeroize(&mut dst[offset..]);
                offset += taken;

                let projected = guard.len + guard.in_flight_bytes;
                if projected < guard.low_watermark {
                    guard.refilling = true;
                }
                if guard.refilling && projected < guard.capacity && guard.last_error.is_none() {
                    self.shared.refill_cv.notify_all();
                }
            } else {
                if guard.shutdown {
                    let avail = guard.len;
                    zeroize_slice(&mut dst[..offset]);
                    return Err(QkdError::PoolExhausted {
                        requested: dst.len(),
                        available: avail,
                    });
                }
                guard.refilling = true;
                self.shared.refill_cv.notify_all();
                guard = self.shared.data_cv.wait(guard).expect("pool mutex poisoned");
            }
        }

        Ok(())
    }

    /// Explicitly request background replenishment if below capacity.
    pub fn trigger_replenish(&self) {
        let mut guard = self.shared.state.lock().expect("pool mutex poisoned");
        if guard.len < guard.capacity && guard.last_error.is_none() {
            guard.refilling = true;
            self.shared.refill_cv.notify_all();
        }
    }

    /// Block until the pool reaches at least `target_bytes` or `timeout` expires.
    /// Returns `true` if `target_bytes` is available.
    pub fn wait_for_bytes(&self, target_bytes: usize, timeout: Duration) -> bool {
        let mut guard = self.shared.state.lock().expect("pool mutex poisoned");
        let target = target_bytes.min(guard.capacity);
        let deadline = std::time::Instant::now() + timeout;

        while guard.len < target && guard.last_error.is_none() && !guard.shutdown {
            let now = std::time::Instant::now();
            if now >= deadline {
                return false;
            }
            let (new_guard, wait_res) = self
                .shared
                .data_cv
                .wait_timeout(guard, deadline - now)
                .expect("pool mutex poisoned");
            guard = new_guard;
            if wait_res.timed_out() {
                break;
            }
        }

        // H-10: Immediately return false whenever the pool is tainted or shut down!
        guard.last_error.is_none() && !guard.shutdown && guard.len >= target
    }

    /// Number of purified OTP key bytes currently buffered and ready in RAM.
    pub fn available_bytes(&self) -> usize {
        self.shared.state.lock().expect("pool mutex poisoned").len
    }

    /// Configured ring buffer capacity in bytes.
    pub fn capacity_bytes(&self) -> usize {
        self.shared
            .state
            .lock()
            .expect("pool mutex poisoned")
            .capacity
    }

    /// Configured automatic replenishment low-watermark threshold in bytes.
    pub fn low_watermark_bytes(&self) -> usize {
        self.shared
            .state
            .lock()
            .expect("pool mutex poisoned")
            .low_watermark
    }

    /// Total purified key bytes served since pool creation.
    pub fn total_bytes_served(&self) -> u64 {
        self.shared
            .state
            .lock()
            .expect("pool mutex poisoned")
            .total_served
    }

    /// Total purified key bytes produced by QKD channels since pool creation.
    pub fn total_bytes_generated(&self) -> u64 {
        self.shared
            .state
            .lock()
            .expect("pool mutex poisoned")
            .total_generated
    }

    /// Total completed refill batches across all parallel channels.
    pub fn refill_batches(&self) -> u64 {
        self.shared
            .state
            .lock()
            .expect("pool mutex poisoned")
            .refill_batches
    }
}

impl QkdKeyProvider for BufferedQkdPool {
    fn get_key(&mut self, _peer_id: &str, num_bytes: usize) -> Result<Vec<u8>, QkdError> {
        self.allocate(num_bytes)
    }

    fn status(&self, _peer_id: &str) -> QkdLinkStatus {
        let guard = self.shared.state.lock().expect("pool mutex poisoned");
        QkdLinkStatus {
            stored_key_bytes: guard.len,
            max_key_bytes: guard.capacity,
            last_qber: guard.last_qber,
            total_delivered_bytes: guard.total_served,
        }
    }

    fn is_simulation_only(&self) -> bool {
        true
    }
}

impl Drop for BufferedQkdPool {
    fn drop(&mut self) {
        {
            let mut guard = self.shared.state.lock().expect("pool mutex poisoned");
            guard.shutdown = true;
            self.shared.refill_cv.notify_all();
            self.shared.data_cv.notify_all();
        }
        for handle in self.workers.drain(..) {
            let _ = handle.join();
        }
        let mut guard = self.shared.state.lock().expect("pool mutex poisoned");
        zeroize_slice(&mut guard.ring);
        guard.len = 0;
        guard.head = 0;
    }
}

} // mod sim_qkd

#[cfg(any(test, all(feature = "bench-sim", not(feature = "mainnet"))))]
pub use sim_qkd::{
    AttackProfile, Bb84Channel, Bb84Config, Bb84ExchangeResult, BufferedQkdPool, PoolConfig,
};

// ============================================================================
// 6. Comprehensive Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use sim_qkd::{cw_confirm_tag_u64, strided_index};
    use std::io::Write;
    use std::time::Instant;

    /// Slow, textbook bit-by-bit Toeplitz reference implementation for exact verification.
    fn toeplitz_reference_bit_by_bit(
        raw: &[u64],
        raw_bits: usize,
        seed: &[u64],
        out_bits: usize,
    ) -> Vec<u64> {
        if out_bits == 0 {
            return Vec::new();
        }
        let mut out = vec![0u64; out_bits.div_ceil(64)];
        for i in 0..out_bits {
            let mut bit = 0u64;
            for j in 0..raw_bits {
                let s_idx = (out_bits - 1 - i) + j;
                let t_ij = (seed[s_idx / 64] >> (s_idx % 64)) & 1;
                let x_j = (raw[j / 64] >> (j % 64)) & 1;
                bit ^= t_ij & x_j;
            }
            out[i / 64] |= bit << (i % 64);
        }
        out
    }

    #[test]
    fn test_clean_bb84_exchange_identical_keys_zero_qber() {
        let mut ch = Bb84Channel::default_channel();
        let res = ch.exchange_key(512).expect("clean BB84 exchange should succeed");

        assert_eq!(res.alice_key.len(), 512);
        assert_eq!(res.bob_key.len(), 512);
        assert_eq!(res.alice_key, res.bob_key);
        assert_eq!(res.qber, 0.0);
        assert!(res.decoy_yield_ratio > 0.65 && res.decoy_yield_ratio < 1.08);
        assert!(res.single_photon_yield_lower_bound > 0.4);

        // Verify ETSI GS QKD 014 trait interface & field element derivation.
        let key_via_trait = ch.get_key("peer-validator-01", 64).unwrap();
        assert_eq!(key_via_trait.len(), 64);
        let fe = ch.get_field_element("peer-validator-01").unwrap();
        assert!(fe < PRIME_P);
    }

    #[test]
    fn test_noisy_honest_bb84_reconciles_identical_keys() {
        let cfg = Bb84Config {
            intrinsic_error_rate: 0.02, // 2% optical fiber noise, well below 11% bound
            ..Bb84Config::default()
        };
        let mut ch = Bb84Channel::new(cfg, OsEntropySource::new()).unwrap();
        let res = ch.exchange_key(128).expect("2% noisy honest channel should succeed");
        assert_eq!(res.alice_key, res.bob_key);
        assert!(res.qber < BB84_QBER_ABORT_THRESHOLD);
    }

    #[test]
    fn test_intercept_resend_eavesdropper_detected() {
        let mut ch = Bb84Channel::with_attack(AttackProfile::InterceptResend {
            intercept_rate: 1.0,
        });
        let err = ch
            .exchange_key(64)
            .expect_err("full intercept-resend eavesdropper must be detected");

        match err {
            QkdError::EavesdropperDetected { qber, threshold } => {
                assert_eq!(threshold, BB84_QBER_ABORT_THRESHOLD);
                assert!(
                    qber > BB84_QBER_ABORT_THRESHOLD,
                    "expected QBER > 0.11, got {qber}"
                );
            }
            other => panic!("expected EavesdropperDetected, got {other:?}"),
        }
    }

    #[test]
    fn test_decoy_state_pns_attack_detected() {
        let mut ch = Bb84Channel::with_attack(AttackProfile::PhotonNumberSplitting {
            single_photon_block_rate: 0.85,
            multiphoton_transmittance: 1.0,
        });
        let err = ch
            .exchange_key(64)
            .expect_err("PNS attack must trigger decoy-state anomaly detection");

        match err {
            QkdError::DecoyAnomalyDetected {
                signal_yield,
                decoy_yield,
                ratio,
            } => {
                assert!(signal_yield > 0.0);
                assert!(decoy_yield > 0.0);
                assert!(
                    ratio > 1.08,
                    "expected PNS normalized yield ratio > 1.08, got {ratio}"
                );
            }
            other => panic!("expected DecoyAnomalyDetected, got {other:?}"),
        }
    }

    #[test]
    fn test_decoy_state_selective_signal_attenuation_detected() {
        let mut ch = Bb84Channel::with_attack(AttackProfile::SelectiveSignalAttenuation {
            signal_attenuation_factor: 0.35,
        });
        let err = ch
            .exchange_key(64)
            .expect_err("selective signal attenuation must trigger decoy anomaly");

        assert!(
            matches!(err, QkdError::DecoyAnomalyDetected { .. }),
            "expected DecoyAnomalyDetected, got {err:?}"
        );
    }

    #[test]
    fn test_toeplitz_hash_u64_exactness_determinism_balance_and_speed() {
        let mut os = OsEntropySource::new();

        // 1. Exact bit-for-bit agreement with textbook reference across edge-case dimensions.
        let dims: [(usize, usize); 10] = [
            (0, 0),
            (1, 1),
            (7, 5),
            (63, 63),
            (64, 64),
            (65, 65),
            (127, 64),
            (128, 129),
            (255, 130),
            (513, 257),
        ];

        for (raw_bits, out_bits) in dims {
            let mut raw_bytes = vec![0u8; raw_bits.div_ceil(8)];
            os.fill_random(&mut raw_bytes).unwrap();
            let raw = bytes_to_u64s(&raw_bytes);

            let seed_words = toeplitz_seed_words(raw_bits, out_bits);
            let mut seed_bytes = vec![0u8; seed_words * 8];
            os.fill_random(&mut seed_bytes).unwrap();
            let seed = bytes_to_u64s(&seed_bytes);

            let fast = toeplitz_hash_u64(&raw, raw_bits, &seed, out_bits).unwrap();
            let slow = toeplitz_reference_bit_by_bit(&raw, raw_bits, &seed, out_bits);
            assert_eq!(
                fast, slow,
                "mismatch for raw_bits={raw_bits}, out_bits={out_bits}"
            );

            // Determinism check: identical inputs produce identical outputs.
            let fast2 = toeplitz_hash_u64(&raw, raw_bits, &seed, out_bits).unwrap();
            assert_eq!(fast, fast2);
        }

        // 2. Avalanche & monobit balance check on 4096 -> 2048 bits.
        let raw_bits = 4096;
        let out_bits = 2048;
        let mut raw_bytes = vec![0u8; raw_bits / 8];
        let mut seed_bytes = vec![0u8; toeplitz_seed_words(raw_bits, out_bits) * 8];
        os.fill_random(&mut raw_bytes).unwrap();
        os.fill_random(&mut seed_bytes).unwrap();
        let mut raw = bytes_to_u64s(&raw_bytes);
        let seed = bytes_to_u64s(&seed_bytes);

        let h1 = toeplitz_hash_u64(&raw, raw_bits, &seed, out_bits).unwrap();
        let h1_bytes = u64s_to_bytes(&h1, out_bits / 8);
        let health = check_entropy_health(&h1_bytes, 6.0)
            .expect("Toeplitz output should pass monobit uniformity sanity check");
        assert!(
            (health.ones_ratio - 0.5).abs() < 0.08,
            "unexpected monobit bias: {:.4}",
            health.ones_ratio
        );

        // Flip a single input bit: ~50% of output bits should flip (avalanche).
        raw[17] ^= 1u64 << 23;
        let h2 = toeplitz_hash_u64(&raw, raw_bits, &seed, out_bits).unwrap();
        let diff_bits: usize = h1
            .iter()
            .zip(h2.iter())
            .map(|(a, b)| (a ^ b).count_ones() as usize)
            .sum();
        let flip_ratio = diff_bits as f64 / out_bits as f64;
        assert!(
            (0.40..=0.60).contains(&flip_ratio),
            "expected ~50% avalanche flip ratio, got {flip_ratio:.4}"
        );

        // 3. Speed benchmark: 64 blocks of 4096 -> 2048 bits (16 KiB purified output).
        let start = Instant::now();
        let mut checksum = 0u64;
        for _ in 0..64 {
            let out = toeplitz_hash_u64(&raw, raw_bits, &seed, out_bits).unwrap();
            checksum ^= out[0];
        }
        let elapsed = start.elapsed();
        assert_ne!(checksum, u64::MAX); // Prevent dead-code elimination
        assert!(
            elapsed < Duration::from_secs(2),
            "toeplitz_hash_u64 unexpectedly slow: {elapsed:?}"
        );
    }

    #[test]
    fn test_hardware_qrng_adapter_health_checks() {
        // LOW-6: /dev/urandom MUST be rejected as a hardware QRNG device!
        #[cfg(unix)]
        {
            let mut os_prng = HardwareQrngAdapter::with_path("/dev/urandom");
            assert!(
                os_prng.run_health_check(256).is_err(),
                "LOW-6: /dev/urandom must be rejected by HardwareQrngAdapter"
            );
        }

        // Healthy stream via test regular-file mock containing OS-random bytes.
        let good_path = std::env::temp_dir().join(format!(
            "vernam_qrng_healthy_{}.bin",
            std::process::id()
        ));
        {
            let mut raw = vec![0u8; 4096];
            fill_os_random(&mut raw);
            let mut f = File::create(&good_path).unwrap();
            f.write_all(&raw).unwrap();
        }
        let mut healthy = HardwareQrngAdapter::with_regular_file_for_test(&good_path);
        let stats = healthy.run_health_check(256).unwrap();
        assert_eq!(stats.total_bits, 2048);
        assert!(stats.z_score < 6.0);

        let mut buf = [0u8; 64];
        healthy.fill_random(&mut buf).unwrap();
        assert!(buf.iter().any(|&b| b != 0));
        let _ = std::fs::remove_file(&good_path);

        // Stuck-at-zero regular file: rejected by char-device guard on Unix, and fails health
        // check when explicitly opened in test regular-file mode.
        let bad_path = std::env::temp_dir().join(format!(
            "vernam_qrng_stuck_{}.bin",
            std::process::id()
        ));
        {
            let mut f = File::create(&bad_path).unwrap();
            f.write_all(&[0u8; 512]).unwrap();
        }
        #[cfg(unix)]
        {
            let mut reg_reject = HardwareQrngAdapter::with_path(&bad_path);
            let err = reg_reject
                .fill_random(&mut buf)
                .expect_err("M-27: regular file must be rejected by char-device check");
            assert!(matches!(err, QkdError::EntropyFailure(_)));
        }
        let mut broken = HardwareQrngAdapter::with_regular_file_for_test(&bad_path);
        let err = broken
            .fill_random(&mut buf)
            .expect_err("stuck QRNG output must fail health check");
        assert!(matches!(err, QkdError::EntropyHealthCheckFailed { .. }));
        // Verify buffer was wiped after failed health check.
        assert!(buf.iter().all(|&b| b == 0));

        let _ = std::fs::remove_file(&bad_path);
    }

    #[test]
    fn test_buffered_qkd_pool_burst_and_auto_replenish() {
        let cfg = PoolConfig {
            capacity_bytes: 32 * 1024,
            low_watermark_bytes: 16 * 1024,
            refill_chunk_bytes: 8 * 1024,
            num_channels: 4,
            channel_config: Bb84Config::default(),
        };

        let mut pool = BufferedQkdPool::new(cfg).expect("pool pre-fill should succeed");
        assert_eq!(pool.available_bytes(), 32 * 1024);

        // Rapid burst: 640 allocations of 32 bytes = 20 KiB (drops below 16 KiB watermark).
        let burst_start = Instant::now();
        let mut keys = Vec::with_capacity(640);
        for _ in 0..640 {
            let k = pool.get_key("validator-mesh", 32).unwrap();
            assert_eq!(k.len(), 32);
            keys.push(k);
        }
        let burst_elapsed = burst_start.elapsed();
        assert!(
            burst_elapsed < Duration::from_millis(250),
            "RAM-buffered burst should be sub-millisecond/fast, took {burst_elapsed:?}"
        );

        // Spot-check that keys are unique (never reused from wiped ring slots).
        assert_ne!(keys[0], keys[1]);
        assert_ne!(keys[0], keys[639]);
        assert_eq!(pool.total_bytes_served(), 640 * 32);

        // Wait for automatic background replenishment to bring pool back to full capacity.
        let replenished = pool.wait_for_bytes(32 * 1024, Duration::from_secs(5));
        assert!(
            replenished,
            "pool should auto-replenish to full capacity after dropping below low watermark"
        );
        assert!(pool.total_bytes_generated() >= 48 * 1024);

        // Verify zero-alloc `allocate_into` and ETSI status reporting.
        let mut scratch = [0u8; 128];
        pool.allocate_into(&mut scratch).unwrap();
        let status = pool.status("validator-mesh");
        assert_eq!(status.max_key_bytes, 32 * 1024);
        assert_eq!(status.last_qber, 0.0);
        assert_eq!(status.total_delivered_bytes, 640 * 32 + 128);
        zeroize_slice(&mut scratch);
    }

    #[test]
    fn test_buffered_qkd_pool_aborts_on_compromised_channel() {
        let cfg = PoolConfig {
            capacity_bytes: 4096,
            low_watermark_bytes: 2048,
            refill_chunk_bytes: 1024,
            num_channels: 2,
            channel_config: Bb84Config {
                attack: AttackProfile::InterceptResend {
                    intercept_rate: 1.0,
                },
                ..Bb84Config::default()
            },
        };
        let err = match BufferedQkdPool::new(cfg) {
            Ok(_) => panic!("compromised QKD channels must prevent pool initialization"),
            Err(e) => e,
        };
        assert!(matches!(err, QkdError::EavesdropperDetected { .. }));
    }

    #[test]
    fn test_qkd_confirmation_tag_and_strided_index_overflow_safety() {
        let a = [0x1122_3344_5566_7788u64, 0x99AA_BBCC_DDEE_FF00u64];
        let mut b = a;
        let r = 0x1234_5678_9ABC_DEF1u128;
        let s = 0x0FED_CBA9_8765_4321u128;
        assert_eq!(cw_confirm_tag_u64(&a, r, s), cw_confirm_tag_u64(&b, r, s));
        b[1] ^= 1u64 << 17;
        assert_ne!(cw_confirm_tag_u64(&a, r, s), cw_confirm_tag_u64(&b, r, s));

        // Ensure u128 arithmetic avoids usize multiplication overflow in strided_index.
        let large_total = (usize::MAX / 4).max(1024);
        let idx = strided_index(large_total - 1, 227, large_total);
        assert!(idx < large_total);

        // H-08 regression: check_entropy_health rejects alternating [0xAA, 0x55, ...] pattern!
        let mut alt = vec![0u8; 64];
        for (i, b) in alt.iter_mut().enumerate() {
            *b = if i % 2 == 0 { 0xAA } else { 0x55 };
        }
        assert!(
            check_entropy_health(&alt, 6.0).is_err(),
            "H-08: alternating 0xAA/0x55 pattern must fail entropy health check"
        );

        // H-10 regression: exchange_key(0), NaN AttackProfile, and high dark_count_rate!
        let mut ch0 = Bb84Channel::default_channel();
        assert!(ch0.exchange_key(0).is_err(), "H-10: exchange_key(0) must fail closed");
        let mut ch_nan = Bb84Channel::with_attack(AttackProfile::InterceptResend {
            intercept_rate: f64::NAN,
        });
        assert!(
            ch_nan.exchange_key(32).is_err(),
            "H-10: NaN AttackProfile must be rejected"
        );
        let dark_cfg = Bb84Config {
            dark_count_rate: 0.49,
            ..Bb84Config::default()
        };
        let mut ch_dark = Bb84Channel::new(dark_cfg, OsEntropySource::new()).unwrap();
        assert!(
            matches!(
                ch_dark.exchange_key(32),
                Err(QkdError::EavesdropperDetected { .. }) | Err(QkdError::DecoyAnomalyDetected { .. })
            ),
            "H-10: dark_count_rate=0.49 must raise QBER and abort"
        );

        // H-09 regression: BufferedQkdPool::allocate_into MUST fail closed immediately if
        // last_error is latched, even while buffered bytes exist in the ring!
        let pool = BufferedQkdPool::new(PoolConfig {
            capacity_bytes: 2048,
            low_watermark_bytes: 1024,
            refill_chunk_bytes: 512,
            num_channels: 1,
            channel_config: Bb84Config::default(),
        })
        .unwrap();
        assert!(pool.available_bytes() > 0);
        pool.set_test_last_error(QkdError::EavesdropperDetected {
            qber: 0.25,
            threshold: 0.11,
        });
        let mut dst = [0xFFu8; 32];
        assert!(matches!(
            pool.allocate_into(&mut dst),
            Err(QkdError::EavesdropperDetected { .. })
        ));
        assert_eq!(pool.available_bytes(), 0);
        // H-10: wait_for_bytes MUST return false immediately when tainted (even for target=0!).
        assert!(!pool.wait_for_bytes(0, Duration::from_millis(50)));
        assert!(!pool.wait_for_bytes(32, Duration::from_millis(50)));

        // M-12: HardwareQrngAdapter::fill_random MUST zeroize caller buffer on EVERY Err path!
        let mut bad_qrng = HardwareQrngAdapter::with_path("/nonexistent/vernam-qrng-r7-test");
        let mut small_buf = [0xA5u8; 16];
        assert!(bad_qrng.fill_random(&mut small_buf).is_err());
        assert_eq!(small_buf, [0u8; 16], "M-12: small caller buf must be zeroized on Err");
        let mut large_buf = [0x5Au8; 64];
        assert!(bad_qrng.fill_random(&mut large_buf).is_err());
        assert_eq!(large_buf, [0u8; 64], "M-12: large caller buf must be zeroized on Err");

        // M-06: Bb84ExchangeResult redacts OTP keys in Debug.
        let mut bb = Bb84Channel::default_channel();
        let ex = bb.exchange_key(32).unwrap();
        let dbg = format!("{ex:?}");
        assert!(dbg.contains("[REDACTED]"));
        assert!(!dbg.contains(&format!("{:?}", ex.alice_key)));

        // L-01: Exact Wald-Wolfowitz runs standard deviation (2 * sqrt(n) * pq, NOT sqrt(2) inflated).
        // Construct a balanced 128-bit buffer (64 ones, 64 zeros) with 7.0 sigma excess runs:
        // expected_runs = 65, exact std_runs = 2 * sqrt(128) * 0.25 = 5.6569.
        // 105 runs -> z_exact = 40 / 5.6569 = 7.07 > 6.0 (MUST fail), whereas inflated
        // std_runs = 8.0 gave z_buggy = 5.0 < 6.0 (falsely passed)!
        // Build 16 bytes with balanced bits and ~105 runs: 13 bytes of 0xAA (8 runs each = 104
        // transitions across 104 bits -> ~104 runs) + 3 bytes of 0x0F (2 runs each, balanced).
        let mut buf_l01 = [0xAAu8; 16];
        buf_l01[13] = 0x0F;
        buf_l01[14] = 0x0F;
        buf_l01[15] = 0x0F;
        // Ones = 13*4 + 3*4 = 64 (exact 50% monobit), runs = 104 + 4 = 108 -> z_exact ~ 7.6 > 6.0,
        // while z_inflated = 5.37 < 6.0!
        assert!(
            matches!(
                check_entropy_health(&buf_l01, 6.0),
                Err(QkdError::EntropyHealthCheckFailed { .. })
            ),
            "L-01: 7.6-sigma runs deviation must fail the 6.0-sigma runs gate"
        );
    }

    #[test]
    fn test_r11_m07_m08_qkd_pa_margin_bounds_and_finite_size_decoy_y1_lower() {
        // M-07: pa_security_margin_bits < 64 (including 0) and > 4096 (including usize::MAX)
        // MUST fail validation cleanly!
        for bad_margin in [0usize, 32, 63, 4097, usize::MAX] {
            let cfg = Bb84Config {
                pa_security_margin_bits: bad_margin,
                ..Bb84Config::default()
            };
            assert!(
                matches!(cfg.validate(), Err(QkdError::InvalidParameter(_))),
                "M-07: pa_security_margin_bits={bad_margin} must be rejected"
            );
        }

        // M-08: Verify finite-size Wilson bounds strictly tighten Y_1^L below the raw point
        // estimate and stay clamped in [0.0, 1.0], while honest default & p2p_node configs succeed.
        let mut p2p_ch = Bb84Channel::new(
            Bb84Config {
                min_decoy_pulses: 2_000,
                min_vacuum_pulses: 500,
                ..Bb84Config::default()
            },
            OsEntropySource::new(),
        )
        .unwrap();
        let ex = p2p_ch.exchange_key(32).unwrap();
        assert_eq!(ex.alice_key, ex.bob_key);
        assert_eq!(ex.alice_key.len(), 32);
        assert!(
            (0.0..=1.0).contains(&ex.single_photon_yield_lower_bound),
            "M-08: Y_1^L must be clamped in [0, 1], got {}",
            ex.single_photon_yield_lower_bound
        );
        // Raw empirical estimate at (mu=0.6, nu=0.2, eta=0.85) is ~0.85; finite-size lower bound
        // at n_dec=2000, n_vac=500 must be strictly more conservative than naive empirical yield!
        assert!(
            ex.single_photon_yield_lower_bound < 0.70,
            "M-08: finite-size Y_1^L ({}) must include statistical confidence margin",
            ex.single_photon_yield_lower_bound
        );
    }

    #[test]
    fn test_r14_m27_qrng_continuous_rct_apt_large_buffer_and_symlink_rejection() {
        // M-27(a): Large buffer with localized APT bias (32 occurrences of 0x42 inside one 512 B
        // window of an 8 KiB random buffer) MUST fail check_entropy_health (previously bypassed
        // because freq_limit scaled to 25% = 2,048!).
        let mut biased = vec![0u8; 8_192];
        fill_os_random(&mut biased);
        for i in 0..32 {
            biased[512 + i * 10] = 0x42;
        }
        assert!(
            matches!(
                check_entropy_health(&biased, 6.0),
                Err(QkdError::EntropyHealthCheckFailed { .. })
            ),
            "M-27: localized 512-byte APT bias in 8 KiB buffer must be rejected"
        );

        // M-27(b): Cross-call stuck-byte run spanning consecutive 64-byte calls MUST be caught by
        // HardwareQrngAdapter's embedded ContinuousHealthMonitor!
        let cross_path = std::env::temp_dir().join(format!(
            "vernam_r14_m27_cross_call_{}.bin",
            std::process::id()
        ));
        let mut stream_data = vec![0u8; 128];
        fill_os_random(&mut stream_data);
        // End call 1 with 4 bytes of 0x77, start call 2 with 4 bytes of 0x77 (total 8 consecutive
        // identical bytes >= RCT cutoff 6, while each call individually has <= 4 consecutive!).
        for b in &mut stream_data[60..68] {
            *b = 0x77;
        }
        std::fs::write(&cross_path, &stream_data).unwrap();
        let mut adapter = HardwareQrngAdapter::with_regular_file_for_test(&cross_path);
        let mut c1 = [0u8; 64];
        let mut c2 = [0u8; 64];
        adapter.fill_random(&mut c1).expect("first 64 B chunk healthy");
        assert!(
            matches!(
                adapter.fill_random(&mut c2),
                Err(QkdError::EntropyHealthCheckFailed { .. })
            ),
            "M-27: cross-call stuck-byte run spanning call boundary must trip continuous RCT"
        );
        assert!(c2.iter().all(|&b| b == 0), "failed buffer must be zeroized");
        let _ = std::fs::remove_file(&cross_path);

        // M-27(c): Symlink to /dev/urandom MUST be rejected on Unix via O_NOFOLLOW!
        #[cfg(unix)]
        if Path::new("/dev/urandom").exists() {
            let sym = std::env::temp_dir().join(format!(
                "vernam_r14_m27_sym_{}",
                std::process::id()
            ));
            let _ = std::fs::remove_file(&sym);
            std::os::unix::fs::symlink("/dev/urandom", &sym).unwrap();
            let mut sym_adapter = HardwareQrngAdapter::with_path(&sym);
            let mut out = [0u8; 64];
            assert!(
                matches!(
                    sym_adapter.fill_random(&mut out),
                    Err(QkdError::EntropyFailure(_))
                ),
                "M-27: symlink QRNG path must be rejected via O_NOFOLLOW"
            );
            let _ = std::fs::remove_file(&sym);
        }

        // LOW-6: Direct /dev/urandom and /dev/random MUST be rejected as independent hardware QRNGs!
        #[cfg(unix)]
        for dev in ["/dev/urandom", "/dev/random"] {
            if Path::new(dev).exists() {
                let mut dev_adapter = HardwareQrngAdapter::with_path(dev);
                let mut out = [0u8; 64];
                let err = dev_adapter.fill_random(&mut out).unwrap_err();
                assert!(
                    matches!(err, QkdError::EntropyFailure(ref msg) if msg.contains("LOW-6")),
                    "LOW-6: {dev} must be rejected as hardware QRNG, got: {err:?}"
                );
            }
        }
    }
}
