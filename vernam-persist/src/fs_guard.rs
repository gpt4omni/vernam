//! Zero-dependency, `#![forbid(unsafe_code)]` crash-safe OS advisory directory lock guard
//! (`std::fs::File::try_lock()` + in-process path registry) and `0o600` sensitive file creation
//! helpers (`HIGH-02`, `HIGH-03`).

use std::collections::BTreeSet;
use std::collections::hash_map::RandomState;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::hash::BuildHasher;
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

use vernam_primitives::keccak256::Sha3_256;

use crate::durable_kernel::PersistError;

#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;

static HELD_LOCKS: OnceLock<Mutex<BTreeSet<PathBuf>>> = OnceLock::new();

fn held_locks() -> &'static Mutex<BTreeSet<PathBuf>> {
    HELD_LOCKS.get_or_init(|| Mutex::new(BTreeSet::new()))
}

fn canonical_lock_key(dir: &Path, lock_file_name: &str) -> PathBuf {
    let base = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    base.join(lock_file_name)
}

/// Generate a fresh, unpredictable, strictly non-zero 128-bit per-attempt salt for one-time
/// Carter-Wegman MAC key derivation (`PRS-01`), guaranteeing that even after a pre-rename I/O
/// failure + reboot at the same `seq` / `next_leaf`, a completely fresh independent `(r, s)` key
/// is derived. Zero external crates, `#![forbid(unsafe_code)]`.
pub(crate) fn generate_fresh_mac_salt() -> Result<[u8; 16], PersistError> {
    static ATTEMPT_CTR: AtomicU64 = AtomicU64::new(1);

    let mut os_rand = [0u8; 32];
    #[cfg(unix)]
    {
        let mut f = File::open("/dev/urandom")?;
        f.read_exact(&mut os_rand)?;
    }
    #[cfg(not(unix))]
    {
        // F-10: Use Rust std's OS CSPRNG-backed RandomState (BCryptGenRandom on Windows,
        // platform CSPRNG elsewhere) rather than relying solely on SystemTime + PID,
        // then fold in high-resolution monotonic/wall timestamps and process ID.
        for chunk in 0..4usize {
            let rs = RandomState::new();
            let word = rs.hash_one((chunk as u64, std::process::id()));
            os_rand[chunk * 8..(chunk + 1) * 8].copy_from_slice(&word.to_le_bytes());
        }
    }

    let ctr = ATTEMPT_CTR.fetch_add(1, Ordering::Relaxed);
    let now_nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let rs_extra = RandomState::new().hash_one((ctr, now_nanos, std::process::id()));
    let mut h = Sha3_256::new();
    h.update(b"VRNM-CW-MAC-SALT-V1");
    h.update(&os_rand);
    h.update(&ctr.to_le_bytes());
    h.update(&now_nanos.to_le_bytes());
    h.update(&rs_extra.to_le_bytes());
    h.update(&(std::process::id() as u64).to_le_bytes());
    let digest = h.finalize();
    let mut salt = [0u8; 16];
    salt.copy_from_slice(&digest[..16]);
    if salt == [0u8; 16] {
        salt[0] = 1;
    }
    Ok(salt)
}

/// Open a sensitive state file for writing (`create + truncate`) with strict `0o600`
/// permissions on Unix platforms. Never modifies permissions of parent directories.
pub(crate) fn open_0600_write_truncate(path: &Path) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.write(true).create(true).truncate(true);
    #[cfg(unix)]
    {
        opts.mode(0o600);
    }
    opts.open(path)
}

/// Atomically create a brand-new sensitive file (`O_CREAT | O_EXCL`) with strict `0o600`
/// permissions on Unix platforms (`HIGH-03`: prevents clobbering committed payload files).
pub(crate) fn open_0600_create_new(path: &Path) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        opts.mode(0o600);
    }
    opts.open(path)
}

fn open_0600_lock_file(path: &Path) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.read(true).write(true).create(true);
    #[cfg(unix)]
    {
        opts.mode(0o600);
    }
    opts.open(path)
}

/// Crash-safe exclusive per-directory lock guard using OS kernel-managed
/// `std::fs::File::try_lock()` paired with an in-process registry (`HIGH-02`).
///
/// Security & crash-recovery properties:
/// - On `SIGKILL`, OOM-kill, or power loss, the OS kernel automatically releases the lock even
///   though the lockfile inode remains on disk, so restarts recover cleanly with zero manual
///   cleanup.
/// - Never unlinks the lockfile in `Drop`, eliminating the POSIX lock-inode race condition.
/// - Rejects duplicate handles both across processes (OS `try_lock`) and within the same
///   process (in-process `Mutex<BTreeSet<PathBuf>>`).
pub(crate) struct DirLockGuard {
    lock_key: PathBuf,
    file: File,
}

impl DirLockGuard {
    pub(crate) fn acquire(dir: &Path, lock_file_name: &str) -> Result<Self, PersistError> {
        let lock_key = canonical_lock_key(dir, lock_file_name);
        {
            let mut reg = held_locks()
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            if !reg.insert(lock_key.clone()) {
                return Err(PersistError::LockContention);
            }
        }

        let lock_path = dir.join(lock_file_name);
        let mut file = match open_0600_lock_file(&lock_path) {
            Ok(f) => f,
            Err(e) => {
                Self::release_registry_key(&lock_key);
                return Err(PersistError::Io(e));
            }
        };

        if let Err(err) = file.try_lock() {
            Self::release_registry_key(&lock_key);
            return match err {
                TryLockError::WouldBlock => Err(PersistError::LockContention),
                TryLockError::Error(e) => Err(PersistError::Io(e)),
            };
        }

        // Write diagnostic PID metadata after holding the exclusive OS lock.
        let payload = format!("pid={}\n", std::process::id());
        if let Err(e) = file
            .set_len(0)
            .and_then(|_| file.seek(SeekFrom::Start(0)))
            .and_then(|_| file.write_all(payload.as_bytes()))
            .and_then(|_| file.sync_all())
        {
            let _ = file.unlock();
            Self::release_registry_key(&lock_key);
            return Err(PersistError::Io(e));
        }

        Ok(Self { lock_key, file })
    }

    fn release_registry_key(lock_key: &PathBuf) {
        let mut reg = held_locks()
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        reg.remove(lock_key);
    }
}

impl Drop for DirLockGuard {
    fn drop(&mut self) {
        let _ = self.file.unlock();
        Self::release_registry_key(&self.lock_key);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_lock_dir(tag: &str) -> PathBuf {
        let p = std::env::temp_dir().join(format!(
            "vernam_fs_guard_test_{}_{}",
            std::process::id(),
            tag
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).unwrap();
        p
    }

    #[test]
    fn test_high02_crash_safe_try_lock_and_stale_lockfile_recovery() {
        let dir = temp_lock_dir("try_lock");
        let lock_name = ".nest_test.lock";

        // 1. Simulate a real SIGKILL/power-loss stale lockfile left on disk by a dead process:
        //    the file exists with an old PID, but no live process holds the OS flock.
        let lock_path = dir.join(lock_name);
        fs::write(&lock_path, b"pid=999999\n").unwrap();
        assert!(lock_path.exists());

        // DirLockGuard MUST recover cleanly instead of permanently bricking with LockContention!
        let g1 = DirLockGuard::acquire(&dir, lock_name).unwrap();

        // 2. Second concurrent open in-process MUST fail with LockContention!
        assert!(matches!(
            DirLockGuard::acquire(&dir, lock_name),
            Err(PersistError::LockContention)
        ));

        // 3. Dropping g1 releases the OS lock while leaving the stable inode on disk;
        //    reopening immediately succeeds!
        drop(g1);
        assert!(lock_path.exists());
        let g2 = DirLockGuard::acquire(&dir, lock_name).unwrap();
        drop(g2);

        // 4. External OS lock held directly via File::try_lock() MUST block DirLockGuard!
        let ext = open_0600_lock_file(&lock_path).unwrap();
        ext.try_lock().unwrap();
        assert!(matches!(
            DirLockGuard::acquire(&dir, lock_name),
            Err(PersistError::LockContention)
        ));
        // Closing/dropping the external handle simulates OS lock release on process exit.
        drop(ext);
        let g3 = DirLockGuard::acquire(&dir, lock_name).unwrap();
        drop(g3);

        let _ = fs::remove_dir_all(&dir);
    }
}
