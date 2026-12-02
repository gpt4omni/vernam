//! Zero-dependency, `#![forbid(unsafe_code)]` exclusive directory lockfile guard and
//! `0o600` sensitive file creation helpers (`HIGH-01`).

use std::fs::{self, File, OpenOptions};
use std::io::{self, ErrorKind, Write};
use std::path::{Path, PathBuf};

use crate::durable_kernel::PersistError;

#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;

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
/// permissions on Unix platforms.
pub(crate) fn open_0600_create_new(path: &Path) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        opts.mode(0o600);
    }
    opts.open(path)
}

/// Exclusive per-directory advisory lockfile guard using atomic `O_CREAT | O_EXCL`
/// (`OpenOptions::create_new(true)`) with automatic `Drop` cleanup (`HIGH-01`).
///
/// Prevents two processes OR two in-process handles from concurrently opening the same
/// `OtsWalStore` or `DurableKernel` directory and causing WOTS+ leaf reuse or manifest races.
pub(crate) struct DirLockGuard {
    lock_path: PathBuf,
}

impl DirLockGuard {
    pub(crate) fn acquire(dir: &Path, lock_file_name: &str) -> Result<Self, PersistError> {
        let lock_path = dir.join(lock_file_name);
        match open_0600_create_new(&lock_path) {
            Ok(mut f) => {
                let payload = format!("pid={}\n", std::process::id());
                if let Err(e) = f.write_all(payload.as_bytes()).and_then(|_| f.sync_all()) {
                    let _ = fs::remove_file(&lock_path);
                    return Err(PersistError::Io(e));
                }
                Ok(Self { lock_path })
            }
            Err(e) if e.kind() == ErrorKind::AlreadyExists => Err(PersistError::LockContention),
            Err(e) => Err(PersistError::Io(e)),
        }
    }
}

impl Drop for DirLockGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.lock_path);
    }
}
