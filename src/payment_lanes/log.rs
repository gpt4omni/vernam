//! What a node keeps on disk for each lane.
//!
//! - `lane<N>.log` holds every batch the node checked, exactly as it came over the network, followed
//!   by its digest. A batch is written and synced before the node votes for it. That vote is the only
//!   promise a node makes, so nothing else has to be synced.
//! - `lane<N>.ordered` holds one small record for each batch once it is ordered. It is not synced. A
//!   record lost in a crash is learned again from the other nodes.

use std::fs::{File, OpenOptions};
use std::io::{self, IoSlice, Read, Write};
use std::net::TcpStream;
use std::os::unix::fs::{DirBuilderExt, FileExt, OpenOptionsExt};
use std::path::Path;
use std::sync::RwLock;

use super::batch::{BATCH_HEADER_LEN, BatchHeader};
use super::quorum::Digest;
use crate::blake3::Domain;

const RECORD_MAGIC: [u8; 4] = *b"VLB1";
const RECORD_PREFIX: usize = 8;
const ORDERED_CHECK: Domain = Domain::new("Vernam lane ordered record V1");

/// Where a batch lies in the log file.
#[derive(Debug, Clone, Copy)]
struct Place {
    at: u64,
    len: u32,
}

/// Append-only file of one lane. Any thread may read stored batches. Only the thread that holds the
/// lane's `Stage` writes.
pub struct BatchLog {
    file: File,
    places: RwLock<Vec<Place>>,
}

impl BatchLog {
    pub fn open(path: &Path) -> io::Result<Self> {
        Ok(Self {
            file: open_private(path)?,
            places: RwLock::new(Vec::new()),
        })
    }

    /// Number of stored batches, which is also the sequence number of the next one.
    pub fn next_seq(&self) -> u64 {
        self.places.read().unwrap_or_else(|e| e.into_inner()).len() as u64
    }

    fn end(&self) -> u64 {
        let places = self.places.read().unwrap_or_else(|e| e.into_inner());
        places
            .last()
            .map_or(0, |p| p.at + RECORD_PREFIX as u64 + u64::from(p.len) + 32)
    }

    /// Start writing the next batch. Nothing is stored until [`Append::commit`].
    pub fn append(
        &self,
        header: &[u8; BATCH_HEADER_LEN],
        payload_len: usize,
    ) -> io::Result<Append<'_>> {
        let start = self.end();
        let len = (BATCH_HEADER_LEN + payload_len) as u32;
        let mut prefix = [0u8; RECORD_PREFIX + BATCH_HEADER_LEN];
        prefix[..4].copy_from_slice(&RECORD_MAGIC);
        prefix[4..8].copy_from_slice(&len.to_le_bytes());
        prefix[8..].copy_from_slice(header);
        self.file.write_all_at(&prefix, start)?;
        Ok(Append {
            log: self,
            place: Place { at: start, len },
            written: start + prefix.len() as u64,
            committed: false,
        })
    }

    /// Drop every batch from `seq` on.
    pub fn truncate(&self, seq: u64) -> io::Result<()> {
        self.places
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .truncate(seq as usize);
        self.file.set_len(self.end())
    }

    /// Read one stored batch, as header and payload.
    pub fn read(&self, seq: u64) -> io::Result<Option<Vec<u8>>> {
        let place = self
            .places
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .get(seq as usize)
            .copied();
        let Some(place) = place else { return Ok(None) };
        let mut wire = vec![0u8; place.len as usize];
        self.file
            .read_exact_at(&mut wire, place.at + RECORD_PREFIX as u64)?;
        Ok(Some(wire))
    }

    /// Send one stored batch, as header and payload. Returns whether the batch is there.
    pub fn send(&self, seq: u64, stream: &mut TcpStream) -> io::Result<bool> {
        let place = self
            .places
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .get(seq as usize)
            .copied();
        let Some(place) = place else { return Ok(false) };
        send_file(
            &self.file,
            place.at + RECORD_PREFIX as u64,
            place.len as usize,
            stream,
        )?;
        Ok(true)
    }

    /// Walk the file after opening it. `accept` gets every complete record in order and returns
    /// whether its digest matches. The file is cut off at the first record that is torn or damaged.
    pub fn recover(&self, mut accept: impl FnMut(&[u8], &Digest) -> bool) -> io::Result<()> {
        let file_len = self.file.metadata()?.len();
        let mut at = 0u64;
        loop {
            let mut prefix = [0u8; RECORD_PREFIX + BATCH_HEADER_LEN];
            if at + prefix.len() as u64 > file_len {
                break;
            }
            self.file.read_exact_at(&mut prefix, at)?;
            let len = u32::from_le_bytes([prefix[4], prefix[5], prefix[6], prefix[7]]);
            let header: &[u8; BATCH_HEADER_LEN] = prefix[8..].try_into().expect("fixed length");
            let known = BatchHeader::parse(header)
                .is_ok_and(|h| BATCH_HEADER_LEN + h.payload_len() == len as usize);
            let end = at + RECORD_PREFIX as u64 + u64::from(len) + 32;
            if prefix[..4] != RECORD_MAGIC || !known || end > file_len {
                break;
            }
            let mut record = vec![0u8; len as usize + 32];
            self.file
                .read_exact_at(&mut record, at + RECORD_PREFIX as u64)?;
            let (wire, digest) = record
                .split_last_chunk::<32>()
                .expect("record holds a digest");
            if !accept(wire, digest) {
                break;
            }
            self.places
                .write()
                .unwrap_or_else(|e| e.into_inner())
                .push(Place { at, len });
            at = end;
        }
        if at < file_len {
            self.file.set_len(at)?;
        }
        Ok(())
    }
}

/// A batch being written. Dropping it without [`Self::commit`] leaves the log as it was.
pub struct Append<'a> {
    log: &'a BatchLog,
    place: Place,
    written: u64,
    committed: bool,
}

impl Append<'_> {
    pub fn write(&mut self, bytes: &[u8]) -> io::Result<()> {
        self.log.file.write_all_at(bytes, self.written)?;
        self.written += bytes.len() as u64;
        Ok(())
    }

    /// Store the digest and wait until all of the batch is on the disk.
    pub fn commit(mut self, digest: &Digest) -> io::Result<()> {
        debug_assert_eq!(
            self.written,
            self.place.at + RECORD_PREFIX as u64 + u64::from(self.place.len)
        );
        self.write(digest)?;
        self.log.file.sync_data()?;
        self.log
            .places
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .push(self.place);
        self.committed = true;
        Ok(())
    }
}

impl Drop for Append<'_> {
    fn drop(&mut self) {
        if !self.committed {
            // Bytes from another node must not stay behind the end of the log, where a later, shorter
            // batch could turn them into a record. If this fails, recovery still checks every record
            // before using it.
            let _ = self.log.file.set_len(self.place.at);
        }
    }
}

/// Send `len` bytes of `file` without copying them through this program, which on Linux takes a third
/// of the work out of sending a batch to three nodes.
#[cfg(target_os = "linux")]
fn send_file(file: &File, mut at: u64, mut len: usize, stream: &mut TcpStream) -> io::Result<()> {
    use std::ffi::c_int;
    use std::os::fd::AsRawFd;
    unsafe extern "C" {
        fn sendfile64(to: c_int, from: c_int, at: *mut i64, len: usize) -> isize;
    }
    while len > 0 {
        let mut offset = at as i64;
        // SAFETY: both descriptors stay open during the call, because `file` and `stream` are
        // borrowed, and `offset` is a valid pointer to an `off64_t` for its whole duration.
        let sent =
            unsafe { sendfile64(stream.as_raw_fd(), file.as_raw_fd(), &raw mut offset, len) };
        match usize::try_from(sent) {
            Ok(0) => return Err(io::ErrorKind::UnexpectedEof.into()),
            Ok(sent) => {
                at += sent as u64;
                len -= sent;
            }
            Err(_) => {
                let e = io::Error::last_os_error();
                if e.kind() != io::ErrorKind::Interrupted {
                    return Err(e);
                }
            }
        }
    }
    Ok(())
}

#[cfg(not(target_os = "linux"))]
fn send_file(file: &File, at: u64, len: usize, stream: &mut TcpStream) -> io::Result<()> {
    let mut bytes = vec![0u8; len];
    file.read_exact_at(&mut bytes, at)?;
    stream.write_all(&bytes)
}

/// One line of `lane<N>.ordered`: this batch was ordered, and these runs had not taken effect. When a
/// held run takes effect later, another line for the same batch follows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrderedRecord {
    pub seq: u64,
    pub digest: Digest,
    pub held: Vec<u32>,
}

/// Unsynced notes of what was ordered.
pub struct OrderedLog {
    file: File,
}

impl OrderedLog {
    /// Open the file and return the newest record of each batch, in order.
    pub fn open(path: &Path) -> io::Result<(Self, Vec<OrderedRecord>)> {
        let mut file = open_private(path)?;
        let mut raw = Vec::new();
        file.read_to_end(&mut raw)?;
        let (mut records, mut rest) = (Vec::<OrderedRecord>::new(), &raw[..]);
        while let Some((record, tail)) = Self::parse(rest) {
            let known = records.len() as u64;
            match records.get_mut(record.seq as usize) {
                Some(earlier) if earlier.digest == record.digest => *earlier = record,
                None if record.seq == known => records.push(record),
                _ => break,
            }
            rest = tail;
        }
        file.set_len((raw.len() - rest.len()) as u64)?;
        drop(file);
        let file = OpenOptions::new().append(true).open(path)?;
        Ok((Self { file }, records))
    }

    /// Replace all records.
    pub fn rewrite(&mut self, records: &[OrderedRecord]) -> io::Result<()> {
        self.file.set_len(0)?;
        records.iter().try_for_each(|record| self.push(record))
    }

    fn parse(bytes: &[u8]) -> Option<(OrderedRecord, &[u8])> {
        let (fixed, rest) = bytes.split_first_chunk::<44>()?;
        let count = u32::from_le_bytes(fixed[40..].try_into().ok()?) as usize;
        let (held, rest) = rest.split_at_checked(count.checked_mul(4)?)?;
        let (check, rest) = rest.split_first_chunk::<16>()?;
        let body = &bytes[..44 + held.len()];
        if ORDERED_CHECK.hash(body)[..16] != check[..] {
            return None;
        }
        let record = OrderedRecord {
            seq: u64::from_le_bytes(fixed[..8].try_into().ok()?),
            digest: fixed[8..40].try_into().ok()?,
            held: held
                .as_chunks()
                .0
                .iter()
                .map(|b| u32::from_le_bytes(*b))
                .collect(),
        };
        Some((record, rest))
    }

    pub fn push(&mut self, record: &OrderedRecord) -> io::Result<()> {
        let mut out = Vec::with_capacity(60 + record.held.len() * 4);
        out.extend_from_slice(&record.seq.to_le_bytes());
        out.extend_from_slice(&record.digest);
        out.extend_from_slice(&(record.held.len() as u32).to_le_bytes());
        out.extend(record.held.iter().flat_map(|run| run.to_le_bytes()));
        let check = ORDERED_CHECK.hash(&out);
        out.extend_from_slice(&check[..16]);
        self.file.write_all(&out)
    }
}

/// Create `dir` for this user only.
pub fn create_private_dir(dir: &Path) -> io::Result<()> {
    std::fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(dir)
}

/// Open or create a file that only this user can read, refusing to follow a symbolic link.
pub fn open_private(path: &Path) -> io::Result<File> {
    if std::fs::symlink_metadata(path).is_ok_and(|meta| !meta.is_file()) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "log path is not a regular file",
        ));
    }
    let mut options = OpenOptions::new();
    options
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .mode(0o600);
    options.open(path)
}

/// Write all of `parts` with as few system calls as possible.
pub fn write_all_parts(out: &mut impl Write, parts: &[&[u8]]) -> io::Result<()> {
    let mut slices: Vec<IoSlice<'_>> = parts.iter().map(|part| IoSlice::new(part)).collect();
    let mut left = &mut slices[..];
    IoSlice::advance_slices(&mut left, 0);
    while !left.is_empty() {
        match out.write_vectored(left) {
            Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
            Ok(n) => IoSlice::advance_slices(&mut left, n),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
}
