//! A running node: threads, storage, voting, and applying batches.
//!
//! Locks are always taken in the order `Lane::stage`, then `Lane::book`, then the small ones. A
//! lane's `stage` is what this node has checked. Its `book` is what the nodes have agreed on.

mod agreeing;
mod checking;
mod clients;
mod recovery;
mod threads;

pub use clients::LaneClient;

use checking::scan_runs;
use clients::KEY_REQUEST_LEN;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::hash::{BuildHasher, Hasher};
use std::io::{Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{Receiver, RecvTimeoutError, Sender, SyncSender, channel, sync_channel};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use super::batch::{
    BATCH_HEADER_LEN, Batch, BatchHasher, BatchHeader, Buffer, MAX_BATCH_RUNS, Part, Pool, RunMeta,
};
use super::ledger::Ledger;
use super::log::{
    Append, BatchLog, OrderedLog, OrderedRecord, create_private_dir, open_private, write_all_parts,
};
use super::net::{
    Hello, Link, MAX_OUTBOX, Peer, Role, VoteMsg, accept, dial, read_start, receive_votes,
    send_votes,
};
use super::quorum::{Digest, Quorum, Tally, Vote};
use super::run::{
    Payments, RunHeader, TAG_LEN, key_commitment, run_digests, run_tags, session_key_root,
    tag_message,
};
use super::{ACCOUNTS, GenesisAccount, LaneConfig, LaneError, MAX_BATCH_BYTES};
use crate::address::VernamAddress;
use crate::blake3::Domain;
use crate::field::{ct_eq_16, fill_os_random, zeroize_slice};
use crate::ots_session::{SessionDelegationCert, SessionLane};
use crate::ots_sig::SpentLeafRegistry;
use crate::tokenomics::{BPS_DENOMINATOR, DEFAULT_FEE_BURN_BPS, MAX_SUPPLY};

/// Batches a node may have proposed but not yet applied.
const WINDOW: u64 = 8;
/// How far ahead of the applied batches votes are kept. Votes further ahead are asked for later.
const VOTE_HORIZON: u64 = 4096;
/// Most positions answered for one `Ask`.
const ASK_LIMIT: u32 = 1024;
/// Bytes read, hashed, and stored at a time, so they stay in the processor's cache.
const PIECE: usize = 96 * 1024;
/// Most sessions in one lane.
const MAX_LANE_SESSIONS: usize = 16_384;
/// Largest session opening.
const MAX_OPENING_LEN: usize = 32 * 1024;
const TICK: Duration = Duration::from_millis(50);
/// Ticks a lane may stand still before this node drops its connection and fetches the batch from
/// another node.
const PATIENCE: u32 = 3;
/// Longest time to receive one batch once it has started, so that no node can keep a lane locked by
/// sending very slowly.
const BATCH_TIME: Duration = Duration::from_secs(10);
/// Ticks between questions about runs that are still held.
const HELD_TICKS: u32 = 40;
/// Held runs after which a session cannot send any more.
const MAX_HELD_RUNS: u32 = 16;

const GENESIS: Domain = Domain::new("Vernam lane genesis V1");
const STATE: Domain = Domain::new("Vernam lane state digest V1");
const KEY_RECORD: Domain = Domain::new("Vernam lane stored key V1");

/// How a request ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum ReplyStatus {
    /// Applied on this node after a strong quorum agreed.
    Applied = 0,
    Refused = 1,
    /// Ordered, but too few nodes could confirm the sender's tag. The money stays reserved.
    Held = 2,
}

/// Answer to one request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reply {
    pub id: u64,
    pub status: ReplyStatus,
    pub text: String,
}

/// Where to send the answer to a request.
#[derive(Clone)]
pub struct Receipt {
    id: u64,
    to: Sender<Reply>,
}

impl Receipt {
    fn send(&self, status: ReplyStatus, text: impl Into<String>) {
        let _ = self.to.send(Reply {
            id: self.id,
            status,
            text: text.into(),
        });
    }
}

/// Work for the proposer.
enum Job {
    Runs(Part),
    Open(Vec<u8>, Receipt),
}

struct Session {
    account: u16,
    max_seq: u64,
    spend_cap: u64,
    expiry_epoch: u64,
    next_nonce: u64,
    spent: u64,
}

/// Everything openings change, kept so that a batch can be taken back.
#[derive(Clone, Default)]
struct Ownership {
    owners: HashMap<u16, VernamAddress>,
    leaves: SpentLeafRegistry,
    certs: BTreeSet<[u8; 32]>,
}

/// What this node has checked and stored of a lane.
struct Stage {
    head: Digest,
    epoch: u64,
    sessions: Sessions<Session>,
    ownership: Ownership,
    /// State before each batch with openings that is not ordered yet, and the sessions it opened.
    undo_openings: BTreeMap<u64, (Ownership, Vec<u32>)>,
}

/// One change to a session, so that it can be taken back.
struct Undo {
    session: u32,
    nonce: u64,
    spent: u64,
    account: u16,
    debit: u64,
}

struct Slot {
    tally: Tally,
    batch: Option<Arc<Batch>>,
    /// When the batch was first seen to be ordered with runs that some node did not vouch for.
    ordered_at: Option<Instant>,
}

impl Slot {
    fn new(tally: Tally, batch: Option<Arc<Batch>>) -> Self {
        Self {
            tally,
            batch,
            ordered_at: None,
        }
    }
}

impl Slot {
    /// Runs of the ordered batch that too few nodes vouch for, or `None` if it is worth waiting a
    /// moment for more votes. Without the wait, a faulty node that vouches for nothing would make
    /// many good runs look bad.
    fn held_runs(&mut self) -> Option<BTreeSet<u32>> {
        let Some(batch) = self
            .batch
            .as_ref()
            .filter(|batch| self.tally.contested(&batch.digest))
        else {
            return Some(BTreeSet::new());
        };
        let runs = 0..batch.runs().count() as u32;
        let held: BTreeSet<u32> = runs
            .filter(|&run| !self.tally.takes_effect(&batch.digest, run))
            .collect();
        let undecided = held
            .iter()
            .any(|&run| self.tally.undecided(&batch.digest, run));
        let waited = self.ordered_at.get_or_insert_with(Instant::now).elapsed();
        (!undecided || waited >= TICK).then_some(held)
    }
}

/// What is kept of an applied batch while some of its runs are held.
struct Held {
    tally: Tally,
    digest: Digest,
    /// The held runs by index, with their bytes.
    runs: BTreeMap<u32, (RunMeta, Box<[u8]>)>,
    /// Requests that wait for some of the runs.
    receipts: Vec<(Receipt, Vec<u32>)>,
    /// Whether the other nodes were asked about the runs.
    asked: bool,
}

/// What the nodes have agreed on for a lane.
struct Book {
    /// Position of the next batch to apply.
    next: u64,
    head: Digest,
    epoch: u64,
    slots: BTreeMap<u64, Slot>,
    /// Runs of applied batches that have not taken effect.
    held: BTreeMap<u64, Held>,
    history: Vec<Digest>,
    /// Next nonce and total spent of every session, after the ordered batches.
    sessions: Sessions<(u64, u64)>,
    payments: u64,
    fees_burned: u64,
    fees_to_nodes: u64,
    notes: OrderedLog,
}

struct KeySlot {
    commitment: [u8; 32],
    key: Option<[u8; 32]>,
}

impl Drop for KeySlot {
    fn drop(&mut self) {
        if let Some(key) = &mut self.key {
            zeroize_slice(key);
        }
    }
}

/// A quick hash for session ids. It is seeded at random, because clients choose the ids.
#[derive(Clone, Copy)]
struct IdHash {
    seed: [u64; 2],
    state: u64,
}

impl IdHash {
    fn new() -> Self {
        let mut raw = [0u8; 16];
        fill_os_random(&mut raw);
        let raw = u128::from_le_bytes(raw);
        Self {
            seed: [raw as u64, (raw >> 64) as u64 | 1],
            state: 0,
        }
    }
}

impl BuildHasher for IdHash {
    type Hasher = Self;
    fn build_hasher(&self) -> Self {
        *self
    }
}

impl Hasher for IdHash {
    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.write_u32(u32::from(*byte));
        }
    }

    fn write_u32(&mut self, id: u32) {
        let mixed =
            u128::from(self.state ^ u64::from(id) ^ self.seed[0]) * u128::from(self.seed[1]);
        self.state = mixed as u64 ^ (mixed >> 64) as u64;
    }

    fn finish(&self) -> u64 {
        self.state
    }
}

type Sessions<T> = HashMap<u32, T, IdHash>;

struct Lane {
    id: usize,
    log: BatchLog,
    stage: Mutex<Stage>,
    book: Mutex<Book>,
    /// Signalled when a batch is stored or applied.
    moved: Condvar,
    keys: Mutex<Sessions<KeySlot>>,
    /// Number of held runs of each session.
    held_runs: Mutex<HashMap<u32, u32>>,
    /// Current connection that brings this lane's batches.
    incoming: Mutex<Option<TcpStream>>,
    /// Set while this node wants to fetch batches of this lane from any node that has them.
    repairing: AtomicBool,
}

struct Outbox {
    waiting: Mutex<Vec<u8>>,
    ready: Condvar,
}

struct Shared {
    chain_id: u64,
    me: usize,
    quorum: Quorum,
    secrets: Vec<[u8; 32]>,
    peers: Vec<SocketAddr>,
    genesis_digest: Digest,
    ledger: Ledger,
    lanes: Vec<Lane>,
    outboxes: Vec<Outbox>,
    pool: Arc<Pool>,
    epoch: AtomicU64,
    stop: AtomicBool,
    failure: Mutex<Option<String>>,
    streams: Mutex<HashMap<u64, TcpStream>>,
    next_stream: AtomicU64,
    /// How far each other node has applied each lane.
    progress: Mutex<Vec<Vec<u64>>>,
    started: Instant,
    /// When each other node last reported its progress, in milliseconds after `started`.
    heard: Vec<AtomicU64>,
    credited: (Mutex<()>, Condvar),
    key_log: Mutex<std::fs::File>,
}

/// How long after its last message a node counts as online. Nodes send one every [`TICK`].
const ONLINE: Duration = Duration::from_secs(2);

/// Numbers of one lane, for people and monitoring.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LaneCounts {
    pub batches: u64,
    pub payments: u64,
    /// Runs whose money is reserved because too few nodes could confirm them.
    pub held_runs: u64,
    pub sessions: u64,
    pub fees_burned: u64,
    pub fees_to_nodes: u64,
}

/// Numbers of a node, for people and monitoring.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LaneStatus {
    /// Whether this node hears from each node. Always true for itself.
    pub online: Vec<bool>,
    pub lanes: Vec<LaneCounts>,
    pub supply: u64,
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(|e| e.into_inner())
}

/// A node of a cluster. Dropping it stops all of its threads.
pub struct LaneNode {
    shared: Arc<Shared>,
    address: SocketAddr,
    threads: Vec<JoinHandle<()>>,
}

impl LaneNode {
    /// Recover the state in `config.data_dir`, then start talking to the other nodes. `peers` holds
    /// the address of every node by index, including this one.
    pub fn start(
        config: LaneConfig,
        listener: TcpListener,
        peers: Vec<SocketAddr>,
    ) -> Result<Self, LaneError> {
        let nodes = config.link_secrets.len();
        let quorum = Quorum::new(nodes).ok_or(LaneError::Invalid("a cluster has 4 to 16 nodes"))?;
        if config.node >= nodes || peers.len() != nodes {
            return Err(LaneError::Invalid(
                "node index and peer list must match the link secrets",
            ));
        }
        let mut distinct = config.link_secrets.clone();
        distinct.swap_remove(config.node);
        distinct.sort_unstable();
        if distinct.windows(2).any(|w| w[0] == w[1]) || distinct.contains(&[0; 32]) {
            return Err(LaneError::Invalid(
                "every pair of nodes needs its own link secret",
            ));
        }
        let me = config.node;
        let (shared, jobs, inbox) = Shared::recover(config, quorum, peers)?;
        let shared = Arc::new(shared);
        let address = listener.local_addr()?;
        let mut node = Self {
            shared,
            address,
            threads: Vec::new(),
        };
        node.spawn("accept", move |s| s.accept_loop(&listener, &jobs));
        node.spawn("propose", move |s| s.propose_loop(&inbox));
        node.spawn("repair", |s| s.repair_loop());
        for peer in (0..nodes).filter(|&peer| peer != me) {
            node.spawn("batches", move |s| s.send_batches_loop(peer));
            node.spawn("votes", move |s| s.send_votes_loop(peer));
        }
        Ok(node)
    }

    fn spawn(&mut self, name: &str, run: impl FnOnce(&Arc<Shared>) + Send + 'static) {
        let shared = Arc::clone(&self.shared);
        let name = format!("lane{}-{name}", shared.me);
        let thread = thread::Builder::new()
            .name(name)
            .spawn(move || run(&shared));
        match thread {
            Ok(handle) => self.threads.push(handle),
            Err(e) => self.shared.fail(&format!("cannot start a thread: {e}")),
        }
    }

    pub fn address(&self) -> SocketAddr {
        self.address
    }

    /// Set the current epoch, which decides when sessions expire.
    pub fn set_epoch(&self, epoch: u64) {
        self.shared.epoch.fetch_max(epoch, Ordering::Relaxed);
    }

    /// Payments applied so far.
    pub fn payments(&self) -> u64 {
        self.shared.payments()
    }

    /// Balance of `account` after everything applied so far.
    pub fn balance(&self, account: u16) -> i64 {
        let _books = self.shared.books();
        self.shared.ledger.balance(account)
    }

    /// Which nodes are online, and what each lane has done.
    pub fn status(&self) -> LaneStatus {
        self.shared.status()
    }

    /// Stop taking part without waiting for the threads to end. Dropping the node waits for them.
    pub fn stop(&self) {
        self.shared.halt();
    }

    /// Digest of all balances, sessions, and lane histories.
    pub fn state_digest(&self) -> Digest {
        self.shared.state_digest()
    }

    /// Whether balances, reserved money, and fees add up to the genesis supply.
    pub fn supply_is_conserved(&self) -> bool {
        self.shared.supply_is_conserved()
    }

    /// Number of applied batches in a lane.
    #[cfg(test)]
    pub(super) fn applied(&self, lane: usize) -> u64 {
        lock(&self.shared.lanes[lane].book).next
    }

    /// Position and head of a lane, after the batches this node has stored.
    #[cfg(test)]
    pub(super) fn stored(&self, lane: usize) -> (u64, Digest) {
        let stage = lock(&self.shared.lanes[lane].stage);
        (self.shared.lanes[lane].log.next_seq(), stage.head)
    }

    /// Why the node stopped by itself, if it did.
    pub fn failure(&self) -> Option<String> {
        lock(&self.shared.failure).clone()
    }
}

impl Drop for LaneNode {
    fn drop(&mut self) {
        self.shared.halt();
        let _ = TcpStream::connect_timeout(&self.address, Duration::from_millis(200));
        for thread in self.threads.drain(..) {
            let _ = thread.join();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A faulty node that vouches for nothing is among the first three to vote. The other nodes have
    /// to wait for the last vote instead of calling a good run bad.
    #[test]
    fn a_vote_against_a_good_run_is_waited_out_but_not_forever() {
        let mut raw = [0u8; 32];
        (raw[12], raw[28]) = (1, 1);
        let run = RunMeta::new(0, RunHeader::parse(&raw).unwrap().unwrap());
        let mut header = [0u8; BATCH_HEADER_LEN];
        header[12..16].copy_from_slice(&1u32.to_le_bytes());
        header[36..40].copy_from_slice(&1u32.to_le_bytes());
        let bytes = Arc::new(Pool::default()).take();
        let batch = Batch {
            header: BatchHeader::parse(&header).unwrap(),
            digest: [7; 32],
            openings: Vec::new(),
            parts: vec![Part {
                bytes,
                runs: vec![run],
                receipt: None,
            }],
            receipts: Vec::new(),
        };
        let vote = |except: &[u32]| Vote {
            digest: [7; 32],
            except: except.to_vec(),
        };
        let quorum = Quorum::new(4).unwrap();
        let mut slot = Slot::new(Tally::new(quorum, 0), Some(Arc::new(batch)));
        slot.tally.echo(0, vote(&[]));
        slot.tally.echo(1, vote(&[]));
        slot.tally.echo(3, vote(&[0]));
        assert_eq!(slot.tally.next_ready(), Some(vote(&[0])));
        slot.tally.ready(1, vote(&[0]));
        slot.tally.ready(3, vote(&[0]));
        assert_eq!(slot.tally.ordered(), Some([7; 32]));
        assert_eq!(slot.held_runs(), None, "node 2 has not voted yet");

        // Node 2 never votes: the lane goes on, and only this run is held.
        let mut silent = Slot::new(slot.tally.clone(), slot.batch.clone());
        assert_eq!(silent.held_runs(), None);
        thread::sleep(TICK);
        assert_eq!(silent.held_runs(), Some(BTreeSet::from([0])));

        // Node 2 does not vouch either: nothing can change any more, so there is no wait.
        let mut hopeless = Slot::new(slot.tally.clone(), slot.batch.clone());
        hopeless.tally.echo(2, vote(&[0]));
        assert_eq!(hopeless.held_runs(), Some(BTreeSet::from([0])));

        // Node 2 vouches for it: everyone comes around.
        slot.ordered_at = None;
        slot.tally.echo(2, vote(&[]));
        assert_eq!(slot.tally.next_ready(), Some(vote(&[])));
        assert_eq!(slot.held_runs(), None);
        slot.tally.ready(1, vote(&[]));
        slot.tally.ready(2, vote(&[]));
        assert_eq!(slot.held_runs(), Some(BTreeSet::new()));
    }
}
