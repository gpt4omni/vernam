//! Payment lanes: every node leads its own lane, and all nodes agree on every batch.
//!
//! Payments only conflict when they spend from the same account. So the nodes do not need one order
//! for everything. They need the same order for each account.
//!
//! - **Lanes.** There is one lane per node. An account belongs to the lane `account % nodes`, and
//!   everything it spends goes through that lane, in order. The lanes run side by side and wait for
//!   each other only when an account spends money that has just arrived from another lane.
//! - **Agreement.** The lane's node sends each batch to all others. They check every payment
//!   themselves, store the batch, and vote in two rounds ([`quorum`]). A batch counts once 3 of 4
//!   nodes are ready for it. Two conflicting batches can never both get there, so a sender cannot
//!   spend the same money twice, even with the help of one faulty node.
//! - **Runs.** A sender signs many payments at once ([`run`]) with one tag for each node. One BLAKE3
//!   pass over the bytes gives the digest that the sender signed, the nodes vote on, and the disk log
//!   is checked with.
//! - **Balances.** Each lane adds to its own column of credits ([`ledger`]), so lanes never lock each
//!   other out.
//!
//! # What is guaranteed with `n = 4` nodes and one faulty node
//! - Honest nodes never apply different batches at the same place in a lane.
//! - A run takes effect only if at least one honest node checked the sender's tag itself, and then it
//!   takes effect on every honest node.
//! - A node that stops holds up only the accounts of its own lane. The other lanes go on.
//!
//! # What is not
//! - The accounts of a stopped node's lane wait until it is back. Moving them to another node is not
//!   implemented.
//! - The node keys inside a session must reach each node privately. The client protocol does not
//!   encrypt them, so clients outside a private network need a tunnel.
//! - Logs grow until an operator archives them. There are no snapshots yet.
//!
//! No external crates. The only `unsafe` code is the `sendfile64` call in `log.rs`, which lets the
//! Linux kernel send a stored batch without copying it.

pub mod batch;
#[cfg(not(feature = "mainnet"))]
pub mod cli;
pub mod ledger;
pub mod log;
mod net;
mod node;
#[cfg(not(feature = "mainnet"))]
pub mod pay;
pub mod quorum;
pub mod run;
#[cfg(test)]
mod tests;

pub use net::Role;
pub use node::{LaneClient, LaneCounts, LaneNode, LaneStatus, Receipt, Reply, ReplyStatus};

use std::fmt;
use std::io;
use std::path::PathBuf;

use crate::address::VernamAddress;

/// Number of accounts. A recipient takes 2 bytes.
pub const ACCOUNTS: usize = 65_536;
/// Most nodes in a cluster.
pub const MAX_NODES: usize = 16;
/// Most bytes of openings and runs in one batch.
pub const MAX_BATCH_BYTES: usize = 1024 * 1024;

/// Why a lane node refused something or stopped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LaneError {
    /// Data that no honest sender or node produces.
    Invalid(&'static str),
    /// The sender does not have enough money yet.
    Funds,
    Io(String),
    Stopped,
}

impl fmt::Display for LaneError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid(why) => f.write_str(why),
            Self::Funds => f.write_str("not enough money in the account"),
            Self::Io(e) => f.write_str(e),
            Self::Stopped => f.write_str("the node is stopping"),
        }
    }
}

impl std::error::Error for LaneError {}

impl From<io::Error> for LaneError {
    fn from(e: io::Error) -> Self {
        Self::Io(e.to_string())
    }
}

/// An account that exists from the start, with the wallet that owns it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GenesisAccount {
    pub account: u16,
    pub owner: VernamAddress,
    pub amount: u64,
}

/// Settings of one node.
#[derive(Clone)]
pub struct LaneConfig {
    pub chain_id: u64,
    /// This node's index, which is also the lane it leads.
    pub node: usize,
    /// The secret shared with each node. The entry for this node itself is not used.
    pub link_secrets: Vec<[u8; 32]>,
    pub data_dir: PathBuf,
    /// The same list on every node.
    pub genesis: Vec<GenesisAccount>,
    pub epoch: u64,
}

/// Secrets for a new cluster. Row `i` is the `link_secrets` of node `i`.
pub fn new_link_secrets(nodes: usize) -> Vec<Vec<[u8; 32]>> {
    let mut all = vec![vec![[0u8; 32]; nodes]; nodes];
    for a in 0..nodes {
        for b in a + 1..nodes {
            let mut secret = [0u8; 32];
            crate::field::fill_os_random(&mut secret);
            all[a][b] = secret;
            all[b][a] = secret;
        }
    }
    all
}
