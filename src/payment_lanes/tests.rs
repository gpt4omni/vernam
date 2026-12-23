//! Whole clusters of real nodes over local TCP.

use std::io::Write;
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use super::batch::{BatchHasher, BatchHeader};
use super::net::{Hello, Peer, VoteMsg, accept, dial, send_votes};
use super::quorum::{Digest, Vote};
use super::run::{SenderKeys, TAG_LEN, run_digest, session_key_root};
use super::*;
use crate::address::Network;
use crate::field::fill_os_random;
use crate::ots_session::{
    SESSION_DELEGATION_VERSION, SessionDelegationCert, SessionDelegationHeader, SessionLane,
};
use crate::ots_wal::OtsKeystoreWal;

const CHAIN: u64 = Network::Testnet.chain_id();
const NODES: usize = 4;

pub struct Dir(pub PathBuf);
impl Dir {
    pub fn new(name: &str) -> Self {
        let mut salt = [0u8; 8];
        fill_os_random(&mut salt);
        let path = std::env::temp_dir().join(format!(
            "vernam_lanes_{name}_{:016x}",
            u64::from_le_bytes(salt)
        ));
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }
}
impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

pub struct Wallet {
    pub account: u16,
    pub session: u32,
    pub keys: SenderKeys,
    pub cert: SessionDelegationCert,
    pub nonce: u64,
}

impl Wallet {
    fn keystore(dir: &Path, account: u16) -> OtsKeystoreWal {
        let mut seed = [0u8; 32];
        seed[..2].copy_from_slice(&account.to_le_bytes());
        seed[2] = 0xA1;
        OtsKeystoreWal::from_master_seed_offline(
            dir.join(format!("wallet{account}")),
            &seed,
            Network::Testnet,
            4,
            None,
        )
        .unwrap()
    }

    pub fn new(dir: &Path, account: u16, spend_cap: u64) -> Self {
        Self::with_wallet(
            &mut Self::keystore(dir, account),
            account,
            1000 + u32::from(account),
            spend_cap,
            10,
        )
    }

    pub fn with_wallet(
        wallet: &mut OtsKeystoreWal,
        account: u16,
        session: u32,
        spend_cap: u64,
        epoch_end: u64,
    ) -> Self {
        let mut seed = [0u8; 32];
        fill_os_random(&mut seed);
        let keys = SenderKeys::derive(&seed, CHAIN, session, NODES);
        let header = SessionDelegationHeader {
            version: SESSION_DELEGATION_VERSION,
            chain_id: CHAIN,
            shard_id: 0,
            epoch_start: 0,
            epoch_end,
            max_spend_cap: spend_cap,
            max_seq: 1 << 40,
            allowed_lane: SessionLane::Express,
            owner_address: wallet.address(),
            session_key_root: session_key_root(session, &keys.commitments()),
            owner_account_idx: Some(u32::from(account)),
        };
        let cert = SessionDelegationCert::sign_offline(wallet, header, None).unwrap();
        Self {
            account,
            session,
            keys,
            cert,
            nonce: 0,
        }
    }

    pub fn genesis(&self, amount: u64) -> GenesisAccount {
        GenesisAccount {
            account: self.account,
            owner: self.cert.header.owner_address,
            amount,
        }
    }

    pub fn home(&self) -> usize {
        usize::from(self.account) % NODES
    }

    pub fn pay(&mut self, payments: &[(u16, u64)], fee: u32) -> Vec<u8> {
        let mut run = Vec::new();
        self.keys
            .sign_run(self.nonce, fee, payments, &mut run)
            .unwrap();
        self.nonce += payments.len() as u64;
        run
    }
}

pub struct Cluster {
    pub dir: Dir,
    pub nodes: Vec<Option<LaneNode>>,
    pub addresses: Vec<SocketAddr>,
    configs: Vec<LaneConfig>,
}

impl Cluster {
    pub fn new(name: &str, genesis: Vec<GenesisAccount>) -> Self {
        Self::without(name, genesis, &[])
    }

    /// A cluster in which the nodes in `absent` do not run.
    pub fn without(name: &str, genesis: Vec<GenesisAccount>, absent: &[usize]) -> Self {
        let dir = Dir::new(name);
        let listeners: Vec<TcpListener> = (0..NODES)
            .map(|_| TcpListener::bind("127.0.0.1:0").unwrap())
            .collect();
        let addresses: Vec<SocketAddr> =
            listeners.iter().map(|l| l.local_addr().unwrap()).collect();
        let secrets = new_link_secrets(NODES);
        let configs: Vec<LaneConfig> = secrets
            .into_iter()
            .enumerate()
            .map(|(node, link_secrets)| LaneConfig {
                chain_id: CHAIN,
                node,
                link_secrets,
                data_dir: dir.0.join(format!("node{node}")),
                genesis: genesis.clone(),
                epoch: 1,
            })
            .collect();
        let nodes = configs.iter().zip(listeners).map(|(config, listener)| {
            let start = || LaneNode::start(config.clone(), listener, addresses.clone()).unwrap();
            (!absent.contains(&config.node)).then(start)
        });
        Self {
            nodes: nodes.collect(),
            dir,
            addresses,
            configs,
        }
    }

    pub fn stop(&mut self, node: usize) {
        self.nodes[node] = None;
    }

    pub fn start(&mut self, node: usize) {
        let listener = TcpListener::bind(self.addresses[node]).unwrap();
        self.nodes[node] = Some(
            LaneNode::start(self.configs[node].clone(), listener, self.addresses.clone()).unwrap(),
        );
    }

    pub fn client(&self, node: usize) -> LaneClient {
        LaneClient::connect(self.addresses[node]).unwrap()
    }

    /// Open the wallet's session, and give every running node its key.
    pub fn open(&self, wallet: &Wallet) -> Reply {
        let mut client = self.client(wallet.home());
        client
            .open(1, wallet.session, &wallet.keys.commitments(), &wallet.cert)
            .unwrap();
        let reply = client.receive().unwrap();
        if reply.status == ReplyStatus::Applied {
            for node in (0..NODES).filter(|&n| self.nodes[n].is_some()) {
                self.give_key(wallet, node, wallet.keys.node_key(node));
            }
        }
        reply
    }

    pub fn give_key(&self, wallet: &Wallet, node: usize, key: &[u8; 32]) {
        let mut client = self.client(node);
        wait("key", || {
            client
                .give_key(2, wallet.home(), wallet.session, key)
                .unwrap();
            client.receive().unwrap().status == ReplyStatus::Applied
        });
    }

    pub fn submit(&self, node: usize, runs: &[u8]) -> Reply {
        let mut client = self.client(node);
        client.submit(3, runs).unwrap();
        client.receive().unwrap()
    }

    pub fn running(&self) -> impl Iterator<Item = &LaneNode> {
        self.nodes.iter().flatten()
    }

    /// Wait until every running node has applied `payments`, then check that they all agree.
    pub fn settle(&self, payments: u64) {
        wait("all nodes to apply every payment", || {
            self.running().all(|n| n.payments() == payments)
        });
        self.agree();
    }

    pub fn agree(&self) {
        wait("equal states", || {
            let digests: Vec<_> = self.running().map(LaneNode::state_digest).collect();
            digests.windows(2).all(|w| w[0] == w[1])
        });
        assert!(self.running().all(LaneNode::supply_is_conserved));
        assert!(self.running().all(|n| n.failure().is_none()));
    }
}

pub fn wait(what: &str, mut done: impl FnMut() -> bool) {
    let start = Instant::now();
    while !done() {
        assert!(
            start.elapsed() < Duration::from_secs(20),
            "timed out waiting for {what}"
        );
        std::thread::sleep(Duration::from_millis(2));
    }
}

fn wallets(dir: &Path, count: u16) -> Vec<Wallet> {
    (0..count)
        .map(|account| Wallet::new(dir, account, 1 << 40))
        .collect()
}

/// Wallets in accounts `0..count` with the same amount of money, and a cluster that knows them.
fn cluster(name: &str, count: u16, money: u64, absent: &[usize]) -> (Cluster, Vec<Wallet>) {
    let dir = Dir::new("wallets");
    let people = wallets(&dir.0, count);
    let genesis = people.iter().map(|w| w.genesis(money)).collect();
    let cluster = Cluster::without(name, genesis, absent);
    for person in people.iter().filter(|w| !absent.contains(&w.home())) {
        assert_eq!(cluster.open(person).status, ReplyStatus::Applied);
    }
    (cluster, people)
}

/// A node that breaks the rules. It has the keys of a real node, but none of its code.
struct Traitor {
    me: usize,
    secrets: Vec<[u8; 32]>,
    addresses: Vec<SocketAddr>,
}

/// A batch as it goes over the network.
struct Forged {
    wire: Vec<u8>,
    digest: Digest,
}

impl Traitor {
    fn new(cluster: &Cluster, me: usize) -> Self {
        let secrets = cluster.configs[me].link_secrets.clone();
        Self {
            me,
            secrets,
            addresses: cluster.addresses.clone(),
        }
    }

    fn dial(&self, to: usize, role: Role) -> Peer {
        dial(
            self.addresses[to],
            role,
            (self.me, to),
            &self.secrets[to],
            CHAIN,
        )
        .unwrap()
        .0
    }

    fn batch(
        &self,
        seq: u64,
        epoch: u64,
        previous: Digest,
        openings: &[u8],
        runs: &[&[u8]],
    ) -> Forged {
        let header = BatchHeader {
            chain_id: CHAIN,
            lane: self.me as u32,
            runs: runs.len() as u32,
            seq,
            epoch,
            openings_len: openings.len() as u32,
            runs_len: runs.iter().map(|run| run.len() as u32).sum(),
            previous,
        };
        let mut hasher = BatchHasher::new(&header, openings, NODES);
        let mut wire = header.to_bytes().to_vec();
        wire.extend_from_slice(openings);
        for run in runs {
            let (body, tags) = run.split_at(run.len() - NODES * TAG_LEN);
            hasher.run(&run_digest(body), tags);
            wire.extend_from_slice(run);
        }
        Forged {
            wire,
            digest: hasher.finish(),
        }
    }

    /// Send a batch. The connection has to stay open until the other side has read it.
    fn send(&self, to: &mut Peer, batch: &Forged) {
        let tag = to.send.tag(&batch.digest);
        to.stream.write_all(&batch.wire).unwrap();
        to.stream.write_all(&tag).unwrap();
    }

    fn vote(&self, to: &mut Peer, messages: &[VoteMsg]) {
        let mut body = Vec::new();
        messages.iter().for_each(|msg| msg.write(&mut body));
        send_votes(&mut to.stream, &mut to.send, &body).unwrap();
    }

    fn echo_and_ready(&self, seq: u64, digest: Digest) -> [VoteMsg; 2] {
        let vote = Vote {
            digest,
            except: vec![],
        };
        [
            VoteMsg::Echo {
                lane: self.me,
                seq,
                vote: vote.clone(),
            },
            VoteMsg::Ready {
                lane: self.me,
                seq,
                vote,
            },
        ]
    }

    /// Openings of `wallets` as they stand in a batch.
    fn openings(wallets: &[&Wallet]) -> Vec<u8> {
        let mut out = Vec::new();
        for wallet in wallets {
            let mut one = wallet.session.to_le_bytes().to_vec();
            one.extend_from_slice(wallet.keys.commitments().as_flattened());
            one.extend_from_slice(&wallet.cert.to_bytes());
            out.extend_from_slice(&(one.len() as u32).to_le_bytes());
            out.extend_from_slice(&one);
        }
        out
    }
}

/// Give the running nodes the session keys without opening the session first.
fn give_keys(cluster: &Cluster, wallet: &Wallet) {
    for node in (0..NODES).filter(|&n| cluster.nodes[n].is_some()) {
        cluster.give_key(wallet, node, wallet.keys.node_key(node));
    }
}

fn balances(cluster: &Cluster, account: u16) -> Vec<i64> {
    cluster
        .running()
        .map(|node| node.balance(account))
        .collect()
}

#[test]
fn payments_in_all_lanes_reach_all_nodes_with_the_same_result() {
    let (cluster, mut people) = cluster("basic", 8, 1_000_000, &[]);
    let mut expected = [1_000_000i64; 9];
    expected[8] = 0;
    let mut total = 0;
    for round in 0..5u64 {
        for (from, person) in people.iter_mut().enumerate() {
            let payments: Vec<(u16, u64)> = (0..500)
                .map(|i| (((i + round) % 9) as u16, 1 + i % 5))
                .collect();
            total += payments.len() as u64;
            for &(to, amount) in &payments {
                expected[from] -= amount as i64 + 1;
                expected[usize::from(to)] += amount as i64;
            }
            let run = person.pay(&payments, 1);
            assert_eq!(
                cluster.submit(person.home(), &run).status,
                ReplyStatus::Applied
            );
        }
    }
    cluster.settle(total);
    for (account, expected) in expected.into_iter().enumerate() {
        assert_eq!(balances(&cluster, account as u16), vec![expected; NODES]);
    }
}

#[test]
fn the_same_money_cannot_be_spent_twice_through_any_nodes() {
    let (cluster, mut people) = cluster("double", 4, 1000, &[]);
    // Two different runs with the same nonce, each for all the money of account 1.
    let person = &mut people[1];
    let first = person.pay(&[(2, 1000)], 0);
    person.nonce = 0;
    let second = person.pay(&[(3, 1000)], 0);
    let replies: Vec<Reply> = std::thread::scope(|scope| {
        let sent = (0..NODES).flat_map(|node| [(node, &first), (node, &second)]);
        let threads: Vec<_> = sent
            .map(|(node, run)| {
                scope.spawn({
                    let cluster = &cluster;
                    move || cluster.submit(node, run)
                })
            })
            .collect();
        threads.into_iter().map(|t| t.join().unwrap()).collect()
    });
    let applied = replies
        .iter()
        .filter(|reply| reply.status == ReplyStatus::Applied)
        .count();
    assert_eq!(applied, 1, "{replies:?}");
    cluster.settle(1);
    assert_eq!(balances(&cluster, 1), vec![0; NODES]);
    let received = [balances(&cluster, 2)[0], balances(&cluster, 3)[0]];
    assert!(received == [2000, 1000] || received == [1000, 2000]);
}

#[test]
fn bad_runs_are_refused_and_change_nothing() {
    let (cluster, mut people) = cluster("bad", 4, 1000, &[]);
    let refused = |run: &[u8], why: &str| {
        let reply = cluster.submit(0, run);
        assert_eq!(
            (reply.status, reply.text.as_str()),
            (ReplyStatus::Refused, why)
        );
    };
    let person = &mut people[0];
    let good = person.pay(&[(1, 10), (2, 20)], 1);
    let mut stolen = SenderKeys::derive(&[9; 32], CHAIN, person.session, NODES);
    let mut forged = Vec::new();
    stolen.sign_run(0, 0, &[(3, 1000)], &mut forged).unwrap();
    stolen = SenderKeys::derive(&[9; 32], CHAIN, 77, NODES);
    let mut unknown = Vec::new();
    stolen.sign_run(0, 0, &[(3, 1000)], &mut unknown).unwrap();
    const TAG: &str = "wrong sender tag, or the session is not open here";
    refused(&forged, TAG);
    refused(&unknown, TAG);
    for at in 32..good.len() - NODES * TAG_LEN {
        let mut changed = good.clone();
        changed[at] ^= 1;
        assert_eq!(
            cluster.submit(0, &changed).status,
            ReplyStatus::Refused,
            "byte {at}"
        );
    }
    refused(&good[..good.len() - 1], "request does not hold whole runs");
    refused(&[], "request does not hold whole runs");
    assert_eq!(cluster.submit(0, &good).status, ReplyStatus::Applied);
    refused(&good, "run does not start at the next nonce");
    // More than is left, and a request in which only the second run is too large.
    let nonce = person.nonce;
    let too_much = person.pay(&[(1, 969)], 0);
    refused(&too_much, "not enough money in the account");
    person.nonce = nonce;
    let mut pair = person.pay(&[(1, 5)], 0);
    pair.extend(person.pay(&[(1, 964)], 0));
    refused(&pair, "not enough money in the account");
    person.nonce = nonce;
    let rest = person.pay(&[(1, 968)], 0);
    assert_eq!(cluster.submit(0, &rest).status, ReplyStatus::Applied);
    cluster.settle(3);
    assert_eq!(balances(&cluster, 0), vec![0; NODES]);
    assert_eq!(balances(&cluster, 1), vec![1978; NODES]);
}

#[test]
fn money_can_be_spent_as_soon_as_it_arrives_from_another_lane() {
    let (cluster, mut people) = cluster("chain", 8, 100, &[]);
    // One coin of 700 goes around all lanes many times, so every step needs the one before it.
    for (from, person) in people.iter_mut().enumerate().skip(1) {
        let run = person.pay(&[(0, 100)], 0);
        assert_eq!(
            cluster.submit(from % NODES, &run).status,
            ReplyStatus::Applied
        );
    }
    for step in 0..200usize {
        let (from, to) = (step % 8, (step + 1) % 8);
        let run = people[from].pay(&[(to as u16, 800)], 0);
        wait("the money to arrive", || {
            let reply = cluster.submit(from % NODES, &run);
            assert!(
                reply.status == ReplyStatus::Applied
                    || reply.text == "not enough money in the account"
            );
            reply.status == ReplyStatus::Applied
        });
    }
    cluster.settle(207);
    assert_eq!(balances(&cluster, 0), vec![800; NODES]);
}

#[test]
fn a_session_needs_the_wallet_that_owns_the_account() {
    let dir = Dir::new("wallets");
    let (alice, mut bob_wallet) = (Wallet::new(&dir.0, 0, 1 << 40), Wallet::keystore(&dir.0, 1));
    let bob = Wallet::with_wallet(&mut bob_wallet, 1, 50, 1 << 40, 10);
    let cluster = Cluster::new("owner", vec![alice.genesis(1000), bob.genesis(1000)]);
    let why = |reply: Reply| {
        assert_eq!(reply.status, ReplyStatus::Refused);
        reply.text
    };
    // Bob opens a session on Alice's account.
    let thief = Wallet::with_wallet(&mut bob_wallet, 0, 51, 1 << 40, 10);
    assert_eq!(
        why(cluster.open(&thief)),
        "account belongs to another wallet"
    );
    assert_eq!(cluster.open(&bob).status, ReplyStatus::Applied);
    assert_eq!(why(cluster.open(&bob)), "session id is already in use");
    // The same certificate under another session id, with keys Bob did not sign.
    let mut copy = Wallet::with_wallet(&mut bob_wallet, 1, 52, 1 << 40, 10);
    copy.cert = bob.cert.clone();
    assert_eq!(
        why(cluster.open(&copy)),
        "session keys do not match the certificate"
    );
    let expired = Wallet::with_wallet(&mut bob_wallet, 1, 53, 1 << 40, 0);
    assert_eq!(
        why(cluster.open(&expired)),
        "session certificate was refused"
    );
    // Sent to a node that does not lead the lane.
    let mut client = cluster.client(2);
    client
        .open(1, bob.session, &bob.keys.commitments(), &bob.cert)
        .unwrap();
    assert_eq!(
        why(client.receive().unwrap()),
        "account belongs to another lane"
    );
    // A key the wallet did not commit to.
    client.give_key(1, 1, bob.session, &[7; 32]).unwrap();
    assert_eq!(
        why(client.receive().unwrap()),
        "not the key of this node in this session"
    );
    cluster.agree();
}

#[test]
fn spend_cap_and_expiry_end_a_session() {
    let dir = Dir::new("wallets");
    let mut wallet = Wallet::new(&dir.0, 0, 100);
    let cluster = Cluster::new("cap", vec![wallet.genesis(1000)]);
    assert_eq!(cluster.open(&wallet).status, ReplyStatus::Applied);
    let run = wallet.pay(&[(1, 60)], 10);
    assert_eq!(cluster.submit(0, &run).status, ReplyStatus::Applied);
    let nonce = wallet.nonce;
    let run = wallet.pay(&[(1, 31)], 0);
    assert_eq!(cluster.submit(0, &run).text, "session spend cap reached");
    cluster.running().for_each(|node| node.set_epoch(11));
    wallet.nonce = nonce;
    let run = wallet.pay(&[(1, 1)], 0);
    assert_eq!(cluster.submit(0, &run).text, "session has expired");
    cluster.settle(1);
}

/// A sender gives good tags to some nodes and bad ones to the others.
#[test]
fn a_run_with_split_tags_never_splits_the_nodes() {
    let (cluster, mut people) = cluster("split", 4, 1000, &[]);
    let mut applied = 0;
    for good in 1..NODES {
        let person = &mut people[good - 1];
        let mut run = person.pay(&[(3, 100)], 0);
        let tags = run.len() - NODES * TAG_LEN;
        for node in 0..NODES {
            // The home node must accept it, or the run goes nowhere.
            if (node + NODES - person.home()) % NODES >= good {
                run[tags + node * TAG_LEN] ^= 1;
            }
        }
        let reply = cluster.submit(person.home(), &run);
        let enough = good == 3;
        assert_eq!(
            reply.status,
            if enough {
                ReplyStatus::Applied
            } else {
                ReplyStatus::Held
            },
            "{good} good tags"
        );
        applied += u64::from(enough);
        // The session goes on, and so does the lane.
        let run = person.pay(&[(3, 1)], 0);
        assert_eq!(
            cluster.submit(person.home(), &run).status,
            ReplyStatus::Applied
        );
        applied += 1;
    }
    cluster.settle(applied);
    // Held money is out of reach, but it has not moved.
    assert_eq!(balances(&cluster, 3), vec![1103; NODES]);
    assert_eq!(balances(&cluster, 0), vec![999; NODES]);
}

/// A faulty node that vouches for nothing must not get honest senders into trouble.
#[test]
fn a_node_that_vouches_for_nothing_does_not_hold_payments_up() {
    let (cluster, mut people) = cluster("grudge", 3, 1_000_000, &[3]);
    let traitor = Traitor::new(&cluster, 3);
    let mut votes: Vec<Peer> = (0..3).map(|to| traitor.dial(to, Role::Votes)).collect();
    let mut client = cluster.client(0);
    let start = cluster.nodes[0].as_ref().unwrap().applied(0);
    for round in 0..60 {
        let run = people[0].pay(&[(1, 5)], 0);
        client.submit(round, &run).unwrap();
        let node = cluster.nodes[0].as_ref().unwrap();
        wait("node 0 to store the batch", || {
            node.stored(0).0 > start + round
        });
        // As fast as it can, so that its vote is often among the first three.
        let vote = Vote {
            digest: node.stored(0).1,
            except: vec![0],
        };
        for to in &mut votes {
            let (lane, seq) = (0, start + round);
            traitor.vote(
                to,
                &[
                    VoteMsg::Echo {
                        lane,
                        seq,
                        vote: vote.clone(),
                    },
                    VoteMsg::Ready {
                        lane,
                        seq,
                        vote: vote.clone(),
                    },
                ],
            );
        }
    }
    for _ in 0..60 {
        let reply = client.receive().unwrap();
        assert_eq!(reply.status, ReplyStatus::Applied, "{}", reply.text);
    }
    cluster.settle(60);
}

/// The lane's own node sends different batches to different nodes, for a sender that helps it.
#[test]
fn a_traitor_cannot_make_nodes_apply_different_batches() {
    let (cluster, mut people) = cluster("traitor", 8, 1000, &[3]);
    let traitor = Traitor::new(&cluster, 3);
    let (seq, head) = cluster.nodes[0].as_ref().unwrap().stored(3);
    let accomplice = &mut people[3];
    let open = traitor.batch(seq, 1, head, &Traitor::openings(&[accomplice]), &[]);
    let mut batches: Vec<Peer> = (0..3).map(|to| traitor.dial(to, Role::Batches)).collect();
    let mut votes: Vec<Peer> = (0..3).map(|to| traitor.dial(to, Role::Votes)).collect();
    batches.iter_mut().for_each(|to| traitor.send(to, &open));
    give_keys(&cluster, accomplice);

    // Both batches spend the same 1000. Node 0 gets the first, nodes 1 and 2 get the second.
    let first = accomplice.pay(&[(4, 1000)], 0);
    accomplice.nonce = 0;
    let second = accomplice.pay(&[(5, 1000)], 0);
    let first = traitor.batch(seq + 1, 1, open.digest, &[], &[&first]);
    let second = traitor.batch(seq + 1, 1, open.digest, &[], &[&second]);
    traitor.send(&mut batches[0], &first);
    wait("node 0 to store the first batch", || {
        cluster.nodes[0].as_ref().unwrap().stored(3).0 == seq + 2
    });
    // The traitor tells everyone what they want to hear.
    traitor.vote(
        &mut votes[0],
        &traitor.echo_and_ready(seq + 1, first.digest),
    );
    traitor.send(&mut batches[1], &second);
    traitor.send(&mut batches[2], &second);
    traitor.vote(
        &mut votes[1],
        &traitor.echo_and_ready(seq + 1, second.digest),
    );
    traitor.vote(
        &mut votes[2],
        &traitor.echo_and_ready(seq + 1, second.digest),
    );

    // Only the second batch can win. Node 0 has to drop the first one and fetch the second.
    cluster.settle(1);
    assert_eq!(balances(&cluster, 3), vec![0; 3]);
    assert_eq!(balances(&cluster, 4), vec![1000; 3]);
    assert_eq!(balances(&cluster, 5), vec![2000; 3]);
    // The money can be spent in another lane, and node 0 still follows both lanes.
    let run = people[5].pay(&[(6, 2000)], 0);
    assert_eq!(cluster.submit(1, &run).status, ReplyStatus::Applied);
    cluster.settle(2);
}

/// Every node gets another batch, so none of them can win. Only the traitor's own lane stops.
#[test]
fn a_traitor_can_only_stop_its_own_lane() {
    let (mut cluster, mut people) = cluster("stop", 8, 1000, &[3]);
    let traitor = Traitor::new(&cluster, 3);
    let (seq, head) = cluster.nodes[0].as_ref().unwrap().stored(3);
    let openings = Traitor::openings(&[&people[3]]);
    let mut batches: Vec<Peer> = (0..3).map(|to| traitor.dial(to, Role::Batches)).collect();
    let mut votes: Vec<Peer> = (0..3).map(|to| traitor.dial(to, Role::Votes)).collect();
    for (at, to) in batches.iter_mut().enumerate() {
        // The same content with another epoch is another batch.
        let batch = traitor.batch(seq, at as u64, head, &openings, &[]);
        traitor.send(to, &batch);
        traitor.vote(&mut votes[at], &traitor.echo_and_ready(seq, batch.digest));
    }
    for (from, person) in people
        .iter_mut()
        .enumerate()
        .filter(|(from, _)| from % NODES != 3)
    {
        let run = person.pay(&[(7, 10)], 0);
        assert_eq!(
            cluster.submit(from % NODES, &run).status,
            ReplyStatus::Applied
        );
    }
    cluster.settle(6);
    // Nothing is lost when the nodes restart in this state.
    let before = cluster.nodes[1].as_ref().unwrap().state_digest();
    cluster.stop(1);
    cluster.start(1);
    assert_eq!(cluster.nodes[1].as_ref().unwrap().state_digest(), before);
    cluster.agree();
}

/// The lane's node makes up payments for a sender that did not sign them, and overdraws an account.
#[test]
fn a_traitor_cannot_move_money_without_the_sender() {
    let (cluster, mut people) = cluster("forge", 8, 1000, &[3]);
    let traitor = Traitor::new(&cluster, 3);
    let (seq, head) = cluster.nodes[0].as_ref().unwrap().stored(3);
    let mut batches: Vec<Peer> = (0..3).map(|to| traitor.dial(to, Role::Batches)).collect();
    let mut votes: Vec<Peer> = (0..3).map(|to| traitor.dial(to, Role::Votes)).collect();
    let mut everyone = |seq, batch: &Forged| {
        batches.iter_mut().for_each(|to| traitor.send(to, batch));
        votes
            .iter_mut()
            .for_each(|to| traitor.vote(to, &traitor.echo_and_ready(seq, batch.digest)));
    };
    let open = traitor.batch(
        seq,
        1,
        head,
        &Traitor::openings(&[&people[3], &people[7]]),
        &[],
    );
    everyone(seq, &open);
    give_keys(&cluster, &people[3]);
    give_keys(&cluster, &people[7]);

    // The traitor knows only its own key of the victim's session.
    let mut run = people[3].pay(&[(0, 500)], 0);
    let tags = run.len() - NODES * TAG_LEN;
    run[tags..tags + 3 * TAG_LEN].fill(0);
    let forged = traitor.batch(seq + 1, 1, open.digest, &[], &[&run]);
    everyone(seq + 1, &forged);
    wait("the forged batch to be ordered", || {
        cluster.running().all(|node| node.applied(3) == seq + 2)
    });
    assert_eq!(balances(&cluster, 0), vec![1000; 3]);
    cluster.settle(0);

    // More than the account holds, although the accomplice signed it.
    let run = people[7].pay(&[(1, 1001)], 0);
    let overdraft = traitor.batch(seq + 2, 1, forged.digest, &[], &[&run]);
    everyone(seq + 2, &overdraft);
    let run = people[0].pay(&[(1, 1000)], 0);
    assert_eq!(cluster.submit(0, &run).status, ReplyStatus::Applied);
    std::thread::sleep(Duration::from_millis(400));
    cluster.settle(1);
    assert!(cluster.running().all(|node| node.applied(3) == seq + 2));
    assert_eq!(balances(&cluster, 1), vec![2000; 3]);
}

#[test]
fn a_node_that_holds_its_clock_back_cannot_keep_a_session_alive() {
    let dir = Dir::new("wallets");
    let mut wallet = Wallet::with_wallet(&mut Wallet::keystore(&dir.0, 0), 0, 9, 1 << 40, 2);
    let cluster = Cluster::new("clock", vec![wallet.genesis(1000)]);
    assert_eq!(cluster.open(&wallet).status, ReplyStatus::Applied);
    for node in cluster.running().skip(1) {
        node.set_epoch(4);
    }
    let run = wallet.pay(&[(1, 10)], 0);
    assert_eq!(cluster.submit(0, &run).status, ReplyStatus::Held);
    cluster.settle(0);
}

#[test]
fn rubbish_from_a_node_or_a_stranger_does_no_harm() {
    let (cluster, mut people) = cluster("rubbish", 4, 1000, &[]);
    let traitor = Traitor::new(&cluster, 3);
    let mut state = 11u64;
    for round in 0..60 {
        let mut noise = vec![0u8; 300];
        for byte in &mut noise {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            *byte = (state >> 56) as u8;
        }
        let to = round % 3;
        match round % 5 {
            0 => {
                let mut stranger = TcpStream::connect(cluster.addresses[to]).unwrap();
                let _ = stranger.write_all(&noise);
            }
            1 => {
                let mut peer = traitor.dial(to, Role::Votes);
                let _ = send_votes(&mut peer.stream, &mut peer.send, &noise);
            }
            2 => {
                let mut client = TcpStream::connect(cluster.addresses[to]).unwrap();
                let _ = client.write_all(&Hello::client());
                let _ = client.write_all(&noise);
            }
            role => {
                let role = if role == 3 {
                    Role::Batches
                } else {
                    Role::Fetch
                };
                let _ = traitor.dial(to, role).stream.write_all(&noise);
            }
        }
        // Votes for places far in the future.
        let mut peer = traitor.dial(to, Role::Votes);
        let vote = Vote {
            digest: [round as u8; 32],
            except: vec![1, 5],
        };
        traitor.vote(
            &mut peer,
            &[
                VoteMsg::Ready {
                    lane: round % 4,
                    seq: state >> 20,
                    vote: vote.clone(),
                },
                VoteMsg::Echo {
                    lane: round % 4,
                    seq: 3 + state % 50,
                    vote,
                },
                VoteMsg::Progress(vec![u64::MAX; NODES]),
                VoteMsg::Ask {
                    lane: round % 4,
                    seq: state,
                    count: u32::MAX,
                },
            ],
        );
    }
    for person in &mut people {
        let run = person.pay(&[(9, 7)], 0);
        assert_eq!(
            cluster.submit(person.home(), &run).status,
            ReplyStatus::Applied
        );
    }
    cluster.settle(4);
}

/// One node down is fine for the others. Two down stop everything, but nothing is lost.
#[test]
fn nodes_that_were_away_catch_up() {
    let (mut cluster, mut people) = cluster("away", 8, 1_000_000, &[]);
    cluster.stop(2);
    let mut total = 0;
    for round in 0..30u64 {
        for person in people.iter_mut().filter(|w| w.home() != 2) {
            let run = person.pay(&[(2, 1 + round), (6, 2)], 1);
            assert_eq!(
                cluster.submit(person.home(), &run).status,
                ReplyStatus::Applied
            );
            total += 2;
        }
    }
    cluster.settle(total);
    cluster.start(2);
    cluster.settle(total);
    let run = people[2].pay(&[(1, 1_000_100)], 0);
    assert_eq!(
        cluster.submit(2, &run).status,
        ReplyStatus::Applied,
        "money that arrived while it was away"
    );
    total += 1;
    cluster.settle(total);

    cluster.stop(1);
    cluster.stop(3);
    let run = people[0].pay(&[(5, 5)], 0);
    let mut client = cluster.client(0);
    client.submit(1, &run).unwrap();
    std::thread::sleep(Duration::from_millis(300));
    assert!(
        cluster.running().all(|node| node.payments() == total),
        "two nodes must not decide alone"
    );
    cluster.start(3);
    assert_eq!(client.receive().unwrap().status, ReplyStatus::Applied);
    cluster.start(1);
    cluster.settle(total + 1);
}

/// A node that fell behind hangs up and fetches what it missed elsewhere. The lane's node has to
/// notice at once, or its next batch goes nowhere.
#[test]
fn a_node_that_hangs_up_is_called_again_at_once() {
    let (cluster, _people) = cluster("hang_up", 4, 1, &[3]);
    let listener = TcpListener::bind(cluster.addresses[3]).unwrap();
    listener.set_nonblocking(true).unwrap();
    let secret = cluster.configs[3].link_secrets[0];
    // Take the next call about batches of lane 0, and then never read from it.
    let answer = |what: &str| {
        let mut taken = None;
        let start = Instant::now();
        wait(what, || {
            let Ok((mut stream, _)) = listener.accept() else {
                return false;
            };
            stream.set_nonblocking(false).unwrap();
            let Ok(hello) = Hello::read(&mut stream) else {
                return false;
            };
            if (hello.role, hello.from) == (Role::Batches, 0) {
                taken = accept(stream, &hello, &secret, CHAIN, 0).ok();
            }
            taken.is_some()
        });
        (taken.unwrap(), start.elapsed())
    };

    let (quiet, _) = answer("the first call");
    std::thread::sleep(Duration::from_millis(300));
    quiet.stream.shutdown(Shutdown::Both).unwrap();
    let (_again, waited) = answer("a second call");
    assert!(waited < Duration::from_secs(2), "{waited:?}");
}

/// Pass almost all money on from account to account, so that most batches depend on another lane.
fn pay_around(cluster: &Cluster, people: &mut [Wallet], total: &mut u64, times: usize) {
    for step in 0..times {
        let (from, to) = (step % 8, (step + 3) % 8);
        let money = cluster.nodes[from % NODES]
            .as_ref()
            .unwrap()
            .balance(from as u16) as u64;
        if money >= 2 {
            let run = people[from].pay(&[(to as u16, money - 1)], 0);
            assert_eq!(
                cluster.submit(from % NODES, &run).status,
                ReplyStatus::Applied
            );
            *total += 1;
            cluster.settle(*total);
        }
    }
}

/// What a crash or a power loss can do to the files.
#[test]
fn damaged_and_missing_notes_are_learned_again() {
    let (mut cluster, mut people) = cluster("power", 8, 1000, &[]);
    let mut total = 0;
    pay_around(&cluster, &mut people, &mut total, 24);
    for damage in 0..6 {
        let node = damage % NODES;
        cluster.stop(node);
        let dir = cluster.dir.0.join(format!("node{node}"));
        let ordered = |lane: usize| dir.join(format!("lane{lane}.ordered"));
        match damage {
            // All notes are gone.
            0 => (0..NODES).for_each(|lane| std::fs::write(ordered(lane), []).unwrap()),
            // One lane lost its notes, the others need money that came through it.
            1 => std::fs::write(ordered(2), []).unwrap(),
            // The last note was cut in the middle.
            2 => {
                let notes = std::fs::read(ordered(0)).unwrap();
                std::fs::write(ordered(0), &notes[..notes.len() - 7]).unwrap();
            }
            // Bytes of a batch that was never finished.
            3 => {
                let path = dir.join("lane1.log");
                let mut log = std::fs::read(&path).unwrap();
                log.extend_from_slice(&log.clone()[..200]);
                std::fs::write(path, log).unwrap();
            }
            // The node lost everything it had and comes back empty.
            4 => std::fs::remove_dir_all(&dir).unwrap(),
            _ => {}
        }
        cluster.start(node);
        cluster.settle(total);
        if damage == 4 {
            // The session keys are gone too.
            people.iter().for_each(|person| give_keys(&cluster, person));
        }
        pay_around(&cluster, &mut people, &mut total, 8);
    }
    for node in 0..NODES {
        cluster.stop(node);
    }
    for node in 0..NODES {
        cluster.start(node);
    }
    cluster.settle(total);
}

/// Random payments of every size from many senders, while nodes stop and start. The result must be
/// what a plain list of balances gives.
#[test]
fn random_traffic_with_restarts_matches_a_simple_ledger() {
    let (mut cluster, mut people) = cluster("random", 12, 5_000_000, &[]);
    let mut expected = vec![0i64; ACCOUNTS];
    expected[..12].fill(5_000_000);
    let (mut total, mut state) = (0u64, 99u64);
    let mut random = |below: u64| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) % below
    };
    for round in 0..40 {
        let down = (round % 8 == 7).then(|| random(4) as usize);
        if let Some(node) = down {
            cluster.stop(node);
        }
        let mut clients: Vec<_> = (0..NODES)
            .map(|n| (Some(n) != down).then(|| cluster.client(n)))
            .collect();
        let mut sent = [0; NODES];
        for (from, person) in people.iter_mut().enumerate() {
            let Some(client) = &mut clients[person.home()] else {
                continue;
            };
            let mut request = Vec::new();
            for _ in 0..1 + random(3) {
                let count = [1, 2, 30, 900][random(4) as usize];
                let largest = [9, 300, 2000][random(3) as usize].min(300_000 / count);
                let fee = random(3);
                let payments: Vec<(u16, u64)> = (0..count)
                    .map(|_| (random(ACCOUNTS as u64) as u16, 1 + random(largest)))
                    .collect();
                for &(to, amount) in &payments {
                    expected[from] -= (amount + fee) as i64;
                    expected[usize::from(to)] += amount as i64;
                }
                total += count;
                request.extend(person.pay(&payments, fee as u32));
            }
            client.submit(round, &request).unwrap();
            sent[from % NODES] += 1;
        }
        for (client, sent) in clients.iter_mut().zip(sent) {
            for _ in 0..sent {
                let reply = client.as_mut().unwrap().receive().unwrap();
                assert_eq!(reply.status, ReplyStatus::Applied, "{}", reply.text);
            }
        }
        if let Some(node) = down {
            cluster.start(node);
        }
    }
    cluster.settle(total);
    for node in cluster.running() {
        for (account, &money) in expected.iter().enumerate() {
            assert_eq!(node.balance(account as u16), money, "account {account}");
        }
    }
}
