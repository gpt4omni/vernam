//! Four `vernam-rs lanes node` processes that are killed without warning while payments are flowing.
#![cfg(not(feature = "mainnet"))]

use std::io::{BufRead, BufReader};
use std::net::{SocketAddr, TcpListener};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::{Duration, Instant, SystemTime};

use vernam_rs::address::Network;
use vernam_rs::ots_session::{
    SESSION_DELEGATION_VERSION, SessionDelegationCert, SessionDelegationHeader, SessionLane,
};
use vernam_rs::ots_wal::OtsKeystoreWal;
use vernam_rs::payment_lanes::run::{SenderKeys, session_key_root};
use vernam_rs::payment_lanes::{LaneClient, Reply, ReplyStatus};

const NODES: usize = 4;
const CHAIN: u64 = Network::Testnet.chain_id();
const MONEY: u64 = 1_000_000_000;

struct Cluster {
    dir: PathBuf,
    addresses: Vec<SocketAddr>,
    nodes: Vec<Option<Child>>,
}

impl Cluster {
    fn start(&mut self, node: usize) {
        let peers: Vec<String> = self.addresses.iter().map(SocketAddr::to_string).collect();
        let mut child = Command::new(env!("CARGO_BIN_EXE_vernam-rs"))
            .args([
                "lanes",
                "node",
                "--node",
                &node.to_string(),
                "--bind",
                &peers[node],
                "--peers",
                &peers.join(","),
            ])
            .arg("--link-keys")
            .arg(self.dir.join(format!("keys/node{node}.keys")))
            .arg("--genesis")
            .arg(self.dir.join("genesis"))
            .arg("--data-dir")
            .arg(self.dir.join(format!("node{node}")))
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        assert!(
            output
                .lines()
                .map_while(Result::ok)
                .any(|line| line == "running"),
            "node {node} did not start"
        );
        self.nodes[node] = Some(child);
    }

    /// End a node at once, without any chance to clean up.
    fn kill(&mut self, node: usize) {
        let mut child = self.nodes[node].take().unwrap();
        child.kill().unwrap();
        child.wait().unwrap();
    }

    fn client(&self, node: usize) -> LaneClient {
        LaneClient::connect(self.addresses[node]).unwrap()
    }

    fn report(&self, node: usize) -> String {
        let mut client = self.client(node);
        client.report(0).unwrap();
        client.receive().unwrap().text
    }
}

impl Drop for Cluster {
    fn drop(&mut self) {
        for child in self.nodes.iter_mut().flatten() {
            let _ = child.kill();
            let _ = child.wait();
        }
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn wait(what: &str, mut done: impl FnMut() -> bool) {
    let start = Instant::now();
    while !done() {
        assert!(
            start.elapsed() < Duration::from_secs(30),
            "timed out waiting for {what}"
        );
        std::thread::sleep(Duration::from_millis(5));
    }
}

fn open_session(dir: &Path, account: u16) -> (SenderKeys, SessionDelegationCert) {
    let mut seed = [7u8; 32];
    seed[0] = account as u8;
    let path = dir.join(format!("wallet{account}"));
    let mut wallet =
        OtsKeystoreWal::from_master_seed_offline(path, &seed, Network::Testnet, 4, None).unwrap();
    let session = u32::from(account) + 1;
    let keys = SenderKeys::derive(&seed.map(|b| b ^ 0x5A), CHAIN, session, NODES);
    let today = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .unwrap()
        .as_secs()
        / 86_400;
    let header = SessionDelegationHeader {
        version: SESSION_DELEGATION_VERSION,
        chain_id: CHAIN,
        shard_id: 0,
        epoch_start: 0,
        epoch_end: today + 2,
        max_spend_cap: MONEY,
        max_seq: 1 << 40,
        allowed_lane: SessionLane::Express,
        owner_address: wallet.address(),
        session_key_root: session_key_root(session, &keys.commitments()),
        owner_account_idx: Some(u32::from(account)),
    };
    (
        keys,
        SessionDelegationCert::sign_offline(&mut wallet, header, None).unwrap(),
    )
}

fn applied(reply: Reply) {
    assert_eq!(reply.status, ReplyStatus::Applied, "{}", reply.text);
}

#[test]
fn killed_nodes_come_back_without_losing_or_repeating_a_payment() {
    let mut salt = [0u8; 8];
    vernam_rs::field::fill_os_random(&mut salt);
    let dir = std::env::temp_dir().join(format!(
        "vernam_lanes_crash_{:016x}",
        u64::from_le_bytes(salt)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let ports: Vec<TcpListener> = (0..NODES)
        .map(|_| TcpListener::bind("127.0.0.1:0").unwrap())
        .collect();
    let addresses = ports
        .iter()
        .map(|port| port.local_addr().unwrap())
        .collect();
    drop(ports);
    let mut cluster = Cluster {
        dir: dir.clone(),
        addresses,
        nodes: (0..NODES).map(|_| None).collect(),
    };
    let made = Command::new(env!("CARGO_BIN_EXE_vernam-rs"))
        .args(["lanes", "keygen", "--nodes", "4", "--out"])
        .arg(dir.join("keys"))
        .output()
        .unwrap();
    assert!(made.status.success());
    let sessions: Vec<_> = (0..NODES as u16)
        .map(|account| open_session(&dir, account))
        .collect();
    let genesis = sessions.iter().enumerate().map(|(account, (_, cert))| {
        format!(
            "{account} {} {MONEY}\n",
            cert.header.owner_address.to_bech32m(Network::Testnet)
        )
    });
    std::fs::write(dir.join("genesis"), genesis.collect::<String>()).unwrap();
    (0..NODES).for_each(|node| cluster.start(node));
    for (home, (keys, cert)) in sessions.iter().enumerate() {
        let mut client = cluster.client(home);
        client
            .open(0, home as u32 + 1, &keys.commitments(), cert)
            .unwrap();
        applied(client.receive().unwrap());
        for node in 0..NODES {
            let mut client = cluster.client(node);
            wait("the session key", || {
                client
                    .give_key(0, home, home as u32 + 1, keys.node_key(node))
                    .unwrap();
                client.receive().unwrap().status == ReplyStatus::Applied
            });
        }
    }

    // Node 3 is killed again and again while the other three lanes keep paying, one request after
    // the other, so every answer means that the payments are final.
    let (stop, total) = (AtomicBool::new(false), AtomicU64::new(0));
    let clients: Vec<LaneClient> = (0..3).map(|home| cluster.client(home)).collect();
    std::thread::scope(|scope| {
        for (home, mut client) in clients.into_iter().enumerate() {
            let (stop, total, keys) = (&stop, &total, &sessions[home].0);
            scope.spawn(move || {
                let payments: Vec<(u16, u64)> =
                    (0..500).map(|i| (i % 8, 1 + u64::from(i % 3))).collect();
                let mut nonce = 0;
                while !stop.load(Ordering::Relaxed) {
                    let mut request = Vec::new();
                    keys.sign_run(nonce, 1, &payments, &mut request).unwrap();
                    client.submit(nonce, &request).unwrap();
                    applied(client.receive().unwrap());
                    nonce += payments.len() as u64;
                    total.fetch_add(payments.len() as u64, Ordering::Relaxed);
                }
            });
        }
        for round in 0..8 {
            std::thread::sleep(Duration::from_millis(60 + 37 * round));
            cluster.kill(3);
            std::thread::sleep(Duration::from_millis(20 * round));
            cluster.start(3);
        }
        std::thread::sleep(Duration::from_millis(200));
        stop.store(true, Ordering::Relaxed);
    });
    let total = total.load(Ordering::Relaxed);
    assert!(total > 10_000, "only {total} payments were made");
    let settled = |cluster: &Cluster| {
        wait("all nodes to agree", || {
            let reports: Vec<String> = (0..NODES).map(|node| cluster.report(node)).collect();
            let done = |report: &String| {
                report.starts_with(&format!("payments={total} "))
                    && report.contains(" conserved=true ")
            };
            reports.iter().all(done) && reports.windows(2).all(|pair| pair[0] == pair[1])
        });
    };
    settled(&cluster);

    // All of them at once, as in a power cut.
    let before = cluster.report(0);
    (0..NODES).for_each(|node| cluster.kill(node));
    (0..NODES).for_each(|node| cluster.start(node));
    settled(&cluster);
    assert_eq!(cluster.report(0), before);
}
