//! Real `vernam-rs testnet --hardened` processes that agree on payments through lanes, and people who
//! try to spend the same money twice.
#![cfg(all(
    feature = "testnet-http",
    feature = "bench-sim",
    not(feature = "mainnet")
))]

use std::fs;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::Barrier;
use std::time::{Duration, Instant};

use vernam_rs::address::Network;
use vernam_rs::field::fill_os_random;
use vernam_rs::ots_session::{
    SESSION_DELEGATION_VERSION, SessionDelegationCert, SessionDelegationHeader, SessionLane,
};
use vernam_rs::ots_wal::OtsKeystoreWal;
use vernam_rs::payment_lanes::run::{SenderKeys, session_key_root};
use vernam_rs::payment_lanes::{LaneClient, Reply, ReplyStatus};
use vernam_rs::safety_finality::HashOtsValidatorKey;
use vernam_rs::testnet_server::format_validator_pubkeys_json;

const NODES: usize = 4;
const PROGRAM: &str = env!("CARGO_BIN_EXE_vernam-rs");
const EACH: u64 = 1_000_000;

fn random<const N: usize>() -> [u8; N] {
    let mut out = [0u8; N];
    fill_os_random(&mut out);
    out
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn free_addresses() -> Vec<SocketAddr> {
    let listeners: Vec<TcpListener> = (0..NODES)
        .map(|_| TcpListener::bind("127.0.0.1:0").unwrap())
        .collect();
    listeners.iter().map(|l| l.local_addr().unwrap()).collect()
}

fn list(addresses: &[SocketAddr]) -> String {
    addresses
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

fn http(address: SocketAddr, request: &str) -> Option<(u16, String)> {
    let mut stream = TcpStream::connect_timeout(&address, Duration::from_secs(1)).ok()?;
    stream.set_read_timeout(Some(Duration::from_secs(5))).ok()?;
    let request = request.replace("HOST", &address.to_string());
    stream.write_all(request.as_bytes()).ok()?;
    let mut answer = String::new();
    stream.read_to_string(&mut answer).ok()?;
    let code = answer.split(' ').nth(1)?.parse().ok()?;
    Some((code, answer.split_once("\r\n\r\n")?.1.to_owned()))
}

fn get(address: SocketAddr, path: &str) -> Option<(u16, String)> {
    http(
        address,
        &format!("GET {path} HTTP/1.1\r\nHost: HOST\r\nConnection: close\r\n\r\n"),
    )
}

/// The text after `"name":` up to the end of the value.
fn field(json: &str, name: &str) -> String {
    let start = json
        .find(&format!("\"{name}\":"))
        .unwrap_or_else(|| panic!("no {name} in {json}"));
    let value = &json[start + name.len() + 3..];
    let end = if value.starts_with('[') {
        value.find(']').unwrap() + 1
    } else {
        value.find([',', '}']).unwrap()
    };
    value[..end].trim_matches('"').to_owned()
}

fn wait(what: &str, mut done: impl FnMut() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(20);
    while !done() {
        assert!(Instant::now() < deadline, "waited too long for {what}");
        std::thread::sleep(Duration::from_millis(50));
    }
}

struct Wallet {
    wal: OtsKeystoreWal,
    account: u16,
}

struct Session {
    keys: SenderKeys,
    id: u32,
    lane: usize,
}

struct Network4 {
    dir: PathBuf,
    web: Vec<SocketAddr>,
    lanes: Vec<SocketAddr>,
    nodes: Vec<Option<Child>>,
    wallets: Vec<Wallet>,
}

impl Drop for Network4 {
    fn drop(&mut self) {
        for node in self.nodes.iter_mut().flatten() {
            let _ = node.kill();
            let _ = node.wait();
        }
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn testnet(dir: &Path, web: SocketAddr, node: usize) -> Command {
    let mut command = Command::new(PROGRAM);
    command
        .args(["testnet", "--hardened", "--bind", &web.to_string()])
        .args(["--validator-id", &node.to_string()])
        .arg("--validator-keys")
        .arg(dir.join("validators.json"))
        .arg("--data-dir")
        .arg(dir.join(format!("node{node}")))
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::piped());
    command
}

impl Network4 {
    /// Four nodes, and `accounts` wallets with money, numbered from 0.
    fn start(name: &str, accounts: u16) -> Self {
        let dir = std::env::temp_dir().join(format!("vernam_live_{name}_{}", hex(&random::<8>())));
        fs::create_dir_all(&dir).unwrap();
        let validators: Vec<_> = (0..NODES as u64)
            .map(|id| HashOtsValidatorKey::from_seed_with_height(id, random(), 4).public_key())
            .collect();
        fs::write(
            dir.join("validators.json"),
            format_validator_pubkeys_json(&validators),
        )
        .unwrap();
        let mut genesis = String::new();
        let wallets = (0..accounts)
            .map(|account| {
                let wallet = Self::wallet(&dir, account);
                genesis += &format!(
                    "{account} {} {EACH}\n",
                    wallet.wal.address().to_bech32m(Network::Testnet)
                );
                wallet
            })
            .collect();
        fs::write(dir.join("genesis"), genesis).unwrap();
        let made = Command::new(PROGRAM)
            .args(["lanes", "keygen", "--out"])
            .arg(dir.join("keys"))
            .output()
            .unwrap();
        assert!(made.status.success());
        let mut network = Self {
            web: free_addresses(),
            lanes: free_addresses(),
            dir,
            nodes: Vec::new(),
            wallets,
        };
        for node in 0..NODES {
            let child = network.spawn(node);
            network.nodes.push(Some(child));
        }
        network.settle(0);
        network
    }

    fn wallet(dir: &Path, account: u16) -> Wallet {
        let path = dir.join(format!("wallet{account}"));
        let wal =
            OtsKeystoreWal::from_master_seed_offline(&path, &random(), Network::Testnet, 4, None)
                .unwrap();
        Wallet { wal, account }
    }

    fn command(&self, node: usize) -> Command {
        let mut command = testnet(&self.dir, self.web[node], node);
        command
            .args([
                "--lanes-bind",
                &self.lanes[node].to_string(),
                "--lanes-peers",
                &list(&self.lanes),
            ])
            .arg("--lanes-keys")
            .arg(self.dir.join(format!("keys/node{node}.keys")))
            .arg("--lanes-genesis")
            .arg(self.dir.join("genesis"));
        command
    }

    fn spawn(&self, node: usize) -> Child {
        self.command(node).spawn().unwrap()
    }

    fn status(&self, node: usize) -> Option<String> {
        let (code, status) = get(self.web[node], "/status")?;
        // Everything about the lanes sits in one object, and names repeat outside of it.
        (code == 200).then(|| status[status.find("\"lanes\":").unwrap()..].to_owned())
    }

    /// Wait until all running nodes report `payments` payments, see each other, and agree.
    fn settle(&self, payments: u64) {
        let up: Vec<bool> = self.nodes.iter().map(Option::is_some).collect();
        let up = if up.is_empty() { vec![true; NODES] } else { up };
        wait("the nodes to agree", || {
            let states: Vec<Option<String>> = (0..NODES)
                .filter(|&n| up[n])
                .map(|n| self.status(n))
                .collect();
            let Some(states) = states.into_iter().collect::<Option<Vec<_>>>() else {
                return false;
            };
            let online = up.iter().map(bool::to_string).collect::<Vec<_>>().join(",");
            states.iter().all(|s| {
                field(s, "payments") == payments.to_string()
                    && field(s, "online") == format!("[{online}]")
                    && field(s, "running") == "true"
                    && field(s, "state_digest") == field(&states[0], "state_digest")
            })
        });
    }

    fn balance(&self, account: u16) -> i64 {
        let balances: Vec<String> = (0..NODES)
            .filter(|&n| self.nodes[n].is_some())
            .map(|n| {
                field(
                    &get(self.web[n], &format!("/lanes/account/{account}"))
                        .unwrap()
                        .1,
                    "balance_vern",
                )
            })
            .collect();
        assert!(
            balances.windows(2).all(|w| w[0] == w[1]),
            "nodes report {balances:?}"
        );
        balances[0].parse().unwrap()
    }

    fn client(&self, node: usize) -> LaneClient {
        LaneClient::connect(self.lanes[node]).unwrap()
    }

    /// Open a session that may spend everything, and give every node its key.
    fn session(&mut self, account: u16) -> Session {
        let wallet = self
            .wallets
            .iter_mut()
            .find(|w| w.account == account)
            .unwrap();
        let (id, lane) = (u32::from_le_bytes(random()), usize::from(account) % NODES);
        let chain_id = Network::Testnet.chain_id();
        let keys = SenderKeys::derive(&random(), chain_id, id, NODES);
        let header = SessionDelegationHeader {
            version: SESSION_DELEGATION_VERSION,
            chain_id,
            shard_id: 0,
            epoch_start: 0,
            epoch_end: 1 << 40,
            max_spend_cap: EACH,
            max_seq: 1 << 40,
            allowed_lane: SessionLane::Express,
            owner_address: wallet.wal.address(),
            session_key_root: session_key_root(id, &keys.commitments()),
            owner_account_idx: Some(u32::from(account)),
        };
        let cert = SessionDelegationCert::sign_offline(&mut wallet.wal, header, None).unwrap();
        let mut home = self.client(lane);
        home.open(0, id, &keys.commitments(), &cert).unwrap();
        applied(&home.receive().unwrap());
        for node in 0..NODES {
            let mut client = self.client(node);
            wait("a node to learn of the session", || {
                client.give_key(0, lane, id, keys.node_key(node)).unwrap();
                client.receive().unwrap().status == ReplyStatus::Applied
            });
        }
        Session { keys, id, lane }
    }
}

fn applied(reply: &Reply) {
    assert_eq!(reply.status, ReplyStatus::Applied, "{}", reply.text);
}

fn signed(session: &Session, nonce: u64, to: u16, amount: u64) -> Vec<u8> {
    let mut run = Vec::new();
    session
        .keys
        .sign_run(nonce, 0, &[(to, amount)], &mut run)
        .unwrap();
    run
}

#[test]
fn the_same_money_cannot_be_spent_twice() {
    const ROUNDS: u16 = 8;
    let mut network = Network4::start("double", 2 * ROUNDS);
    let mut paid = 0;
    for account in 0..2 * ROUNDS {
        // Even accounts sign two different payments with the same number. Odd accounts use two sessions,
        // like someone paying from two computers. Either way, both payments spend all the money.
        let first = network.session(account);
        let second = if account % 2 == 0 {
            None
        } else {
            Some(network.session(account))
        };
        let runs = [
            signed(&first, 0, 1000, EACH),
            signed(second.as_ref().unwrap_or(&first), 0, 2000, EACH),
        ];
        assert_ne!(first.id, second.as_ref().map_or(0, |s| s.id));
        // Both go to all four nodes at the same moment.
        let line = Barrier::new(2 * NODES);
        let accepted: Vec<(usize, usize)> = std::thread::scope(|scope| {
            let mut senders = Vec::new();
            for (which, run) in runs.iter().enumerate() {
                for node in 0..NODES {
                    let (line, mut client) = (&line, network.client(node));
                    senders.push(scope.spawn(move || {
                        line.wait();
                        client.submit(0, run).unwrap();
                        let reply = client.receive().unwrap();
                        (reply.status != ReplyStatus::Refused).then_some((which, node))
                    }));
                }
            }
            senders
                .into_iter()
                .filter_map(|s| s.join().unwrap())
                .collect()
        });
        assert_eq!(accepted.len(), 1, "account {account}: {accepted:?}");
        assert_eq!(
            accepted[0].1, first.lane,
            "only the account's own lane may take it"
        );
        paid += 1;
        network.settle(paid);
        assert_eq!(network.balance(account), 0);
    }
    let received = [network.balance(1000), network.balance(2000)];
    assert_eq!(
        received.iter().sum::<i64>(),
        i64::from(2 * ROUNDS) * EACH as i64,
        "{received:?}"
    );
}

#[test]
fn a_node_that_was_killed_catches_up_and_a_wallet_can_pay() {
    let mut network = Network4::start("killed", 4);
    let pay = |network: &Network4, account: u16, to: &str| -> Output {
        Command::new(PROGRAM)
            .args([
                "lanes",
                "pay",
                "--account",
                &account.to_string(),
                "--to",
                to,
            ])
            .args(["--nodes", &list(&network.lanes), "--dir"])
            .arg(network.dir.join(format!("wallet{account}")))
            .output()
            .unwrap()
    };
    let text = |output: &Output| {
        String::from_utf8_lossy(&output.stdout).into_owned()
            + &String::from_utf8_lossy(&output.stderr)
    };
    // The wallets are used by other processes from here on.
    network.wallets.clear();

    let output = pay(&network, 0, "7:100,8:250");
    assert!(
        output.status.success() && text(&output).contains("so it is final"),
        "{}",
        text(&output)
    );
    network.settle(2);
    assert_eq!(
        [0, 7, 8].map(|a| network.balance(a)),
        [EACH as i64 - 350, 100, 250]
    );

    let output = pay(&network, 0, &format!("7:{EACH}"));
    assert!(
        !output.status.success() && text(&output).contains("not enough money"),
        "{}",
        text(&output)
    );

    // Node 3 dies without warning. The accounts of the other lanes can still pay.
    let mut dead = network.nodes[3].take().unwrap();
    dead.kill().unwrap();
    dead.wait().unwrap();
    for account in 0..3 {
        let output = pay(&network, account, "9:1000");
        assert!(output.status.success(), "{}", text(&output));
    }
    let output = pay(&network, 3, "9:1000");
    assert!(
        !output.status.success() && text(&output).contains("has to wait"),
        "{}",
        text(&output)
    );
    network.settle(5);

    network.nodes[3] = Some(network.spawn(3));
    network.settle(5);
    assert_eq!(network.balance(9), 3000);
    let output = pay(&network, 3, "9:1000");
    assert!(output.status.success(), "{}", text(&output));
    network.settle(6);
    let metrics = get(network.web[3], "/metrics").unwrap().1;
    for line in [
        "vernam_lane_running 1",
        "vernam_lane_nodes_online 4",
        "vernam_lane_payments 6",
    ] {
        assert!(metrics.contains(line), "no {line} in {metrics}");
    }
}

/// A node whose disk is full can't keep its promises any more, so it has to stop, and say why.
#[cfg(unix)]
#[test]
fn a_node_with_a_full_disk_stops_and_later_goes_on() {
    use std::os::unix::process::CommandExt;
    let mut network = Network4::start("full", 1);
    let mut old = network.nodes[2].take().unwrap();
    old.kill().unwrap();
    old.wait().unwrap();
    // The limit counts blocks of 512 or 1024 bytes, depending on the shell.
    let node = network.command(2);
    let mut limited = Command::new("sh");
    limited.args(["-c", "trap '' XFSZ; ulimit -f 800; exec \"$@\"", "sh"]);
    limited.arg(node.get_program()).args(node.get_args());
    limited
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .process_group(0);
    network.nodes[2] = Some(limited.spawn().unwrap());
    network.settle(0);

    let session = network.session(0);
    let mut home = network.client(0);
    const RUNS: u64 = 80;
    const EACH_RUN: u64 = 8192;
    let mut paid = 0;
    for run in 0..RUNS {
        let mut signed = Vec::new();
        let payments = vec![(5, 1); EACH_RUN as usize];
        session
            .keys
            .sign_run(run * EACH_RUN, 0, &payments, &mut signed)
            .unwrap();
        home.submit(run, &signed).unwrap();
        let reply = home.receive().unwrap();
        if reply.status == ReplyStatus::Refused {
            break;
        }
        paid += EACH_RUN;
    }
    let output = network.nodes[2].take().unwrap().wait_with_output().unwrap();
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.code() == Some(1) && error.contains("payment lane stopped"),
        "{error}"
    );
    network.settle(paid);
    network.nodes[2] = Some(network.spawn(2));
    network.settle(paid);
    assert_eq!(network.balance(5), paid as i64);
}

#[test]
fn the_old_payment_path_is_gone_and_unsafe_settings_are_refused() {
    let network = Network4::start("refused", 0);
    for path in ["/tx/wave", "/p2p/wave", "/session/register", "/p2p/session"] {
        let request = format!(
            "POST {path} HTTP/1.1\r\nHost: HOST\r\nContent-Type: application/json\r\nContent-Length: 2\r\nConnection: close\r\n\r\n{{}}"
        );
        assert_eq!(http(network.web[0], &request).unwrap().0, 404, "{path}");
    }
    assert_eq!(get(network.web[0], "/lanes/account/65536").unwrap().0, 400);

    let refused = |change: &dyn Fn(&mut Command), reason: &str| {
        let mut command = testnet(&network.dir, "127.0.0.1:0".parse().unwrap(), 9);
        change(&mut command);
        let output = command.spawn().unwrap().wait_with_output().unwrap();
        let error = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(
            !output.status.success() && error.contains(reason),
            "expected '{reason}' in: {error}"
        );
    };
    for old in ["--peer", "--wave-key-file", "--genesis-alloc"] {
        refused(&|c| _ = c.args([old, "x"]), "the old payment path");
    }
    refused(&|c| _ = c.args(["--lanes-bind", "127.0.0.1:0"]), "together");
    let keys = network.dir.join("keys/node0.keys");
    refused(
        &|c| {
            _ = c
                .args([
                    "--lanes-bind",
                    "0.0.0.0:0",
                    "--lanes-peers",
                    &list(&network.lanes),
                    "--lanes-keys",
                ])
                .arg(&keys)
        },
        "not a private address",
    );
    let old = network.dir.join("node9/waves.wal");
    fs::write(&old, b"old payments").unwrap();
    refused(&|_| {}, "old payment path");
    assert_eq!(
        fs::read(&old).unwrap(),
        b"old payments",
        "the file is left alone"
    );
}
