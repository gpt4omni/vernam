//! `vernam-rs lanes`: make link keys, run a node, and measure a cluster of four processes.

use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Write as _};
use std::net::{SocketAddr, TcpListener, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::{Barrier, Condvar, Mutex};
use std::time::{Duration, Instant};

use super::run::{SenderKeys, session_key_root};
use super::{
    ACCOUNTS, GenesisAccount, LaneClient, LaneConfig, LaneNode, MAX_BATCH_BYTES, Reply,
    ReplyStatus, new_link_secrets,
};
use crate::address::{Network, VernamAddress};
use crate::field::fill_os_random;
use crate::ots_session::{
    SESSION_DELEGATION_VERSION, SessionDelegationCert, SessionDelegationHeader, SessionLane,
};
use crate::ots_wal::OtsKeystoreWal;
use crate::storage::detect_filesystem_type;

type Res<T> = Result<T, String>;

const USAGE: &str = "usage:
  vernam-rs lanes keygen --nodes 4 --out <dir>
  vernam-rs lanes node --node <index> --bind <host:port> --peers <host:port,...> \\
      --link-keys <file> --genesis <file> --data-dir <dir> [--chain-id <id>]
      (the genesis file has one \"account owner-address amount\" line per account)
  vernam-rs lanes pay --account <number> --to <account:amount,...> --nodes <host:port,...> [--fee 0] \\
      [--name <wallet>] [--passphrase-file <file>]
  vernam-rs lanes bench [--payments <millions>] [--senders <n>] [--run <payments>] \\
      [--amounts small|mixed] [--recipients senders|all] [--in-flight <n>] [--request-kb <n>] [--data-dir <dir>]";

fn text(e: impl std::fmt::Display) -> String {
    e.to_string()
}

/// Run a `lanes` subcommand.
pub fn run(args: &[String]) -> Res<()> {
    let rest = args.get(1..).unwrap_or(&[]);
    match args.first().map(String::as_str) {
        Some("keygen") => keygen(rest),
        Some("node") => node(rest),
        Some("bench") => bench(rest),
        _ => Err(USAGE.into()),
    }
}

fn flag<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
    let at = args.iter().position(|arg| arg == name)?;
    args.get(at + 1).map(String::as_str)
}

fn required<'a>(args: &'a [String], name: &str) -> Res<&'a str> {
    flag(args, name).ok_or_else(|| format!("missing {name}\n{USAGE}"))
}

fn number(args: &[String], name: &str, default: usize) -> Res<usize> {
    flag(args, name).map_or(Ok(default), |v| {
        v.parse().map_err(|_| format!("{name} needs a number"))
    })
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut out, b| {
        let _ = write!(out, "{b:02x}");
        out
    })
}

fn secret_from_hex(line: &str) -> Option<[u8; 32]> {
    let digits = line.trim().as_bytes();
    let mut out = [0u8; 32];
    if digits.len() != 64 {
        return None;
    }
    for (byte, pair) in out.iter_mut().zip(digits.as_chunks::<2>().0) {
        let digit = |c: u8| char::from(c).to_digit(16);
        *byte = (digit(pair[0])? << 4 | digit(pair[1])?) as u8;
    }
    Some(out)
}

/// Sessions expire by the day. All nodes count the same days, because they use UTC.
pub(crate) fn today() -> u64 {
    let since = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
    since.map_or(0, |time| time.as_secs() / 86_400)
}

/// Write one key file per node. Each node must get only its own file.
fn write_link_keys(dir: &Path, nodes: usize) -> Res<()> {
    super::log::create_private_dir(dir).map_err(text)?;
    for (node, secrets) in new_link_secrets(nodes).iter().enumerate() {
        let path = dir.join(format!("node{node}.keys"));
        if path.exists() {
            return Err(format!("{} already exists", path.display()));
        }
        let lines: String = secrets.iter().map(|secret| hex(secret) + "\n").collect();
        let mut file = super::log::open_private(&path).map_err(text)?;
        file.write_all(lines.as_bytes())
            .and_then(|()| file.sync_all())
            .map_err(text)?;
    }
    Ok(())
}

fn keygen(args: &[String]) -> Res<()> {
    let nodes = number(args, "--nodes", 4)?;
    if super::quorum::Quorum::new(nodes).is_none() {
        return Err("a cluster has 4 to 16 nodes".into());
    }
    let dir = PathBuf::from(required(args, "--out")?);
    write_link_keys(&dir, nodes)?;
    println!(
        "Wrote {nodes} key files to {}. Give each node only its own file.",
        dir.display()
    );
    Ok(())
}

/// Read `account:amount,account:amount`.
pub fn read_payments(list: &str) -> Res<Vec<(u16, u64)>> {
    list.split(',')
        .map(|item| {
            let (account, amount) = item.trim().split_once(':')?;
            Some((
                account.parse().ok()?,
                amount.parse().ok().filter(|&amount| amount > 0)?,
            ))
        })
        .collect::<Option<_>>()
        .ok_or_else(|| "write payments as account:amount, separated by commas".into())
}

/// Read a list of node addresses, separated by commas.
pub fn read_nodes(list: &str) -> Res<Vec<SocketAddr>> {
    list.split(',').map(resolve).collect()
}

/// Read `account owner amount` lines.
pub(crate) fn read_genesis(path: &Path) -> Res<Vec<GenesisAccount>> {
    let all = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let lines = all
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'));
    lines
        .map(|line| {
            let mut words = line.split_whitespace();
            let account = words.next().and_then(|w| w.parse().ok());
            let owner = words
                .next()
                .and_then(|w| VernamAddress::from_bech32m(w).ok())
                .map(|(_, address)| address);
            let amount = words.next().and_then(|w| w.parse().ok());
            match (account, owner, amount, words.next()) {
                (Some(account), Some(owner), Some(amount), None) => Ok(GenesisAccount {
                    account,
                    owner,
                    amount,
                }),
                _ => Err(format!("bad genesis line: {line}")),
            }
        })
        .collect()
}

pub(crate) fn resolve(address: &str) -> Res<SocketAddr> {
    let mut found = address
        .trim()
        .to_socket_addrs()
        .map_err(|e| format!("{address}: {e}"))?;
    found
        .next()
        .ok_or_else(|| format!("{address}: no address found"))
}

/// Read a file made by `lanes keygen`.
pub(crate) fn read_link_keys(path: &Path) -> Res<Vec<[u8; 32]>> {
    let mut keys = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let secrets: Option<Vec<[u8; 32]>> = keys.lines().map(secret_from_hex).collect();
    keys.clear();
    secrets.ok_or_else(|| format!("{} is not a link key file", path.display()))
}

fn node(args: &[String]) -> Res<()> {
    let config = LaneConfig {
        chain_id: number(args, "--chain-id", Network::Testnet.chain_id() as usize)? as u64,
        node: number(args, "--node", usize::MAX)?,
        link_secrets: read_link_keys(Path::new(required(args, "--link-keys")?))?,
        data_dir: PathBuf::from(required(args, "--data-dir")?),
        genesis: read_genesis(Path::new(required(args, "--genesis")?))?,
        epoch: today(),
    };
    let listener = TcpListener::bind(required(args, "--bind")?).map_err(text)?;
    println!("listening on {}", listener.local_addr().map_err(text)?);
    let mut stdin = BufReader::new(std::io::stdin()).lines();
    // The benchmark lets the system pick the ports, so it sends the list once all nodes listen.
    let peers = match required(args, "--peers")? {
        "-" => stdin
            .next()
            .ok_or("no peer list on standard input")?
            .map_err(text)?,
        list => list.to_owned(),
    };
    let peers = read_nodes(&peers)?;
    let node = LaneNode::start(config, listener, peers).map_err(text)?;
    println!("running");
    if flag(args, "--peers") == Some("-") {
        // Stop together with the benchmark.
        for _ in stdin.by_ref() {}
        return node.failure().map_or(Ok(()), Err);
    }
    loop {
        std::thread::sleep(Duration::from_secs(1));
        node.set_epoch(today());
        if let Some(why) = node.failure() {
            return Err(why);
        }
    }
}

/// Node processes and their files, removed when dropped.
struct Processes {
    children: Vec<Child>,
    dir: PathBuf,
}

impl Drop for Processes {
    fn drop(&mut self) {
        for child in &mut self.children {
            drop(child.stdin.take());
        }
        for child in &mut self.children {
            let deadline = Instant::now() + Duration::from_secs(5);
            while matches!(child.try_wait(), Ok(None)) && Instant::now() < deadline {
                std::thread::sleep(Duration::from_millis(5));
            }
            let _ = child.kill();
            let _ = child.wait();
        }
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

struct Sender {
    keys: SenderKeys,
    account: u16,
    session: u32,
    cert: SessionDelegationCert,
    nonce: u64,
}

fn expect_applied(reply: Reply) -> Res<String> {
    match reply.status {
        ReplyStatus::Applied => Ok(reply.text),
        status => Err(format!("{status:?}: {}", reply.text)),
    }
}

fn report_field<'a>(report: &'a str, name: &str) -> Option<&'a str> {
    report
        .split_whitespace()
        .find_map(|part| part.strip_prefix(name)?.strip_prefix('='))
}

struct Workload {
    payments: usize,
    senders: usize,
    run: usize,
    small: bool,
    all_accounts: bool,
    in_flight: usize,
    /// Bytes in one request.
    request: usize,
}

/// A client's requests that have no answer yet.
struct Open {
    sent: Mutex<(std::collections::HashMap<u64, Instant>, bool)>,
    answered: Condvar,
}

fn bench(args: &[String]) -> Res<()> {
    let load = Workload {
        payments: number(args, "--payments", 64)? * 1_000_000,
        senders: number(args, "--senders", 8)?,
        run: number(args, "--run", 2048)?,
        small: flag(args, "--amounts") == Some("small"),
        all_accounts: flag(args, "--recipients") != Some("senders"),
        in_flight: number(args, "--in-flight", 4)?.max(1),
        request: number(args, "--request-kb", 512)?.clamp(1, 1024) * 1024,
    };
    const NODES: usize = 4;
    if load.senders < NODES || load.senders > 4096 || load.run == 0 || load.run > 65_536 {
        return Err("needs 4 to 4096 senders and runs of 1 to 65,536 payments".into());
    }
    let parent = flag(args, "--data-dir").map_or_else(std::env::temp_dir, PathBuf::from);
    let mut salt = [0u8; 8];
    fill_os_random(&mut salt);
    let dir = parent.join(format!("vernam_lanes_bench_{}", hex(&salt)));
    std::fs::create_dir_all(&dir).map_err(text)?;
    let mut cluster = Processes {
        children: Vec::new(),
        dir: dir.clone(),
    };

    // Wallets, sessions, and the genesis list.
    let chain_id = Network::Testnet.chain_id();
    let each = crate::tokenomics::MAX_SUPPLY / load.senders as u64;
    let mut senders = Vec::new();
    let mut genesis = String::new();
    for account in 0..load.senders as u16 {
        let mut seeds = [0u8; 64];
        fill_os_random(&mut seeds);
        let (wallet_seed, session_seed) = seeds.split_first_chunk::<32>().expect("64 bytes");
        let path = dir.join(format!("wallet{account}"));
        let mut wallet =
            OtsKeystoreWal::from_master_seed_offline(&path, wallet_seed, Network::Testnet, 4, None)
                .map_err(text)?;
        let session = 1000 + u32::from(account);
        let keys = SenderKeys::derive(
            session_seed.first_chunk().expect("32 bytes"),
            chain_id,
            session,
            NODES,
        );
        let header = SessionDelegationHeader {
            version: SESSION_DELEGATION_VERSION,
            chain_id,
            shard_id: 0,
            epoch_start: 0,
            epoch_end: today() + 1,
            max_spend_cap: u64::MAX >> 1,
            max_seq: 1 << 48,
            allowed_lane: SessionLane::Express,
            owner_address: wallet.address(),
            session_key_root: session_key_root(session, &keys.commitments()),
            owner_account_idx: Some(u32::from(account)),
        };
        let _ = writeln!(
            genesis,
            "{account} {} {each}",
            header.owner_address.to_bech32m(Network::Testnet)
        );
        let cert = SessionDelegationCert::sign_offline(&mut wallet, header, None).map_err(text)?;
        senders.push(Sender {
            keys,
            account,
            session,
            cert,
            nonce: 0,
        });
    }
    std::fs::write(dir.join("genesis"), genesis).map_err(text)?;
    write_link_keys(&dir.join("keys"), NODES)?;

    // Four processes.
    let program = std::env::current_exe().map_err(text)?;
    let mut addresses = Vec::new();
    let mut outputs = Vec::new();
    for node in 0..NODES {
        let mut child = Command::new(&program)
            .args([
                "lanes",
                "node",
                "--bind",
                "127.0.0.1:0",
                "--peers",
                "-",
                "--node",
                &node.to_string(),
            ])
            .arg("--link-keys")
            .arg(dir.join(format!("keys/node{node}.keys")))
            .arg("--genesis")
            .arg(dir.join("genesis"))
            .arg("--data-dir")
            .arg(dir.join(format!("node{node}")))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(text)?;
        let mut output = BufReader::new(child.stdout.take().expect("piped")).lines();
        cluster.children.push(child);
        let line = output.next().ok_or("a node did not start")?.map_err(text)?;
        addresses.push(
            line.strip_prefix("listening on ")
                .ok_or("unexpected output from a node")?
                .to_owned(),
        );
        outputs.push(output);
    }
    for (child, output) in cluster.children.iter_mut().zip(&mut outputs) {
        let stdin = child.stdin.as_mut().expect("piped");
        writeln!(stdin, "{}", addresses.join(",")).map_err(text)?;
        output.next().ok_or("a node did not start")?.map_err(text)?;
    }
    let addresses: Vec<SocketAddr> = addresses.iter().map(|a| resolve(a)).collect::<Res<_>>()?;
    let connect = |node: usize| LaneClient::connect(addresses[node]).map_err(text);

    // Open the sessions and give every node its keys.
    let mut clients: Vec<LaneClient> = (0..NODES).map(connect).collect::<Res<_>>()?;
    for sender in &senders {
        let home = &mut clients[usize::from(sender.account) % NODES];
        home.open(0, sender.session, &sender.keys.commitments(), &sender.cert)
            .map_err(text)?;
        expect_applied(home.receive().map_err(text)?)?;
    }
    for sender in &senders {
        for (node, client) in clients.iter_mut().enumerate() {
            let deadline = Instant::now() + Duration::from_secs(5);
            loop {
                let lane = usize::from(sender.account) % NODES;
                client
                    .give_key(0, lane, sender.session, sender.keys.node_key(node))
                    .map_err(text)?;
                match expect_applied(client.receive().map_err(text)?) {
                    Ok(_) => break,
                    Err(e) if Instant::now() > deadline => return Err(e),
                    Err(_) => std::thread::sleep(Duration::from_millis(2)),
                }
            }
        }
    }

    // Sign everything before the clock starts, one list of requests for each lane.
    let runs = load.payments.div_ceil(load.run);
    let mut requests: Vec<Vec<Vec<u8>>> = vec![Vec::new(); NODES];
    std::thread::scope(|scope| {
        let mut lanes: Vec<Vec<(usize, Sender)>> = (0..NODES).map(|_| Vec::new()).collect();
        let total = senders.len();
        for (at, sender) in senders.drain(..).enumerate() {
            lanes[usize::from(sender.account) % NODES].push((at, sender));
        }
        for (mut senders, out) in lanes.into_iter().zip(&mut requests) {
            let load = &load;
            scope.spawn(move || {
                let mut random = 0x9E37_79B9_7F4A_7C15u64 ^ u64::from(senders[0].1.account);
                let mut request = Vec::with_capacity(MAX_BATCH_BYTES);
                let mut payments = Vec::with_capacity(load.run);
                for round in 0..runs.div_ceil(total) {
                    for (at, sender) in &mut senders {
                        if round * total + *at >= runs {
                            continue;
                        }
                        payments.clear();
                        payments.extend((0..load.run).map(|i| {
                            random ^= random << 13;
                            random ^= random >> 7;
                            random ^= random << 17;
                            let recipient = if load.all_accounts {
                                random as usize % ACCOUNTS
                            } else {
                                (*at + 1 + (i & 7)) % total
                            };
                            let amount = if load.small {
                                10
                            } else {
                                1 + (random >> 32) % 4_000_000
                            };
                            (recipient as u16, amount)
                        }));
                        let before = request.len();
                        sender
                            .keys
                            .sign_run(sender.nonce, 0, &payments, &mut request)
                            .expect("valid payments");
                        sender.nonce += load.run as u64;
                        if request.len() > load.request {
                            let last = request.split_off(before);
                            if !request.is_empty() {
                                out.push(std::mem::replace(
                                    &mut request,
                                    Vec::with_capacity(MAX_BATCH_BYTES),
                                ));
                            }
                            request.extend_from_slice(&last);
                        }
                    }
                }
                if !request.is_empty() {
                    out.push(request);
                }
            });
        }
    });
    let total = (runs * load.run) as u64;
    let bytes: usize = requests.iter().flatten().map(Vec::len).sum();

    let start_line = Barrier::new(NODES + 1);
    let mut monitors: Vec<LaneClient> = (0..NODES).map(connect).collect::<Res<_>>()?;
    let (elapsed, mut latencies) = std::thread::scope(|scope| -> Res<_> {
        let mut workers = Vec::new();
        for (mut client, requests) in clients.drain(..).zip(&requests) {
            let (start_line, load) = (&start_line, &load);
            workers.push(scope.spawn(move || -> Res<Vec<f64>> {
                let mut answers = client.try_clone().map_err(text)?;
                let open = Open {
                    sent: Mutex::default(),
                    answered: Condvar::new(),
                };
                let open = &open;
                std::thread::scope(|scope| {
                    let reader = scope.spawn(move || {
                        let mut times = Vec::with_capacity(requests.len());
                        let result = (0..requests.len()).try_for_each(|_| {
                            let reply = answers.receive().map_err(text)?;
                            let sent = open.sent.lock().unwrap().0.remove(&reply.id);
                            open.answered.notify_one();
                            times.extend(sent.map(|at| at.elapsed().as_secs_f64() * 1e3));
                            expect_applied(reply).map(drop)
                        });
                        open.sent.lock().unwrap().1 = true;
                        open.answered.notify_one();
                        result.map(|()| times)
                    });
                    start_line.wait();
                    for (id, request) in requests.iter().enumerate() {
                        let mut sent = open.sent.lock().unwrap();
                        while sent.0.len() >= load.in_flight && !sent.1 {
                            sent = open.answered.wait(sent).unwrap();
                        }
                        if sent.1 {
                            break;
                        }
                        sent.0.insert(id as u64, Instant::now());
                        drop(sent);
                        client.submit(id as u64, request).map_err(text)?;
                    }
                    reader.join().map_err(|_| "reader stopped".to_owned())?
                })
            }));
        }
        start_line.wait();
        let start = Instant::now();
        let mut latencies = Vec::new();
        for worker in workers {
            latencies.extend(worker.join().map_err(|_| "client stopped".to_owned())??);
        }
        // Finished only when all four nodes have applied everything.
        for monitor in &mut monitors {
            loop {
                monitor.status(0).map_err(text)?;
                let status = expect_applied(monitor.receive().map_err(text)?)?;
                if report_field(&status, "payments") == Some(&total.to_string()) {
                    break;
                }
                if start.elapsed() > Duration::from_secs(120) {
                    return Err(format!("a node did not finish: {status}"));
                }
                std::thread::sleep(Duration::from_micros(200));
            }
        }
        Ok((start.elapsed().as_secs_f64(), latencies))
    })?;

    let mut reports = Vec::new();
    for monitor in &mut monitors {
        monitor.report(0).map_err(text)?;
        reports.push(expect_applied(monitor.receive().map_err(text)?)?);
    }
    let same = reports.windows(2).all(|w| w[0] == w[1]);
    let conserved = reports
        .iter()
        .all(|r| report_field(r, "conserved") == Some("true"));
    latencies.sort_unstable_by(f64::total_cmp);
    let at = |share: f64| latencies[((latencies.len() - 1) as f64 * share) as usize];
    let batches: f64 = report_field(&reports[0], "batches")
        .and_then(|b| b.parse().ok())
        .unwrap_or(1.0);

    println!("Four node processes, one lane each, 3 of 4 votes on every batch");
    println!(
        "  Payments          : {total} from {} senders, {} signed together",
        load.senders, load.run
    );
    println!("  Bytes a payment   : {:.2}", bytes as f64 / total as f64);
    println!(
        "  Batches           : {batches} ({:.0} payments each)",
        total as f64 / batches
    );
    println!("  Logs on           : {}", detect_filesystem_type(&dir).0);
    println!("  Time on all nodes : {:.1} ms", elapsed * 1e3);
    println!(
        "  Payments a second : {:.1} million",
        total as f64 / elapsed / 1e6
    );
    println!(
        "  Time to final     : {:.2} ms middle, {:.2} ms for 99 of 100",
        at(0.5),
        at(0.99)
    );
    println!("  Same state        : {same}");
    println!("  Supply conserved  : {conserved}");
    if same && conserved {
        Ok(())
    } else {
        Err(format!("the nodes do not agree:\n{}", reports.join("\n")))
    }
}
