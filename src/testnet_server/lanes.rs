//! The payment lane that a test node runs, and what the node shows of it.
//!
//! The engine is in [`crate::payment_lanes`]. It has its own port, because clients send session keys
//! over it without encryption. The public web port only shows numbers.

use super::*;
use crate::payment_lanes::cli::{read_genesis, read_link_keys, read_nodes, resolve, today};
use crate::payment_lanes::{LaneConfig, LaneNode, LaneStatus};

/// How often the numbers for the web page and monitoring are read.
const WATCH: Duration = Duration::from_millis(250);

/// Settings of a node's payment lane, as given on the command line.
pub struct LaneSettings {
    /// Private address for the other nodes and for clients.
    pub bind: String,
    /// The lane addresses of all nodes, in the order of their IDs, separated by commas.
    pub peers: String,
    /// This node's file from `lanes keygen`.
    pub link_keys: PathBuf,
    /// Accounts with coins from the start. Without it there are no coins to pay with.
    pub genesis: Option<PathBuf>,
}

/// A running lane with its latest numbers.
#[derive(Clone)]
pub struct LaneView {
    node: Arc<LaneNode>,
    id: usize,
    status: LaneStatus,
    digest: [u8; 32],
    /// Why the lane no longer takes part.
    stopped: Option<String>,
}

impl LaneView {
    fn new(node: Arc<LaneNode>, id: usize) -> Self {
        Self {
            status: node.status(),
            digest: node.state_digest(),
            node,
            id,
            stopped: None,
        }
    }

    /// Payments that this node has applied.
    pub fn payments(&self) -> u64 {
        self.status.lanes.iter().map(|lane| lane.payments).sum()
    }

    fn total(&self, of: impl Fn(&crate::payment_lanes::LaneCounts) -> u64) -> u64 {
        self.status.lanes.iter().map(of).sum()
    }

    pub(super) fn json(&self) -> String {
        let list = |items: Vec<String>| format!("[{}]", items.join(","));
        let online = self.status.online.iter().map(bool::to_string).collect();
        let lanes = self.status.lanes.iter().map(|lane| {
            format!(
                "{{\"batches\":{},\"payments\":{},\"held_runs\":{}}}",
                lane.batches, lane.payments, lane.held_runs
            )
        });
        let stopped = self.stopped.as_ref();
        format!(
            concat!(
                "{{\"running\":{},\"stopped\":{},\"node\":{},\"online\":{},",
                "\"batches\":{},\"payments\":{},\"sessions\":{},\"supply_vern\":{},",
                "\"fees_burned_vern\":{},\"fees_to_nodes_vern\":{},",
                "\"state_digest\":\"{}\",\"lanes\":{}}}"
            ),
            stopped.is_none(),
            stopped.map_or_else(|| "null".into(), |why| format!("\"{}\"", json_escape(why))),
            self.id,
            list(online),
            self.total(|lane| lane.batches),
            self.payments(),
            self.total(|lane| lane.sessions),
            self.status.supply,
            self.total(|lane| lane.fees_burned),
            self.total(|lane| lane.fees_to_nodes),
            hex_encode(&self.digest),
            list(lanes.collect()),
        )
    }

    pub(super) fn metrics(&self) -> String {
        let online = self.status.online.iter().filter(|&&online| online).count() as u64;
        let mut out = String::new();
        for (name, kind, help, value) in [
            (
                "running",
                "gauge",
                "1 if this node takes part in the payment lanes, else 0.",
                u64::from(self.stopped.is_none()),
            ),
            (
                "nodes_online",
                "gauge",
                "Lane nodes this node hears from, including itself.",
                online,
            ),
            (
                "batches",
                "counter",
                "Batches the nodes agreed on.",
                self.total(|lane| lane.batches),
            ),
            (
                "payments",
                "counter",
                "Payments the nodes agreed on.",
                self.payments(),
            ),
            (
                "held_runs",
                "gauge",
                "Runs that too few nodes could confirm.",
                self.total(|lane| lane.held_runs),
            ),
        ] {
            out += &format!(
                "# HELP vernam_lane_{name} {help}\n# TYPE vernam_lane_{name} {kind}\nvernam_lane_{name} {value}\n"
            );
        }
        out
    }

    /// Waits for the lanes, so call it without holding the state lock.
    pub(super) fn account_json(&self, account: u16) -> String {
        format!(
            "{{\"account\":{account},\"lane\":{},\"balance_vern\":{}}}",
            usize::from(account) % self.status.lanes.len(),
            self.node.balance(account)
        )
    }
}

/// Keeps the numbers fresh. Dropping it stops the lane.
pub(super) struct LaneWatch {
    stop: Arc<AtomicBool>,
    thread: Option<thread::JoinHandle<()>>,
}

impl Drop for LaneWatch {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Release);
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

/// The old payment path kept its payments in `waves.wal`, and they are not carried over. A node that
/// has some must not start as if they never happened.
pub(super) fn refuse_old_payments(data_dir: &Path) -> Result<(), String> {
    let old = data_dir.join("waves.wal");
    if std::fs::metadata(&old).is_ok_and(|file| file.len() > 0) {
        return Err(format!(
            "{} holds payments of the old payment path, which this version no longer reads. \
             Move the file away to start without them.",
            old.display()
        ));
    }
    Ok(())
}

/// Clients send session keys to the lane port without encryption, so it must not be public.
fn is_private(ip: IpAddr) -> bool {
    match ip {
        IpAddr::V4(ip) => {
            let shared = ip.octets()[0] == 100 && ip.octets()[1] & 0xC0 == 64;
            ip.is_loopback() || ip.is_private() || ip.is_link_local() || shared
        }
        IpAddr::V6(ip) => ip.is_loopback() || ip.is_unique_local() || ip.is_unicast_link_local(),
    }
}

fn lock(state: &Mutex<TestnetState>) -> std::sync::MutexGuard<'_, TestnetState> {
    state.lock().unwrap_or_else(|e| e.into_inner())
}

impl TestnetServer {
    /// Start the payment lane of this node. Set the node's ID first. `on_failure` runs if the lane
    /// stops by itself, for example because the disk is full.
    pub fn start_lanes(
        &self,
        settings: &LaneSettings,
        on_failure: impl FnOnce(&str) + Send + 'static,
    ) -> Result<(), String> {
        let (chain_id, id, data_dir) = {
            let guard = lock(&self.state);
            let id = usize::try_from(guard.validator_id).unwrap_or(usize::MAX);
            (guard.chain_id, id, guard.config.data_dir.clone())
        };
        let data_dir = data_dir
            .ok_or("payment lanes need --data-dir")?
            .join("lanes");
        let bind = resolve(&settings.bind)?;
        if !is_private(bind.ip()) {
            return Err(format!(
                "{bind} is not a private address. Clients send session keys to this port without \
                 encryption, so put it on a private network such as WireGuard."
            ));
        }
        let peers = read_nodes(&settings.peers)?;
        let config = LaneConfig {
            chain_id,
            node: id,
            link_secrets: read_link_keys(&settings.link_keys)?,
            data_dir,
            genesis: settings
                .genesis
                .as_deref()
                .map_or(Ok(Vec::new()), read_genesis)?,
            epoch: today(),
        };
        let listener = TcpListener::bind(bind).map_err(|e| format!("{bind}: {e}"))?;
        let node = LaneNode::start(config, listener, peers).map_err(|e| e.to_string())?;
        let node = Arc::new(node);
        lock(&self.state).lanes = Some(LaneView::new(Arc::clone(&node), id));

        let stop = Arc::new(AtomicBool::new(false));
        let (state, stopping) = (Arc::clone(&self.state), Arc::clone(&stop));
        let thread = thread::Builder::new()
            .name("lane-watch".into())
            .spawn(move || {
                watch(&state, &node, &stopping, on_failure);
                // Dropping the last handle waits for the lane's threads, so not under the lock.
                let view = lock(&state).lanes.take();
                drop(view);
            })
            .map_err(|e| format!("cannot start a thread: {e}"))?;
        *self.lane_watch.lock().unwrap_or_else(|e| e.into_inner()) = Some(LaneWatch {
            stop,
            thread: Some(thread),
        });
        Ok(())
    }
}

/// Refresh the numbers, and stop the lane when the whole node is frozen for safety.
fn watch(
    state: &Mutex<TestnetState>,
    node: &LaneNode,
    stopping: &AtomicBool,
    on_failure: impl FnOnce(&str),
) {
    let mut last = None;
    let mut stopped: Option<String> = None;
    let mut on_failure = Some(on_failure);
    while !stopping.load(Ordering::Acquire) {
        thread::sleep(WATCH);
        if stopped.is_some() {
            continue;
        }
        node.set_epoch(today());
        let status = node.status();
        let failure = node.failure();
        // The digest reads every account, so it is only worth it after a change.
        let digest = (last.as_ref() != Some(&status.lanes)).then(|| node.state_digest());
        let mut guard = lock(state);
        if guard.is_safety_or_kernel_frozen() {
            node.stop();
            stopped = Some("paused for safety".into());
        } else {
            stopped.clone_from(&failure);
        }
        if let Some(why) = &stopped {
            guard.push_event(format!("LANES STOPPED: {why}"));
        }
        if let Some(view) = &mut guard.lanes {
            last = Some(status.lanes.clone());
            view.status = status;
            view.digest = digest.unwrap_or(view.digest);
            view.stopped.clone_from(&stopped);
        }
        drop(guard);
        if let Some(why) = &failure
            && let Some(report) = on_failure.take()
        {
            report(why);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::payment_lanes::new_link_secrets;

    #[test]
    fn a_frozen_node_stops_its_lane_and_the_others_notice() {
        let mut salt = [0u8; 8];
        crate::field::fill_os_random(&mut salt);
        let dir = std::env::temp_dir().join(format!("vernam_lane_freeze_{}", hex_encode(&salt)));
        std::fs::create_dir_all(&dir).unwrap();
        let ports: Vec<SocketAddr> = (0..4)
            .map(|_| TcpListener::bind("127.0.0.1:0").unwrap())
            .collect::<Vec<_>>()
            .iter()
            .map(|listener| listener.local_addr().unwrap())
            .collect();
        let peers = ports
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let servers: Vec<TestnetServer> = new_link_secrets(4)
            .iter()
            .enumerate()
            .map(|(id, secrets)| {
                let keys = dir.join(format!("node{id}.keys"));
                let lines: String = secrets.iter().map(|s| hex_encode(s) + "\n").collect();
                std::fs::write(&keys, lines).unwrap();
                let server = TestnetServer::bind(TestnetConfig {
                    bind_addr: "127.0.0.1:0".into(),
                    data_dir: Some(dir.join(format!("node{id}"))),
                    ..TestnetConfig::default()
                })
                .unwrap();
                lock(&server.state).validator_id = id as u64;
                let settings = LaneSettings {
                    bind: ports[id].to_string(),
                    peers: peers.clone(),
                    link_keys: keys,
                    genesis: None,
                };
                server
                    .start_lanes(&settings, |why| panic!("{why}"))
                    .unwrap();
                server
            })
            .collect();
        let view = |id: usize| lock(&servers[id].state).lanes.clone().unwrap();
        let wait = |what: &str, done: &dyn Fn() -> bool| {
            let deadline = Instant::now() + Duration::from_secs(20);
            while !done() {
                assert!(Instant::now() < deadline, "waited too long for {what}");
                thread::sleep(Duration::from_millis(20));
            }
        };
        wait("all nodes", &|| {
            (0..4).all(|id| view(id).status.online == [true; 4])
        });

        lock(&servers[2].state)
            .finality_guard
            .restore_safety_freeze([0u64], Some("test".into()), true);
        wait("the freeze", &|| view(2).stopped.is_some());
        assert!(
            view(2)
                .json()
                .starts_with("{\"running\":false,\"stopped\":\"paused for safety\"")
        );
        assert!(view(2).metrics().contains("vernam_lane_running 0\n"));
        let others = [true, true, false, true];
        wait("the others", &|| {
            [0, 1, 3].iter().all(|&id| view(id).status.online == others)
        });
        assert!([0, 1, 3].iter().all(|&id| view(id).stopped.is_none()));
        drop(servers);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn only_private_addresses_may_take_session_keys() {
        for (ip, private) in [
            ("127.0.0.1", true),
            ("10.249.91.2", true),
            ("172.31.0.1", true),
            ("192.168.1.1", true),
            ("100.64.0.1", true),
            ("100.128.0.1", false),
            ("0.0.0.0", false),
            ("203.0.113.7", false),
            ("::1", true),
            ("fd00::1", true),
            ("::", false),
            ("2001:db8::1", false),
        ] {
            assert_eq!(is_private(ip.parse().unwrap()), private, "{ip}");
        }
    }
}
