//! What clients can ask a node, and the client itself.

use super::*;

pub(super) const SUBMIT: u32 = 1;
pub(super) const OPEN: u32 = 2;
pub(super) const KEY: u32 = 3;
pub(super) const STATUS: u32 = 4;
pub(super) const REPORT: u32 = 5;
pub(super) const REQUEST_LEN: usize = 16;
pub(super) const KEY_REQUEST_LEN: usize = 40;

impl Shared {
    pub(super) fn serve_client(
        &self,
        mut stream: TcpStream,
        jobs: &SyncSender<Job>,
    ) -> Result<(), LaneError> {
        let (to, replies) = channel::<Reply>();
        let mut out = stream.try_clone()?;
        let closed = &AtomicBool::new(false);
        thread::scope(|scope| {
            scope.spawn(move || {
                loop {
                    let reply = match replies.recv_timeout(TICK) {
                        Ok(reply) => reply,
                        Err(RecvTimeoutError::Timeout)
                            if !closed.load(Ordering::Relaxed) && !self.stopped() =>
                        {
                            continue;
                        }
                        Err(_) => break,
                    };
                    let mut msg = Vec::with_capacity(REQUEST_LEN + reply.text.len());
                    msg.extend_from_slice(&reply.id.to_le_bytes());
                    msg.extend_from_slice(&(reply.status as u32).to_le_bytes());
                    msg.extend_from_slice(&(reply.text.len() as u32).to_le_bytes());
                    msg.extend_from_slice(reply.text.as_bytes());
                    if out.write_all(&msg).is_err() {
                        break;
                    }
                }
                let _ = out.shutdown(Shutdown::Both);
            });
            let result = self.serve_requests(&mut stream, jobs, &to);
            closed.store(true, Ordering::Relaxed);
            result
        })
    }

    pub(super) fn serve_requests(
        &self,
        stream: &mut TcpStream,
        jobs: &SyncSender<Job>,
        to: &Sender<Reply>,
    ) -> Result<(), LaneError> {
        loop {
            let mut request = [0u8; REQUEST_LEN];
            read_start(stream, &mut request, || self.stopped())?;
            let kind = u32::from_le_bytes(request[..4].try_into().expect("4 bytes"));
            let len = u32::from_le_bytes(request[4..8].try_into().expect("4 bytes")) as usize;
            let receipt = Receipt {
                id: u64::from_le_bytes(request[8..].try_into().expect("8 bytes")),
                to: to.clone(),
            };
            match kind {
                SUBMIT if len <= MAX_BATCH_BYTES => {
                    let mut bytes = self.pool.take();
                    match self.receive_runs(stream, &mut bytes, len)? {
                        Ok(runs) => self.queue(
                            jobs,
                            Job::Runs(Part {
                                bytes,
                                runs,
                                receipt: Some(receipt),
                            }),
                        )?,
                        Err(e) => receipt.send(ReplyStatus::Refused, e.to_string()),
                    }
                }
                OPEN if len <= MAX_OPENING_LEN => {
                    let mut opening = vec![0u8; len];
                    stream.read_exact(&mut opening)?;
                    self.queue(jobs, Job::Open(opening, receipt))?;
                }
                KEY if len == KEY_REQUEST_LEN => {
                    let mut body = [0u8; KEY_REQUEST_LEN];
                    stream.read_exact(&mut body)?;
                    match self.take_key(&body) {
                        Ok(()) => receipt.send(ReplyStatus::Applied, ""),
                        Err(e) => receipt.send(ReplyStatus::Refused, e.to_string()),
                    }
                    zeroize_slice(&mut body);
                }
                STATUS if len == 0 => receipt.send(
                    ReplyStatus::Applied,
                    format!("payments={}", self.payments()),
                ),
                REPORT if len == 0 => receipt.send(ReplyStatus::Applied, self.report()),
                _ => return Err(LaneError::Invalid("unknown request")),
            }
        }
    }

    pub(super) fn queue(&self, jobs: &SyncSender<Job>, job: Job) -> Result<(), LaneError> {
        jobs.send(job).map_err(|_| LaneError::Stopped)
    }

    /// Read signed runs and check the tags for this node. The outer error means the connection broke,
    /// the inner one that the runs were refused.
    pub(super) fn receive_runs(
        &self,
        stream: &mut TcpStream,
        bytes: &mut Buffer,
        len: usize,
    ) -> Result<Result<Vec<RunMeta>, LaneError>, LaneError> {
        let lane = &self.lanes[self.me];
        let mut runs = Vec::new();
        let (mut filled, mut scanned, mut refused) = (0, 0, None);
        while filled < len {
            let end = len.min(filled + PIECE);
            stream.read_exact(&mut bytes.space()[filled..end])?;
            filled = end;
            bytes.set_len(filled);
            if refused.is_some() {
                continue;
            }
            let first = runs.len();
            refused = scan_runs(bytes, &mut scanned, self.nodes(), &mut runs).err();
            if refused.is_none() {
                self.vouch(lane, bytes, &mut runs[first..]);
                if runs[first..].iter().any(|run| !run.vouched) {
                    refused = Some(LaneError::Invalid(
                        "wrong sender tag, or the session is not open here",
                    ));
                }
            }
        }
        Ok(match refused {
            Some(e) => Err(e),
            None if runs.is_empty() || scanned != len || runs.len() > MAX_BATCH_RUNS => {
                Err(LaneError::Invalid("request does not hold whole runs"))
            }
            None => Ok(runs),
        })
    }

    /// Store this node's key of a session: `lane | session | key`.
    pub(super) fn take_key(&self, body: &[u8; KEY_REQUEST_LEN]) -> Result<(), LaneError> {
        let lane = u32::from_le_bytes(body[..4].try_into().expect("4 bytes"));
        let session = u32::from_le_bytes(body[4..8].try_into().expect("4 bytes"));
        let key: [u8; 32] = *body.last_chunk().expect("request holds a key");
        let lane = self
            .lanes
            .get(lane as usize)
            .ok_or(LaneError::Invalid("no such lane"))?;
        let commitment = key_commitment(&key);
        match lock(&lane.keys).get(&session) {
            None => return Err(LaneError::Invalid("session is not open here yet")),
            Some(slot) if slot.commitment != commitment => {
                return Err(LaneError::Invalid(
                    "not the key of this node in this session",
                ));
            }
            Some(slot) if slot.key.is_some() => return Ok(()),
            Some(_) => {}
        }
        // The key must survive a restart before the client starts to rely on it.
        let mut record = [0u8; KEY_REQUEST_LEN + 16];
        record[..KEY_REQUEST_LEN].copy_from_slice(body);
        let check = KEY_RECORD.hash(body);
        record[KEY_REQUEST_LEN..].copy_from_slice(&check[..16]);
        {
            let mut file = lock(&self.key_log);
            file.write_all(&record)?;
            file.sync_data()?;
        }
        zeroize_slice(&mut record);
        if let Some(slot) = lock(&lane.keys).get_mut(&session) {
            slot.key = Some(key);
        }
        Ok(())
    }

    pub(super) fn payments(&self) -> u64 {
        self.lanes
            .iter()
            .map(|lane| lock(&lane.book).payments)
            .sum()
    }

    pub(super) fn status(&self) -> LaneStatus {
        let now = self.started.elapsed().as_millis() as u64;
        let online = self.heard.iter().enumerate().map(|(node, heard)| {
            let heard = heard.load(Ordering::Relaxed);
            node == self.me || heard != 0 && now.saturating_sub(heard) < ONLINE.as_millis() as u64
        });
        let books = self.books();
        let lanes = books.iter().map(|book| LaneCounts {
            batches: book.next,
            payments: book.payments,
            held_runs: book.held.values().map(|held| held.runs.len() as u64).sum(),
            sessions: book.sessions.len() as u64,
            fees_burned: book.fees_burned,
            fees_to_nodes: book.fees_to_nodes,
        });
        LaneStatus {
            online: online.collect(),
            lanes: lanes.collect(),
            supply: self.ledger.supply(),
        }
    }

    /// All books at once, for a consistent view. Everything else locks one book at a time.
    pub(super) fn books(&self) -> Vec<MutexGuard<'_, Book>> {
        self.lanes.iter().map(|lane| lock(&lane.book)).collect()
    }

    pub(super) fn report(&self) -> String {
        let digest = self.state_digest();
        let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
        let batches: u64 = self.books().iter().map(|book| book.next).sum();
        format!(
            "payments={} batches={batches} supply={} conserved={} state={hex}",
            self.payments(),
            self.ledger.supply(),
            self.supply_is_conserved(),
        )
    }

    pub(super) fn supply_is_conserved(&self) -> bool {
        let books = self.books();
        let balances = (0..ACCOUNTS).map(|account| self.ledger.balance(account as u16));
        let mut total: u128 = books
            .iter()
            .map(|b| u128::from(b.fees_burned) + u128::from(b.fees_to_nodes))
            .sum();
        for balance in balances {
            let Ok(balance) = u128::try_from(balance) else {
                return false;
            };
            total += balance;
        }
        total == u128::from(self.ledger.supply())
    }

    pub(super) fn state_digest(&self) -> Digest {
        let books = self.books();
        let mut msg = self.genesis_digest.to_vec();
        for book in &books {
            for number in [
                book.next,
                book.payments,
                book.fees_burned,
                book.fees_to_nodes,
            ] {
                msg.extend_from_slice(&number.to_le_bytes());
            }
            msg.extend_from_slice(&book.head);
            let sessions: BTreeMap<_, _> = book.sessions.iter().collect();
            msg.extend_from_slice(&(sessions.len() as u64).to_le_bytes());
            for (id, (nonce, spent)) in sessions {
                msg.extend_from_slice(&id.to_le_bytes());
                msg.extend_from_slice(&nonce.to_le_bytes());
                msg.extend_from_slice(&spent.to_le_bytes());
            }
            msg.extend_from_slice(&(book.held.len() as u64).to_le_bytes());
            for (seq, held) in &book.held {
                msg.extend_from_slice(&seq.to_le_bytes());
                msg.extend_from_slice(&(held.runs.len() as u64).to_le_bytes());
                msg.extend(held.runs.keys().flat_map(|run| run.to_le_bytes()));
            }
        }
        for account in 0..ACCOUNTS {
            let balance = self.ledger.balance(account as u16);
            if balance != 0 {
                msg.extend_from_slice(&(account as u16).to_le_bytes());
                msg.extend_from_slice(&balance.to_le_bytes());
            }
        }
        STATE.hash(&msg)
    }
}

/// Connection of a client to one node.
pub struct LaneClient {
    stream: TcpStream,
}

impl LaneClient {
    pub fn connect(address: SocketAddr) -> Result<Self, LaneError> {
        let mut stream = TcpStream::connect_timeout(&address, Duration::from_secs(2))?;
        stream.set_nodelay(true)?;
        stream.write_all(&Hello::client())?;
        Ok(Self { stream })
    }

    /// A second handle, so that one thread can send while another reads the answers.
    pub fn try_clone(&self) -> Result<Self, LaneError> {
        Ok(Self {
            stream: self.stream.try_clone()?,
        })
    }

    pub(super) fn request(&mut self, kind: u32, id: u64, body: &[u8]) -> Result<(), LaneError> {
        let mut head = [0u8; REQUEST_LEN];
        head[..4].copy_from_slice(&kind.to_le_bytes());
        head[4..8].copy_from_slice(&(body.len() as u32).to_le_bytes());
        head[8..].copy_from_slice(&id.to_le_bytes());
        write_all_parts(&mut self.stream, &[&head, body])?;
        Ok(())
    }

    /// Send signed runs to the node that leads the sender's lane.
    pub fn submit(&mut self, id: u64, runs: &[u8]) -> Result<(), LaneError> {
        self.request(SUBMIT, id, runs)
    }

    /// Open a session. `commitments` and `cert` must match, see [`session_key_root`].
    pub fn open(
        &mut self,
        id: u64,
        session_id: u32,
        commitments: &[[u8; 32]],
        cert: &SessionDelegationCert,
    ) -> Result<(), LaneError> {
        let mut body = session_id.to_le_bytes().to_vec();
        body.extend_from_slice(commitments.as_flattened());
        body.extend_from_slice(&cert.to_bytes());
        self.request(OPEN, id, &body)
    }

    /// Give this node its key of an open session.
    pub fn give_key(
        &mut self,
        id: u64,
        lane: usize,
        session_id: u32,
        key: &[u8; 32],
    ) -> Result<(), LaneError> {
        let mut body = [0u8; KEY_REQUEST_LEN];
        body[..4].copy_from_slice(&(lane as u32).to_le_bytes());
        body[4..8].copy_from_slice(&session_id.to_le_bytes());
        body[8..].copy_from_slice(key);
        let sent = self.request(KEY, id, &body);
        zeroize_slice(&mut body);
        sent
    }

    /// Ask how many payments the node has applied.
    pub fn status(&mut self, id: u64) -> Result<(), LaneError> {
        self.request(STATUS, id, &[])
    }

    /// Ask for the state digest and the supply check as well.
    pub fn report(&mut self, id: u64) -> Result<(), LaneError> {
        self.request(REPORT, id, &[])
    }

    /// Wait for the next answer.
    pub fn receive(&mut self) -> Result<Reply, LaneError> {
        let mut head = [0u8; REQUEST_LEN];
        self.stream.read_exact(&mut head)?;
        let len = u32::from_le_bytes(head[12..].try_into().expect("4 bytes")) as usize;
        let status = match u32::from_le_bytes(head[8..12].try_into().expect("4 bytes")) {
            0 => ReplyStatus::Applied,
            1 => ReplyStatus::Refused,
            2 => ReplyStatus::Held,
            _ => return Err(LaneError::Invalid("unknown answer")),
        };
        if len > 4096 {
            return Err(LaneError::Invalid("answer is too long"));
        }
        let mut text = vec![0u8; len];
        self.stream.read_exact(&mut text)?;
        Ok(Reply {
            id: u64::from_le_bytes(head[..8].try_into().expect("8 bytes")),
            status,
            text: String::from_utf8_lossy(&text).into_owned(),
        })
    }
}
