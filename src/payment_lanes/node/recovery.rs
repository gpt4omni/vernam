//! Rebuilds the state of a node from its files.

use super::*;

/// Requests that may wait for the proposer. More make the clients wait.
pub(super) const JOB_QUEUE: usize = 4;

impl Shared {
    pub(super) fn recover(
        config: LaneConfig,
        quorum: Quorum,
        peers: Vec<SocketAddr>,
    ) -> Result<(Self, SyncSender<Job>, Receiver<Job>), LaneError> {
        let nodes = quorum.nodes();
        let dir: &Path = &config.data_dir;
        create_private_dir(dir)?;
        let mut genesis = config.genesis.clone();
        genesis.sort_unstable_by_key(|g| g.account);
        if genesis.windows(2).any(|w| w[0].account == w[1].account) {
            return Err(LaneError::Invalid(
                "an account appears twice in the genesis list",
            ));
        }
        let mut ledger = Ledger::new(nodes);
        let mut listed = Vec::new();
        listed.extend_from_slice(&config.chain_id.to_le_bytes());
        listed.extend_from_slice(&(nodes as u64).to_le_bytes());
        for g in &genesis {
            if !ledger.fund(g.account, g.amount, MAX_SUPPLY) {
                return Err(LaneError::Invalid(
                    "genesis list is above the largest supply",
                ));
            }
            listed.extend_from_slice(&g.account.to_le_bytes());
            listed.extend_from_slice(g.owner.as_bytes());
            listed.extend_from_slice(&g.amount.to_le_bytes());
        }
        let genesis_digest = GENESIS.hash(&listed);

        let mut lanes = Vec::with_capacity(nodes);
        let mut notes = Vec::with_capacity(nodes);
        for id in 0..nodes {
            // The first batch of every lane names the genesis list, so nodes with different lists
            // cannot agree on anything.
            let mut first = genesis_digest;
            first[0] ^= id as u8;
            let (ordered, records) = OrderedLog::open(&dir.join(format!("lane{id}.ordered")))?;
            notes.push(records);
            lanes.push(Lane {
                id,
                log: BatchLog::open(&dir.join(format!("lane{id}.log")))?,
                stage: Mutex::new(Stage::new(&genesis, id, nodes, first)),
                book: Mutex::new(Book {
                    next: 0,
                    head: first,
                    epoch: 0,
                    slots: BTreeMap::new(),
                    held: BTreeMap::new(),
                    history: Vec::new(),
                    sessions: Sessions::with_hasher(IdHash::new()),
                    payments: 0,
                    fees_burned: 0,
                    fees_to_nodes: 0,
                    notes: ordered,
                }),
                moved: Condvar::new(),
                keys: Mutex::new(Sessions::with_hasher(IdHash::new())),
                held_runs: Mutex::new(HashMap::new()),
                incoming: Mutex::new(None),
                repairing: AtomicBool::new(false),
            });
        }
        let (key_log, stored_keys) = open_key_log(&dir.join("sessions.keys"))?;
        std::fs::File::open(dir)?.sync_all()?;
        let (jobs, inbox) = sync_channel(JOB_QUEUE);
        let shared = Self {
            chain_id: config.chain_id,
            me: config.node,
            quorum,
            secrets: config.link_secrets,
            peers,
            genesis_digest,
            ledger,
            lanes,
            outboxes: (0..nodes)
                .map(|_| Outbox {
                    waiting: Mutex::new(Vec::new()),
                    ready: Condvar::new(),
                })
                .collect(),
            pool: Arc::new(Pool::default()),
            epoch: AtomicU64::new(config.epoch),
            stop: AtomicBool::new(false),
            failure: Mutex::new(None),
            streams: Mutex::new(HashMap::new()),
            next_stream: AtomicU64::new(0),
            progress: Mutex::new(vec![Vec::new(); nodes]),
            started: Instant::now(),
            heard: (0..nodes).map(|_| AtomicU64::new(0)).collect(),
            credited: (Mutex::new(()), Condvar::new()),
            key_log: Mutex::new(key_log),
        };
        shared.replay(&notes, &stored_keys)?;
        Ok((shared, jobs, inbox))
    }

    /// Rebuild the state from the logs: first the batches known to be ordered, then the ones this
    /// node voted for without learning the outcome.
    pub(super) fn replay(
        &self,
        notes: &[Vec<OrderedRecord>],
        stored_keys: &HashMap<(u32, u32), [u8; 32]>,
    ) -> Result<(), LaneError> {
        for lane in &self.lanes {
            let mut head = lock(&lane.stage).head;
            lane.log
                .recover(|wire, digest| match self.parse_stored(wire) {
                    Ok(batch)
                        if batch.digest == *digest
                            && batch.header.previous == head
                            && batch.header.lane as usize == lane.id =>
                    {
                        head = *digest;
                        true
                    }
                    _ => false,
                })?;
        }
        // A batch may spend money that arrived through another lane, so the lanes take turns.
        let mut at = vec![0usize; self.nodes()];
        loop {
            let before = at.clone();
            for (lane, notes) in self.lanes.iter().zip(notes) {
                while let Some(note) = notes.get(at[lane.id]) {
                    match self.replay_one(lane, at[lane.id] as u64, Some(note), stored_keys) {
                        Ok(()) => at[lane.id] += 1,
                        Err(LaneError::Funds) => break,
                        Err(e) => return Err(e),
                    }
                }
            }
            if at.iter().zip(notes).all(|(&at, notes)| at == notes.len()) {
                break;
            }
            if at == before {
                // The notes are not synced, so a power loss can keep a later one and lose an earlier
                // one it depends on. Forget the rest. The other nodes know what was ordered.
                for ((lane, notes), &at) in self.lanes.iter().zip(notes).zip(&at) {
                    lock(&lane.book).notes.rewrite(&notes[..at])?;
                }
                break;
            }
        }
        for lane in &self.lanes {
            for seq in at[lane.id] as u64..lane.log.next_seq() {
                self.replay_one(lane, seq, None, stored_keys)?;
            }
        }
        Ok(())
    }

    pub(super) fn replay_one(
        &self,
        lane: &Lane,
        seq: u64,
        note: Option<&OrderedRecord>,
        stored_keys: &HashMap<(u32, u32), [u8; 32]>,
    ) -> Result<(), LaneError> {
        const DAMAGED: LaneError = LaneError::Invalid("the log is missing an ordered batch");
        let wire = lane.log.read(seq)?.ok_or(DAMAGED)?;
        let mut batch = self.parse_stored(&wire)?;
        if note.is_some_and(|note| note.seq != seq || note.digest != batch.digest) {
            return Err(DAMAGED);
        }
        let mut stage = lock(&lane.stage);
        let epoch = batch.header.epoch;
        self.take_openings(lane, &mut stage, seq, epoch, &batch.openings)?;
        for (id, slot) in lock(&lane.keys)
            .iter_mut()
            .filter(|(_, slot)| slot.key.is_none())
        {
            let key = stored_keys.get(&(lane.id as u32, *id));
            slot.key = key
                .copied()
                .filter(|key| key_commitment(key) == slot.commitment);
        }
        // Money that the node already saw before it stopped may have come from a batch whose note was
        // lost, so batches without a note are not checked against the balance again.
        let funds = note.is_some().then_some(&self.ledger);
        let mut undo = Vec::new();
        for part in &mut batch.parts {
            self.vouch(lane, &part.bytes, &mut part.runs);
            for run in &mut part.runs {
                match stage.take_run(run, self.chain_id, epoch, funds, &self.ledger) {
                    Ok(change) => undo.push(change),
                    Err(e) => {
                        self.take_back_batch(&mut stage, seq, undo);
                        return Err(e);
                    }
                }
            }
        }
        (stage.head, stage.epoch) = (batch.digest, epoch);
        let mut tally = Tally::new(self.quorum, self.me);
        let mut book = lock(&lane.book);
        let digest = batch.digest;
        match note {
            Some(note) => {
                tally.ready(
                    self.me,
                    Vote {
                        digest,
                        except: note.held.clone(),
                    },
                );
                let slot = Slot::new(tally, Some(Arc::new(batch)));
                self.apply(
                    lane,
                    &mut book,
                    slot,
                    note.held.iter().copied().collect(),
                    false,
                )?;
            }
            None => {
                tally.echo(
                    self.me,
                    Vote {
                        digest,
                        except: batch.not_vouched(),
                    },
                );
                book.slots
                    .insert(seq, Slot::new(tally, Some(Arc::new(batch))));
            }
        }
        Ok(())
    }

    /// Decode a batch from the log and compute its digest.
    pub(super) fn parse_stored(&self, wire: &[u8]) -> Result<Batch, LaneError> {
        const SHORT: LaneError = LaneError::Invalid("stored batch is too short");
        let (header, payload) = wire.split_first_chunk::<BATCH_HEADER_LEN>().ok_or(SHORT)?;
        let header = BatchHeader::parse(header)?;
        if payload.len() != header.payload_len() {
            return Err(SHORT);
        }
        let (openings, runs_bytes) = payload.split_at(header.openings_len as usize);
        let mut bytes = self.pool.take();
        bytes.space()[..runs_bytes.len()].copy_from_slice(runs_bytes);
        bytes.set_len(runs_bytes.len());
        let mut hasher = BatchHasher::new(&header, openings, self.nodes());
        let (mut runs, mut scanned) = (Vec::new(), 0);
        scan_runs(&bytes, &mut scanned, self.nodes(), &mut runs)?;
        for run in &runs {
            hasher.run(&run.digest, run.tags(&bytes, self.nodes()));
        }
        if scanned != bytes.len() || runs.len() != header.runs as usize {
            return Err(SHORT);
        }
        Ok(Batch {
            header,
            digest: hasher.finish(),
            openings: openings.to_vec(),
            parts: vec![Part {
                bytes,
                runs,
                receipt: None,
            }],
            receipts: Vec::new(),
        })
    }
}

/// Open the file with this node's session keys: `lane | session | key | check`.
#[allow(clippy::type_complexity)]
pub(super) fn open_key_log(
    path: &Path,
) -> Result<(std::fs::File, HashMap<(u32, u32), [u8; 32]>), LaneError> {
    let mut file = open_private(path)?;
    let mut raw = Vec::new();
    file.read_to_end(&mut raw)?;
    let mut keys = HashMap::new();
    let mut good = 0;
    for record in raw.as_chunks::<{ KEY_REQUEST_LEN + 16 }>().0 {
        let (body, check) = record.split_at(KEY_REQUEST_LEN);
        if KEY_RECORD.hash(body)[..16] != *check {
            break;
        }
        let lane = u32::from_le_bytes(body[..4].try_into().expect("4 bytes"));
        let session = u32::from_le_bytes(body[4..8].try_into().expect("4 bytes"));
        keys.insert(
            (lane, session),
            *body.last_chunk().expect("record holds a key"),
        );
        good += record.len() as u64;
    }
    zeroize_slice(&mut raw);
    file.set_len(good)?;
    std::io::Seek::seek(&mut file, std::io::SeekFrom::End(0))?;
    Ok((file, keys))
}
