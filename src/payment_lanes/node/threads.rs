//! Everything that runs all the time: connections, proposing, and repair.

use super::*;

impl Shared {
    pub(super) fn halt(&self) {
        self.stop.store(true, Ordering::Relaxed);
        for stream in lock(&self.streams).values() {
            let _ = stream.shutdown(Shutdown::Both);
        }
        for lane in &self.lanes {
            drop(lock(&lane.book));
            lane.moved.notify_all();
        }
        for outbox in &self.outboxes {
            drop(lock(&outbox.waiting));
            outbox.ready.notify_all();
        }
        self.credited.1.notify_all();
    }

    /// Stop the node because it can no longer keep its promises.
    pub(super) fn fail(&self, why: &str) {
        lock(&self.failure).get_or_insert_with(|| why.to_owned());
        self.stop.store(true, Ordering::Relaxed);
        for stream in lock(&self.streams).values() {
            let _ = stream.shutdown(Shutdown::Both);
        }
    }

    /// Keep a handle to `stream` while `run` uses it, so that stopping the node can close it.
    pub(super) fn with_stream<T>(&self, stream: &TcpStream, run: impl FnOnce() -> T) -> Option<T> {
        let id = self.next_stream.fetch_add(1, Ordering::Relaxed);
        lock(&self.streams).insert(id, stream.try_clone().ok()?);
        let out = (!self.stopped()).then(run);
        lock(&self.streams).remove(&id);
        out
    }

    pub(super) fn pause(&self, time: Duration) {
        let outbox = &self.outboxes[self.me];
        let guard = lock(&outbox.waiting);
        if !self.stopped() {
            drop(outbox.ready.wait_timeout(guard, time));
        }
    }

    pub(super) fn accept_loop(self: &Arc<Self>, listener: &TcpListener, jobs: &SyncSender<Job>) {
        let mut threads: Vec<JoinHandle<()>> = Vec::new();
        for stream in listener.incoming() {
            if self.stopped() {
                break;
            }
            let Ok(stream) = stream else {
                self.pause(Duration::from_millis(10));
                continue;
            };
            threads.retain(|thread| !thread.is_finished());
            let (shared, jobs) = (Arc::clone(self), jobs.clone());
            let serve = move || {
                // A connection that breaks the rules is closed. The other side may try again.
                let _ = shared.with_stream(&stream, || shared.serve(&stream, &jobs));
                let _ = stream.shutdown(Shutdown::Both);
            };
            if let Ok(thread) = thread::Builder::new()
                .name(format!("lane{}-in", self.me))
                .spawn(serve)
            {
                threads.push(thread);
            }
        }
        for thread in threads {
            let _ = thread.join();
        }
    }

    pub(super) fn serve(
        self: &Arc<Self>,
        stream: &TcpStream,
        jobs: &SyncSender<Job>,
    ) -> Result<(), LaneError> {
        let mut stream = stream.try_clone()?;
        let hello = Hello::read(&mut stream)?;
        if hello.role == Role::Client {
            return self.serve_client(stream, jobs);
        }
        if hello.to != self.me || hello.from == self.me || hello.from >= self.nodes() {
            return Err(LaneError::Invalid("connection is for another node"));
        }
        let lane = &self.lanes[hello.from];
        let mut handle = None;
        if hello.role == Role::Batches {
            handle = Some(stream.try_clone()?);
        }
        let info = lane.log.next_seq();
        let peer = accept(
            stream,
            &hello,
            &self.secrets[hello.from],
            self.chain_id,
            info,
        )?;
        match hello.role {
            Role::Batches => {
                // Only now is it certain who is calling, so only now may it replace the old connection.
                if let Some(old) = std::mem::replace(&mut *lock(&lane.incoming), handle) {
                    let _ = old.shutdown(Shutdown::Both);
                }
                self.take_batches(lane, peer)
            }
            Role::Votes => self.take_votes(hello.from, peer),
            Role::Fetch => self.give_batches(peer),
            Role::Client => unreachable!("handled above"),
        }
    }

    /// Receive the batches of another node's lane.
    pub(super) fn take_batches(&self, lane: &Lane, peer: Peer) -> Result<(), LaneError> {
        let Peer {
            mut stream,
            mut receive,
            ..
        } = peer;
        let mut header = [0u8; BATCH_HEADER_LEN];
        loop {
            read_start(&mut stream, &mut header, || self.stopped())?;
            let parsed = BatchHeader::parse(&header)?;
            let mut stage = lock(&lane.stage);
            if lane.repairing.load(Ordering::Relaxed) {
                return Err(LaneError::Invalid("the lane is being repaired"));
            }
            let mut batch =
                self.receive_batch(lane, &mut stage, parsed, &mut stream, &mut receive, None)?;
            // The lane's node says which epoch it is, and clocks may differ by one. A node that is
            // further ahead gets no vote. One that holds its clock back to keep an expired session
            // alive gets the batch ordered, but nobody vouches for the runs of that session.
            let now = self.epoch.load(Ordering::Relaxed);
            for run in batch.parts.iter_mut().flat_map(|part| &mut part.runs) {
                let session = stage.sessions.get(&run.header.session_id);
                run.vouched &=
                    session.is_some_and(|session| now <= session.expiry_epoch.saturating_add(1));
            }
            self.stored(lane, batch, parsed.epoch <= now.saturating_add(1));
        }
    }

    pub(super) fn take_votes(&self, from: usize, peer: Peer) -> Result<(), LaneError> {
        let Peer {
            mut stream,
            mut receive,
            ..
        } = peer;
        let mut buf = Vec::new();
        loop {
            receive_votes(&mut stream, &mut receive, &mut buf, || self.stopped())?;
            for msg in VoteMsg::read_all(&buf, self.quorum)? {
                match msg {
                    VoteMsg::Echo { lane, seq, vote } => {
                        self.vote_arrived(from, lane, seq, vote, false)
                    }
                    VoteMsg::Ready { lane, seq, vote } => {
                        self.vote_arrived(from, lane, seq, vote, true)
                    }
                    VoteMsg::Progress(lanes) => {
                        let now = self.started.elapsed().as_millis() as u64;
                        // Zero means never.
                        self.heard[from].store(now.max(1), Ordering::Relaxed);
                        lock(&self.progress)[from] = lanes;
                    }
                    VoteMsg::Ask { lane, seq, count } => self.answer_ask(from, lane, seq, count),
                }
            }
        }
    }

    /// Answer requests for stored batches of any lane.
    pub(super) fn give_batches(&self, peer: Peer) -> Result<(), LaneError> {
        let Peer {
            mut stream,
            mut send,
            ..
        } = peer;
        loop {
            let mut request = [0u8; 16];
            read_start(&mut stream, &mut request, || self.stopped())?;
            let lane = u64::from_le_bytes(request[..8].try_into().expect("8 bytes")) as usize;
            let seq = u64::from_le_bytes(request[8..].try_into().expect("8 bytes"));
            let lane = self
                .lanes
                .get(lane)
                .ok_or(LaneError::Invalid("no such lane"))?;
            let digest = {
                let book = lock(&lane.book);
                let stored = book.slots.get(&seq).and_then(|slot| slot.batch.as_ref());
                book.history
                    .get(seq as usize)
                    .copied()
                    .or(stored.map(|batch| batch.digest))
            };
            let digest = digest.ok_or(LaneError::Invalid("batch is not here"))?;
            if !lane.log.send(seq, &mut stream)? {
                return Err(LaneError::Invalid("batch is not here"));
            }
            stream.write_all(&send.tag(&digest))?;
        }
    }

    /// Send this node's batches to `peer`, starting with the first one it does not have.
    pub(super) fn send_batches_loop(&self, peer: usize) {
        while !self.stopped() {
            let secret = &self.secrets[peer];
            if let Ok((conn, next)) = dial(
                self.peers[peer],
                Role::Batches,
                (self.me, peer),
                secret,
                self.chain_id,
            ) {
                let stream = conn.stream.try_clone();
                if let Ok(stream) = stream {
                    let _ = self.with_stream(&stream, || self.send_batches(conn, next));
                }
            }
            self.pause(TICK);
        }
    }

    /// Send batches from `seq` on until something goes wrong or the other node hangs up.
    pub(super) fn send_batches(&self, conn: Peer, seq: u64) -> Result<(), LaneError> {
        let lane = &self.lanes[self.me];
        let (stream, mut listening) = (conn.stream.try_clone()?, conn.stream.try_clone()?);
        let hung_up = AtomicBool::new(false);
        // The other node never says anything here, so reading ends only when it hangs up, which it
        // does to fetch a batch elsewhere. Without reading, the next batch would be lost, or a send
        // that already waits would go on waiting for half a minute.
        let listen = || {
            let _ = read_start(&mut listening, &mut [0], || self.stopped());
            hung_up.store(true, Ordering::Relaxed);
            let _ = listening.shutdown(Shutdown::Both);
            drop(lock(&lane.book));
            lane.moved.notify_all();
        };
        thread::scope(|scope| {
            thread::Builder::new()
                .name(format!("lane{}-end", self.me))
                .spawn_scoped(scope, listen)?;
            let sent = self.send_from(conn, seq, &hung_up);
            let _ = stream.shutdown(Shutdown::Both);
            sent
        })
    }

    fn send_from(&self, conn: Peer, mut seq: u64, hung_up: &AtomicBool) -> Result<(), LaneError> {
        let Peer {
            mut stream,
            mut send,
            ..
        } = conn;
        let lane = &self.lanes[self.me];
        loop {
            let mut book = lock(&lane.book);
            while lane.log.next_seq() <= seq
                || (seq >= book.next && !book.slots.get(&seq).is_some_and(|s| s.batch.is_some()))
            {
                if self.stopped() || hung_up.load(Ordering::Relaxed) {
                    return Err(LaneError::Stopped);
                }
                book = lane
                    .moved
                    .wait_timeout(book, TICK)
                    .unwrap_or_else(|e| e.into_inner())
                    .0;
            }
            let stored = book.slots.get(&seq).and_then(|slot| slot.batch.as_ref());
            let digest = stored.map_or_else(|| book.history[seq as usize], |batch| batch.digest);
            drop(book);
            if !lane.log.send(seq, &mut stream)? {
                return Err(LaneError::Invalid("own batch is missing"));
            }
            stream.write_all(&send.tag(&digest))?;
            seq += 1;
        }
    }

    pub(super) fn send_votes_loop(&self, peer: usize) {
        let outbox = &self.outboxes[peer];
        while !self.stopped() {
            let secret = &self.secrets[peer];
            if let Ok((conn, _)) = dial(
                self.peers[peer],
                Role::Votes,
                (self.me, peer),
                secret,
                self.chain_id,
            ) {
                let Peer {
                    mut stream,
                    mut send,
                    ..
                } = conn;
                let Ok(handle) = stream.try_clone() else {
                    continue;
                };
                let _ = self.with_stream(&handle, || -> Result<(), LaneError> {
                    let mut body = Vec::new();
                    loop {
                        let mut waiting = lock(&outbox.waiting);
                        while waiting.is_empty() {
                            if self.stopped() {
                                return Err(LaneError::Stopped);
                            }
                            waiting = outbox
                                .ready
                                .wait_timeout(waiting, TICK)
                                .unwrap_or_else(|e| e.into_inner())
                                .0;
                        }
                        std::mem::swap(&mut *waiting, &mut body);
                        drop(waiting);
                        send_votes(&mut stream, &mut send, &body)?;
                        body.clear();
                    }
                });
            }
            self.pause(TICK);
        }
    }

    /// Notice lanes that stand still, ask for missing votes, and fetch missing batches.
    pub(super) fn repair_loop(&self) {
        let mut last = vec![(u64::MAX, 0u32); self.nodes()];
        let mut ticks = 0u32;
        while !self.stopped() {
            let now: Vec<u64> = self
                .lanes
                .iter()
                .map(|lane| lock(&lane.book).next)
                .collect();
            self.broadcast(&VoteMsg::Progress(now.clone()));
            ticks = ticks.wrapping_add(1);
            for (lane, last) in self.lanes.iter().zip(&mut last) {
                let at = now[lane.id];
                let behind = lock(&self.progress)
                    .iter()
                    .any(|peer| peer.get(lane.id).is_some_and(|&p| p > at));
                let waiting = !lock(&lane.book).slots.is_empty();
                if ticks % HELD_TICKS == lane.id as u32 {
                    self.ask_about_held(lane);
                }
                *last = match *last {
                    (before, still) if before == at && (behind || waiting) => (at, still + 1),
                    _ => (at, 0),
                };
                if last.1 >= 1 {
                    self.broadcast(&VoteMsg::Ask {
                        lane: lane.id,
                        seq: at,
                        count: ASK_LIMIT,
                    });
                }
                if waiting {
                    // A batch that waited for votes may have waited long enough.
                    self.advance(lane, &mut lock(&lane.book), at);
                }
                if last.1 >= PATIENCE {
                    // If this fails, the other node went away, and the next tick tries again.
                    let _ = self.repair(lane);
                    lane.repairing.store(false, Ordering::Relaxed);
                }
            }
            self.pause(TICK);
        }
    }

    /// Ask the other nodes about held runs, and tell clients whose runs are still held since the last
    /// time.
    pub(super) fn ask_about_held(&self, lane: &Lane) {
        for (&seq, held) in &mut lock(&lane.book).held {
            self.broadcast(&VoteMsg::Ask {
                lane: lane.id,
                seq,
                count: 1,
            });
            if std::mem::replace(&mut held.asked, true) {
                for (receipt, _) in held.receipts.drain(..) {
                    receipt.send(ReplyStatus::Held, format!("lane={} seq={seq}", lane.id));
                }
            }
        }
    }

    /// Fetch ordered batches this node does not have, after dropping any that conflict with them.
    pub(super) fn repair(&self, lane: &Lane) -> Result<(), LaneError> {
        let wanted = |book: &Book, seq: u64| {
            let slot = book.slots.get(&seq)?;
            let digest = slot.tally.ordered()?;
            let mut holders: Vec<usize> = slot
                .tally
                .holders(&digest)
                .filter(|&n| n != self.me)
                .collect();
            holders.sort_by_key(|&node| node != lane.id);
            let stored = slot.batch.as_ref().map(|batch| batch.digest);
            (stored != Some(digest)).then_some((digest, holders, stored.is_some()))
        };
        {
            let book = lock(&lane.book);
            if wanted(&book, book.next).is_none() {
                return Ok(());
            }
        }
        // Stop the thread that may be in the middle of receiving a batch, or waiting for money.
        lane.repairing.store(true, Ordering::Relaxed);
        if let Some(incoming) = lock(&lane.incoming).take() {
            let _ = incoming.shutdown(Shutdown::Both);
        }
        let mut stage = lock(&lane.stage);
        let (mut seq, holders) = {
            let mut book = lock(&lane.book);
            let seq = book.next;
            let Some((_, holders, _)) = wanted(&book, seq) else {
                return Ok(());
            };
            if lane.log.next_seq() > seq {
                self.roll_back(lane, &mut stage, &mut book)?;
            }
            (seq, holders)
        };
        for peer in holders {
            let secret = &self.secrets[peer];
            let Ok((conn, _)) = dial(
                self.peers[peer],
                Role::Fetch,
                (self.me, peer),
                secret,
                self.chain_id,
            ) else {
                continue;
            };
            let Peer {
                mut stream,
                mut receive,
                ..
            } = conn;
            let handle = stream.try_clone()?;
            let done = self.with_stream(&handle, || -> Result<(), LaneError> {
                loop {
                    let next = wanted(&lock(&lane.book), seq);
                    let Some((digest, ..)) = next else {
                        return Ok(());
                    };
                    let mut request = [0u8; 16];
                    request[..8].copy_from_slice(&(lane.id as u64).to_le_bytes());
                    request[8..].copy_from_slice(&seq.to_le_bytes());
                    stream.write_all(&request)?;
                    let mut header = [0u8; BATCH_HEADER_LEN];
                    stream.read_exact(&mut header)?;
                    let header = BatchHeader::parse(&header)?;
                    let batch = self.receive_batch(
                        lane,
                        &mut stage,
                        header,
                        &mut stream,
                        &mut receive,
                        Some(digest),
                    )?;
                    self.stored(lane, batch, false);
                    seq += 1;
                }
            });
            if let Some(Ok(())) = done {
                return Ok(());
            }
        }
        Ok(())
    }

    pub(super) fn propose_loop(&self, jobs: &Receiver<Job>) {
        let mut next: Option<Job> = None;
        while !self.stopped() {
            let first = match next.take().map_or_else(|| jobs.recv_timeout(TICK), Ok) {
                Ok(job) => job,
                Err(RecvTimeoutError::Timeout) => continue,
                Err(RecvTimeoutError::Disconnected) => return,
            };
            let mut batch = vec![first];
            let (mut bytes, mut runs) = batch[0].size();
            while let Ok(job) = jobs.try_recv() {
                let (more_bytes, more_runs) = job.size();
                if bytes + more_bytes > MAX_BATCH_BYTES || runs + more_runs > MAX_BATCH_RUNS {
                    next = Some(job);
                    break;
                }
                (bytes, runs) = (bytes + more_bytes, runs + more_runs);
                batch.push(job);
            }
            if let Err(e) = self.propose(batch) {
                if e != LaneError::Stopped {
                    self.fail(&format!("cannot store a proposed batch: {e}"));
                }
                return;
            }
        }
    }

    /// Check `jobs`, put the good ones into a batch, store it, and vote for it.
    pub(super) fn propose(&self, jobs: Vec<Job>) -> Result<(), LaneError> {
        let lane = &self.lanes[self.me];
        let mut book = lock(&lane.book);
        while lane.log.next_seq() >= book.next + WINDOW {
            if self.stopped() {
                return Err(LaneError::Stopped);
            }
            book = lane
                .moved
                .wait_timeout(book, TICK)
                .unwrap_or_else(|e| e.into_inner())
                .0;
        }
        drop(book);

        let mut stage = lock(&lane.stage);
        let seq = lane.log.next_seq();
        let epoch = self.epoch.load(Ordering::Relaxed).max(stage.epoch);
        let (mut openings, mut parts, mut receipts) = (Vec::new(), Vec::new(), Vec::new());
        let held_runs: HashMap<u32, u32> = lock(&lane.held_runs).clone();
        for job in jobs {
            match job {
                Job::Open(bytes, receipt) => {
                    self.remember_ownership(lane, &mut stage, seq);
                    match self.take_opening(lane, &mut stage, &bytes, epoch) {
                        Ok(id) => {
                            stage
                                .undo_openings
                                .get_mut(&seq)
                                .expect("remembered above")
                                .1
                                .push(id);
                            openings.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
                            openings.extend_from_slice(&bytes);
                            receipts.push(receipt);
                        }
                        Err(e) => receipt.send(ReplyStatus::Refused, e.to_string()),
                    }
                }
                Job::Runs(mut part) => {
                    let mut changes = Vec::with_capacity(part.runs.len());
                    let checked = part.runs.iter_mut().try_for_each(|run| {
                        if held_runs
                            .get(&run.header.session_id)
                            .is_some_and(|&held| held >= MAX_HELD_RUNS)
                        {
                            return Err(LaneError::Invalid(
                                "session has too many runs that the nodes could not confirm",
                            ));
                        }
                        let change = stage.take_run(
                            run,
                            self.chain_id,
                            epoch,
                            Some(&self.ledger),
                            &self.ledger,
                        )?;
                        changes.push(change);
                        Ok(())
                    });
                    match checked {
                        Ok(()) => parts.push(part),
                        Err(e) => {
                            stage.take_back(changes, &self.ledger);
                            if let Some(receipt) = &part.receipt {
                                receipt.send(ReplyStatus::Refused, e.to_string());
                            }
                        }
                    }
                }
            }
        }
        if openings.is_empty() && parts.is_empty() {
            return Ok(());
        }
        let header = BatchHeader {
            chain_id: self.chain_id,
            lane: self.me as u32,
            runs: parts.iter().map(|part: &Part| part.runs.len() as u32).sum(),
            seq,
            epoch,
            openings_len: openings.len() as u32,
            runs_len: parts.iter().map(|part| part.bytes.len() as u32).sum(),
            previous: stage.head,
        };
        let mut hasher = BatchHasher::new(&header, &openings, self.nodes());
        for part in &parts {
            for run in &part.runs {
                hasher.run(&run.digest, run.tags(&part.bytes, self.nodes()));
            }
        }
        let digest = hasher.finish();
        let mut append: Append<'_> = lane.log.append(&header.to_bytes(), header.payload_len())?;
        append.write(&openings)?;
        for part in &parts {
            append.write(&part.bytes)?;
        }
        append.commit(&digest)?;
        (stage.head, stage.epoch) = (digest, epoch);
        let batch = Batch {
            header,
            digest,
            openings,
            parts,
            receipts,
        };
        self.stored(lane, batch, true);
        Ok(())
    }
}

impl Job {
    /// Bytes and runs this job adds to a batch.
    pub(super) fn size(&self) -> (usize, usize) {
        match self {
            Self::Runs(part) => (part.bytes.len(), part.runs.len()),
            Self::Open(bytes, _) => (bytes.len() + 4, 0),
        }
    }
}
