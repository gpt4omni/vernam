//! Checks batches, and takes them back if they lose.

use super::*;

/// Find the complete runs in `filled[*at..]` and add them to `runs` with their digests and debits.
pub(super) fn scan_runs(
    filled: &[u8],
    at: &mut usize,
    nodes: usize,
    runs: &mut Vec<RunMeta>,
) -> Result<(), LaneError> {
    let first = runs.len();
    let mut messages = Vec::new();
    while let Some(header) = RunHeader::parse(&filled[*at..])? {
        let end = *at + header.run_len();
        if end + nodes * TAG_LEN > filled.len() {
            break;
        }
        messages.push(&filled[*at..end]);
        runs.push(RunMeta::new(*at, header));
        *at = end + nodes * TAG_LEN;
    }
    let mut digests = Vec::new();
    run_digests(&messages, &mut digests);
    for ((run, digest), message) in runs[first..].iter_mut().zip(digests).zip(messages) {
        run.digest = digest;
        let total = Payments::new(&run.header, message).total()? + u128::from(run.fees());
        run.debit = u64::try_from(total).map_err(|_| LaneError::Invalid("run is too large"))?;
    }
    Ok(())
}

/// The sender tag for node `me` of a run in `bytes`.
pub(super) fn own_tag<'a>(bytes: &'a [u8], run: &RunMeta, me: usize) -> &'a [u8; TAG_LEN] {
    let tags = &bytes[run.at + run.header.run_len()..];
    tags[me * TAG_LEN..]
        .first_chunk()
        .expect("scanned runs have all tags")
}

/// Fill `buf` before `deadline`.
fn read_by(stream: &mut TcpStream, buf: &mut [u8], deadline: Instant) -> std::io::Result<()> {
    let mut have = 0;
    while have < buf.len() {
        match stream.read(&mut buf[have..]) {
            Ok(0) => return Err(std::io::ErrorKind::UnexpectedEof.into()),
            Ok(n) => have += n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
        if have < buf.len() && Instant::now() > deadline {
            return Err(std::io::ErrorKind::TimedOut.into());
        }
    }
    Ok(())
}

impl Stage {
    pub(super) fn new(genesis: &[GenesisAccount], lane: usize, nodes: usize, head: Digest) -> Self {
        let mine = genesis
            .iter()
            .filter(|g| usize::from(g.account) % nodes == lane);
        Self {
            head,
            epoch: 0,
            sessions: Sessions::with_hasher(IdHash::new()),
            ownership: Ownership {
                owners: mine.map(|g| (g.account, g.owner)).collect(),
                ..Ownership::default()
            },
            undo_openings: BTreeMap::new(),
        }
    }

    /// Check one run against the session and the balance, and reserve the money.
    pub(super) fn take_run(
        &mut self,
        run: &mut RunMeta,
        chain_id: u64,
        epoch: u64,
        funds: Option<&Ledger>,
        ledger: &Ledger,
    ) -> Result<Undo, LaneError> {
        let header = run.header;
        let session = self
            .sessions
            .get_mut(&header.session_id)
            .ok_or(LaneError::Invalid("unknown session"))?;
        if header.chain_id != chain_id {
            return Err(LaneError::Invalid("run is for another chain"));
        }
        if epoch > session.expiry_epoch {
            return Err(LaneError::Invalid("session has expired"));
        }
        if header.first_nonce != session.next_nonce {
            return Err(LaneError::Invalid("run does not start at the next nonce"));
        }
        let next_nonce = header.first_nonce.checked_add(u64::from(header.count));
        let next_nonce = next_nonce.filter(|&n| n <= session.max_seq);
        let next_nonce = next_nonce.ok_or(LaneError::Invalid("session has no nonces left"))?;
        let spent = session
            .spent
            .checked_add(run.debit)
            .filter(|&s| s <= session.spend_cap);
        let spent = spent.ok_or(LaneError::Invalid("session spend cap reached"))?;
        if funds.is_some_and(|l| i128::from(l.spendable(session.account)) < i128::from(run.debit)) {
            return Err(LaneError::Funds);
        }
        run.account = session.account;
        let undo = Undo {
            session: header.session_id,
            nonce: session.next_nonce,
            spent: session.spent,
            account: session.account,
            debit: run.debit,
        };
        (session.next_nonce, session.spent) = (next_nonce, spent);
        ledger.reserved.add(session.account, run.debit);
        Ok(undo)
    }

    pub(super) fn take_back(&mut self, undo: Vec<Undo>, ledger: &Ledger) {
        for u in undo.into_iter().rev() {
            if let Some(session) = self.sessions.get_mut(&u.session) {
                (session.next_nonce, session.spent) = (u.nonce, u.spent);
            }
            ledger.reserved.sub(u.account, u.debit);
        }
    }
}

/// Decoded session opening: `session_id | commitments of all nodes | certificate`.
pub(super) struct Opening<'a> {
    session_id: u32,
    commitments: &'a [[u8; 32]],
    cert: SessionDelegationCert,
}

impl<'a> Opening<'a> {
    pub(super) fn parse(bytes: &'a [u8], nodes: usize) -> Result<Self, LaneError> {
        const SHORT: LaneError = LaneError::Invalid("session opening is too short");
        let (id, rest) = bytes.split_first_chunk::<4>().ok_or(SHORT)?;
        let (commitments, cert) = rest.split_at_checked(nodes * 32).ok_or(SHORT)?;
        Ok(Self {
            session_id: u32::from_le_bytes(*id),
            commitments: commitments.as_chunks().0,
            cert: SessionDelegationCert::from_bytes(cert)
                .map_err(|_| LaneError::Invalid("bad session certificate"))?,
        })
    }
}

/// Split `[length | opening]*`.
pub(super) fn split_openings(mut bytes: &[u8]) -> Result<Vec<&[u8]>, LaneError> {
    const BAD: LaneError = LaneError::Invalid("malformed session openings");
    let mut out = Vec::new();
    while !bytes.is_empty() {
        let (len, rest) = bytes.split_first_chunk::<4>().ok_or(BAD)?;
        let len = u32::from_le_bytes(*len) as usize;
        let (one, rest) = rest
            .split_at_checked(len)
            .filter(|_| len <= MAX_OPENING_LEN)
            .ok_or(BAD)?;
        out.push(one);
        bytes = rest;
    }
    Ok(out)
}

impl Shared {
    pub(super) fn nodes(&self) -> usize {
        self.quorum.nodes()
    }

    pub(super) fn stopped(&self) -> bool {
        self.stop.load(Ordering::Relaxed)
    }

    /// Check one opening and register its session in the lane. Changes nothing on error.
    pub(super) fn take_opening(
        &self,
        lane: &Lane,
        stage: &mut Stage,
        bytes: &[u8],
        epoch: u64,
    ) -> Result<u32, LaneError> {
        let opening = Opening::parse(bytes, self.nodes())?;
        let header = &opening.cert.header;
        let account = header.owner_account_idx.and_then(|a| u16::try_from(a).ok());
        let account = account.ok_or(LaneError::Invalid("session has no valid account"))?;
        if usize::from(account) % self.nodes() != lane.id {
            return Err(LaneError::Invalid("account belongs to another lane"));
        }
        if header.allowed_lane != SessionLane::Express {
            return Err(LaneError::Invalid("session is not for express payments"));
        }
        if stage.sessions.contains_key(&opening.session_id) {
            return Err(LaneError::Invalid("session id is already in use"));
        }
        if stage.sessions.len() >= MAX_LANE_SESSIONS {
            return Err(LaneError::Invalid("too many sessions in this lane"));
        }
        let owner = stage.ownership.owners.get(&account);
        if owner.is_some_and(|owner| *owner != header.owner_address) {
            return Err(LaneError::Invalid("account belongs to another wallet"));
        }
        if session_key_root(opening.session_id, opening.commitments) != header.session_key_root {
            return Err(LaneError::Invalid(
                "session keys do not match the certificate",
            ));
        }
        let Ownership {
            owners,
            leaves,
            certs,
        } = &mut stage.ownership;
        let checked =
            opening
                .cert
                .verify_and_burn_stateful(self.chain_id, epoch, leaves, None, certs);
        checked.map_err(|_| LaneError::Invalid("session certificate was refused"))?;
        owners.insert(account, header.owner_address);
        let session = Session {
            account,
            max_seq: header.max_seq,
            spend_cap: header.max_spend_cap,
            expiry_epoch: header.epoch_end,
            next_nonce: 0,
            spent: 0,
        };
        stage.sessions.insert(opening.session_id, session);
        // If a batch with this opening was taken back before, this node may have the key already.
        let commitment = opening.commitments[self.me];
        let mut keys = lock(&lane.keys);
        if keys
            .get(&opening.session_id)
            .is_none_or(|slot| slot.commitment != commitment)
        {
            keys.insert(
                opening.session_id,
                KeySlot {
                    commitment,
                    key: None,
                },
            );
        }
        Ok(opening.session_id)
    }

    /// Check the sender tags of `runs`, which are in `bytes`, with this node's session keys.
    pub(super) fn vouch(&self, lane: &Lane, bytes: &[u8], runs: &mut [RunMeta]) {
        let mut messages = Vec::with_capacity(runs.len());
        {
            let keys = lock(&lane.keys);
            for run in runs.iter_mut() {
                let key = keys
                    .get(&run.header.session_id)
                    .and_then(|slot| slot.key.as_ref());
                run.vouched = key.is_some();
                messages.push(tag_message(key.unwrap_or(&[0; 32]), &run.digest));
            }
        }
        for (run, tag) in runs.iter_mut().zip(run_tags(&mut messages)) {
            run.vouched &= ct_eq_16(&tag, own_tag(bytes, run, self.me));
        }
    }

    /// Undo everything a failed batch did to the stage.
    pub(super) fn take_back_batch(&self, stage: &mut Stage, seq: u64, undo: Vec<Undo>) {
        stage.take_back(undo, &self.ledger);
        self.take_back_openings(stage, seq);
    }

    pub(super) fn take_back_openings(&self, stage: &mut Stage, from: u64) {
        let undone = stage.undo_openings.split_off(&from);
        for (_, sessions) in undone.values() {
            for session in sessions {
                stage.sessions.remove(session);
            }
        }
        if let Some((_, (ownership, _))) = undone.into_iter().next() {
            stage.ownership = ownership;
        }
    }

    /// A node that cannot write its log must not go on as if it could.
    fn or_fail<T>(&self, written: std::io::Result<T>) -> Result<T, LaneError> {
        written.map_err(|e| {
            self.fail(&format!("cannot write the log: {e}"));
            e.into()
        })
    }

    /// Wait for more credits. Returns an error if waiting makes no sense any more.
    pub(super) fn wait_for_credits(&self, lane: &Lane) -> Result<(), LaneError> {
        if self.stopped() {
            return Err(LaneError::Stopped);
        }
        if lane.repairing.load(Ordering::Relaxed) {
            return Err(LaneError::Invalid("the batch is fetched from another node"));
        }
        let guard = lock(&self.credited.0);
        drop(
            self.credited
                .1
                .wait_timeout(guard, Duration::from_millis(1)),
        );
        Ok(())
    }

    /// Read a batch after its header, check it completely, and store it. `expected` is the digest if
    /// the nodes have already ordered it.
    pub(super) fn receive_batch(
        &self,
        lane: &Lane,
        stage: &mut Stage,
        header: BatchHeader,
        stream: &mut TcpStream,
        link: &mut Link,
        expected: Option<Digest>,
    ) -> Result<Batch, LaneError> {
        if header.chain_id != self.chain_id || header.lane as usize != lane.id {
            return Err(LaneError::Invalid("batch is for another lane"));
        }
        if header.seq != lane.log.next_seq() || header.previous != stage.head {
            return Err(LaneError::Invalid("batch does not follow the last one"));
        }
        if header.epoch < stage.epoch {
            return Err(LaneError::Invalid("batch goes back to an earlier epoch"));
        }
        let mut undo = Vec::new();
        let result = self.receive_body(lane, stage, header, stream, link, expected, &mut undo);
        match &result {
            Ok(batch) => {
                stage.head = batch.digest;
                stage.epoch = header.epoch;
            }
            Err(_) => self.take_back_batch(stage, header.seq, undo),
        }
        result
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn receive_body(
        &self,
        lane: &Lane,
        stage: &mut Stage,
        header: BatchHeader,
        stream: &mut TcpStream,
        link: &mut Link,
        expected: Option<Digest>,
        undo: &mut Vec<Undo>,
    ) -> Result<Batch, LaneError> {
        let deadline = Instant::now() + BATCH_TIME;
        let mut bytes = self.pool.take();
        let (openings_len, runs_len) = (header.openings_len as usize, header.runs_len as usize);
        let mut append = self.or_fail(lane.log.append(&header.to_bytes(), header.payload_len()))?;
        let mut openings = vec![0u8; openings_len];
        read_by(stream, &mut openings, deadline)?;
        self.or_fail(append.write(&openings))?;
        self.take_openings(lane, stage, header.seq, header.epoch, &openings)?;

        let mut hasher = BatchHasher::new(&header, &openings, self.nodes());
        let mut runs = Vec::with_capacity(header.runs as usize);
        let (mut filled, mut scanned) = (0, 0);
        while filled < runs_len {
            let end = runs_len.min(filled + PIECE);
            read_by(stream, &mut bytes.space()[filled..end], deadline)?;
            self.or_fail(append.write(&bytes.space()[filled..end]))?;
            filled = end;
            bytes.set_len(filled);
            let first = runs.len();
            scan_runs(&bytes, &mut scanned, self.nodes(), &mut runs)?;
            self.vouch(lane, &bytes, &mut runs[first..]);
            for run in &mut runs[first..] {
                hasher.run(&run.digest, run.tags(&bytes, self.nodes()));
                loop {
                    match stage.take_run(
                        run,
                        self.chain_id,
                        header.epoch,
                        Some(&self.ledger),
                        &self.ledger,
                    ) {
                        Ok(change) => break undo.push(change),
                        Err(LaneError::Funds) => self.wait_for_credits(lane)?,
                        Err(e) => return Err(e),
                    }
                }
            }
        }
        if scanned != runs_len || runs.len() != header.runs as usize {
            return Err(LaneError::Invalid("batch does not hold the runs it names"));
        }
        let digest = hasher.finish();
        let mut tag = [0u8; 16];
        read_by(stream, &mut tag, deadline)?;
        link.check(&digest, &tag)?;
        if expected.is_some_and(|d| d != digest) {
            return Err(LaneError::Invalid("got another batch than the ordered one"));
        }
        self.or_fail(append.commit(&digest))?;
        Ok(Batch {
            header,
            digest,
            openings,
            parts: vec![Part {
                bytes,
                runs,
                receipt: None,
            }],
            receipts: Vec::new(),
        })
    }

    pub(super) fn take_openings(
        &self,
        lane: &Lane,
        stage: &mut Stage,
        seq: u64,
        epoch: u64,
        openings: &[u8],
    ) -> Result<(), LaneError> {
        if openings.is_empty() {
            return Ok(());
        }
        self.remember_ownership(lane, stage, seq);
        for one in split_openings(openings)? {
            let id = self.take_opening(lane, stage, one, epoch)?;
            stage
                .undo_openings
                .get_mut(&seq)
                .expect("inserted above")
                .1
                .push(id);
        }
        Ok(())
    }

    /// Keep the state before a batch with openings, and forget it for batches that are ordered.
    pub(super) fn remember_ownership(&self, lane: &Lane, stage: &mut Stage, seq: u64) {
        let applied = lock(&lane.book).next;
        stage.undo_openings = stage.undo_openings.split_off(&applied);
        if !stage.undo_openings.contains_key(&seq) {
            stage
                .undo_openings
                .insert(seq, (stage.ownership.clone(), Vec::new()));
        }
    }

    /// Throw away stored batches that were not ordered, back to the last applied one.
    pub(super) fn roll_back(
        &self,
        lane: &Lane,
        stage: &mut Stage,
        book: &mut Book,
    ) -> Result<(), LaneError> {
        lane.log.truncate(book.next)?;
        self.take_back_openings(stage, book.next);
        for (id, session) in &mut stage.sessions {
            (session.next_nonce, session.spent) = book.sessions.get(id).copied().unwrap_or((0, 0));
        }
        for account in (lane.id..ACCOUNTS).step_by(self.nodes()) {
            self.ledger
                .reserved
                .set(account as u16, self.ledger.ordered.get(account as u16));
        }
        (stage.head, stage.epoch) = (book.head, book.epoch);
        for slot in book.slots.values_mut() {
            slot.batch = None;
        }
        Ok(())
    }
}
