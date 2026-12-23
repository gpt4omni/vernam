//! Votes on batches, and applies them once they are ordered.

use super::*;

impl Shared {
    pub(super) fn broadcast(&self, msg: &VoteMsg) {
        for peer in (0..self.nodes()).filter(|&peer| peer != self.me) {
            self.send_vote(peer, msg);
        }
    }

    pub(super) fn send_vote(&self, peer: usize, msg: &VoteMsg) {
        let outbox = &self.outboxes[peer];
        let mut waiting = lock(&outbox.waiting);
        if waiting.len() < MAX_OUTBOX {
            msg.write(&mut waiting);
        }
        drop(waiting);
        outbox.ready.notify_one();
    }

    pub(super) fn slot<'a>(&self, book: &'a mut Book, seq: u64) -> &'a mut Slot {
        book.slots
            .entry(seq)
            .or_insert_with(|| Slot::new(Tally::new(self.quorum, self.me), None))
    }

    /// Record a batch this node stored, vote for it, and apply whatever became possible.
    pub(super) fn stored(&self, lane: &Lane, batch: Batch, vote: bool) {
        let seq = batch.header.seq;
        let mut book = lock(&lane.book);
        let slot = self.slot(&mut book, seq);
        let echo = Vote {
            digest: batch.digest,
            except: batch.not_vouched(),
        };
        slot.batch = Some(Arc::new(batch));
        if vote && slot.tally.echo(self.me, echo.clone()) {
            self.broadcast(&VoteMsg::Echo {
                lane: lane.id,
                seq,
                vote: echo,
            });
        }
        self.advance(lane, &mut book, seq);
        drop(book);
        lane.moved.notify_all();
    }

    pub(super) fn vote_arrived(&self, from: usize, lane: usize, seq: u64, vote: Vote, ready: bool) {
        let lane = &self.lanes[lane];
        let mut book = lock(&lane.book);
        // Votes that name runs can be large, so they are only kept for positions that come up soon.
        let horizon = if vote.except.is_empty() {
            VOTE_HORIZON
        } else {
            2 * WINDOW
        };
        let record = |tally: &mut Tally| {
            if ready {
                tally.ready(from, vote)
            } else {
                tally.echo(from, vote)
            }
        };
        if seq < book.next {
            let Some(held) = book.held.get_mut(&seq) else {
                return;
            };
            if record(&mut held.tally) {
                if let Some(vote) = held.tally.next_ready() {
                    self.broadcast(&VoteMsg::Ready {
                        lane: lane.id,
                        seq,
                        vote,
                    });
                }
                self.settle_held(lane, &mut book, seq);
            }
        } else if seq - book.next < horizon && record(&mut self.slot(&mut book, seq).tally) {
            self.advance(lane, &mut book, seq);
        }
    }

    /// Send this node's next vote at `seq` if one is due, then apply all batches that are ready.
    pub(super) fn advance(&self, lane: &Lane, book: &mut Book, seq: u64) {
        if let Some(slot) = book.slots.get_mut(&seq)
            && let Some(vote) = slot.tally.next_ready()
        {
            self.broadcast(&VoteMsg::Ready {
                lane: lane.id,
                seq,
                vote,
            });
        }
        let first = book.next;
        while let Some(slot) = book.slots.get_mut(&book.next) {
            let (Some(digest), Some(batch)) = (slot.tally.ordered(), &slot.batch) else {
                break;
            };
            if batch.digest != digest {
                // This node was sent another batch than the others. `repair` replaces it.
                break;
            }
            let Some(held) = slot.held_runs() else { break };
            let slot = book.slots.remove(&book.next).expect("looked up above");
            if let Err(e) = self.apply(lane, book, slot, held, true) {
                return self.fail(&format!("cannot note an ordered batch: {e}"));
            }
        }
        if book.next != first {
            lane.moved.notify_all();
            self.credited.1.notify_all();
        }
    }

    /// Apply an ordered batch, except for the runs in `held`. `note` is false when the batch is
    /// already in the notes on disk.
    pub(super) fn apply(
        &self,
        lane: &Lane,
        book: &mut Book,
        slot: Slot,
        held: BTreeSet<u32>,
        note: bool,
    ) -> std::io::Result<()> {
        let batch = Arc::clone(
            slot.batch
                .as_ref()
                .expect("only stored batches are applied"),
        );
        let seq = book.next;
        let place = || format!("lane={} seq={seq}", lane.id);
        let mut kept = BTreeMap::new();
        let mut waiting = Vec::new();
        let mut at = 0;
        for part in &batch.parts {
            let mut open = Vec::new();
            for run in &part.runs {
                let entry = book.sessions.entry(run.header.session_id).or_insert((0, 0));
                *entry = (
                    run.header.first_nonce + u64::from(run.header.count),
                    entry.1 + run.debit,
                );
                self.ledger.ordered.add(run.account, run.debit);
                if held.is_empty() || !held.contains(&at) {
                    self.pay(lane, book, part.run(run), run);
                } else {
                    *lock(&lane.held_runs)
                        .entry(run.header.session_id)
                        .or_insert(0) += 1;
                    kept.insert(at, (*run, part.run(run).into()));
                    open.push(at);
                }
                at += 1;
            }
            match &part.receipt {
                Some(receipt) if open.is_empty() => receipt.send(ReplyStatus::Applied, place()),
                Some(receipt) => waiting.push((receipt.clone(), open)),
                None => {}
            }
        }
        for receipt in &batch.receipts {
            receipt.send(ReplyStatus::Applied, place());
        }
        if note {
            book.notes.push(&OrderedRecord {
                seq: book.next,
                digest: batch.digest,
                held: held.into_iter().collect(),
            })?;
        }
        book.history.push(batch.digest);
        (book.head, book.epoch) = (batch.digest, batch.header.epoch);
        if !kept.is_empty() {
            let held = Held {
                tally: slot.tally,
                digest: batch.digest,
                runs: kept,
                receipts: waiting,
                asked: false,
            };
            book.held.insert(book.next, held);
        }
        book.next += 1;
        Ok(())
    }

    /// Move the money of one run.
    pub(super) fn pay(&self, lane: &Lane, book: &mut Book, bytes: &[u8], run: &RunMeta) {
        Payments::new(&run.header, bytes).credit(self.ledger.credits[lane.id].cells());
        self.ledger.paid.add(run.account, run.debit);
        let fees = run.fees();
        let burned = (u128::from(fees) * u128::from(DEFAULT_FEE_BURN_BPS)
            / u128::from(BPS_DENOMINATOR)) as u64;
        book.fees_burned += burned;
        book.fees_to_nodes += fees - burned;
        book.payments += u64::from(run.header.count);
    }

    /// Apply held runs of the batch at `seq` that enough nodes vouch for by now.
    pub(super) fn settle_held(&self, lane: &Lane, book: &mut Book, seq: u64) {
        let Some(mut held) = book.held.remove(&seq) else {
            return;
        };
        let before = held.runs.len();
        held.runs.retain(|&at, (run, bytes)| {
            let good = held.tally.takes_effect(&held.digest, at);
            if good {
                self.pay(lane, book, bytes, run);
                if let Some(count) = lock(&lane.held_runs).get_mut(&run.header.session_id) {
                    *count -= 1;
                }
            }
            !good
        });
        held.receipts.retain(|(receipt, runs)| {
            let done = !runs.iter().any(|run| held.runs.contains_key(run));
            if done {
                receipt.send(ReplyStatus::Applied, format!("lane={} seq={seq}", lane.id));
            }
            !done
        });
        if held.runs.len() != before {
            let (digest, runs) = (held.digest, held.runs.keys().copied().collect());
            if let Err(e) = book.notes.push(&OrderedRecord {
                seq,
                digest,
                held: runs,
            }) {
                self.fail(&format!("cannot note a settled run: {e}"));
            }
            self.credited.1.notify_all();
        }
        if !held.runs.is_empty() {
            book.held.insert(seq, held);
        }
    }

    /// Repeat this node's votes on a lane for a node that is behind.
    pub(super) fn answer_ask(&self, peer: usize, lane: usize, from: u64, count: u32) {
        let book = lock(&self.lanes[lane].book);
        for seq in from..from.saturating_add(u64::from(count.min(ASK_LIMIT))) {
            if seq < book.next {
                let except = book
                    .held
                    .get(&seq)
                    .map(|held| held.runs.keys().copied().collect());
                let vote = Vote {
                    digest: book.history[seq as usize],
                    except: except.unwrap_or_default(),
                };
                self.send_vote(peer, &VoteMsg::Ready { lane, seq, vote });
            } else if let Some(slot) = book.slots.get(&seq) {
                if let Some(vote) = slot.tally.my_echo().cloned() {
                    self.send_vote(peer, &VoteMsg::Echo { lane, seq, vote });
                }
                if let Some(vote) = slot.tally.my_ready().cloned() {
                    self.send_vote(peer, &VoteMsg::Ready { lane, seq, vote });
                }
            } else {
                break;
            }
        }
    }
}
