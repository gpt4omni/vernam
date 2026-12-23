//! Voting on one batch: Bracha reliable broadcast, with a separate verdict for every run in it.
//!
//! Each node sends `ECHO` for at most one digest per lane position, once it has checked and stored
//! the batch. It sends `READY` for a digest after a strong quorum of `ECHO`, or after a weak quorum
//! of `READY`. A strong quorum of `READY` orders the batch.
//!
//! - **Safety**: two strong quorums share an honest node, and an honest node echoes one digest per
//!   position. So no two honest nodes ever send `READY` for different digests at one position.
//! - **Totality**: if one honest node orders a batch, at least a weak quorum of honest nodes sent
//!   `READY`, which makes every honest node send it too.
//!
//! Every node checks its own sender tag on a run, so nodes can disagree about a run when a sender
//! gives good tags to some nodes and bad tags to others. Votes therefore list the runs they do not
//! vouch for. A run goes through the same two steps as the batch. It takes effect only after a
//! strong quorum of `READY` that vouches for it, so at least one honest node checked its tag, and
//! either every honest node applies it or none does. A run that never gets there holds up nothing
//! except the sender who signed it badly.
//!
//! This file has no I/O, clock, or threads.

/// BLAKE3 digest of a batch.
pub type Digest = [u8; 32];

/// Sizes of the quorums among `nodes` nodes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Quorum {
    nodes: usize,
    faulty: usize,
}

impl Quorum {
    /// Quorums for `nodes` nodes, tolerating `(nodes - 1) / 3` faulty ones. At least 4 are needed.
    pub const fn new(nodes: usize) -> Option<Self> {
        if nodes < 4 || nodes > super::MAX_NODES {
            return None;
        }
        Some(Self {
            nodes,
            faulty: (nodes - 1) / 3,
        })
    }

    /// Number of nodes.
    pub const fn nodes(self) -> usize {
        self.nodes
    }

    /// Votes that overlap any other strong quorum in an honest node. 3 of 4.
    pub const fn strong(self) -> usize {
        self.nodes - self.faulty
    }

    /// Votes that include at least one honest node. 2 of 4.
    pub const fn weak(self) -> usize {
        self.faulty + 1
    }
}

/// An `ECHO` or `READY` for a batch, except for the listed runs (ascending indices).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Vote {
    pub digest: Digest,
    pub except: Vec<u32>,
}

impl Vote {
    fn vouches(&self, digest: &Digest, run: u32) -> bool {
        self.digest == *digest && self.except.binary_search(&run).is_err()
    }
}

/// All votes one node has seen for one lane position.
#[derive(Debug, Clone)]
pub struct Tally {
    quorum: Quorum,
    me: usize,
    echoes: Vec<Option<Vote>>,
    readies: Vec<Option<Vote>>,
}

impl Tally {
    pub fn new(quorum: Quorum, me: usize) -> Self {
        Self {
            quorum,
            me,
            echoes: vec![None; quorum.nodes()],
            readies: vec![None; quorum.nodes()],
        }
    }

    /// Record an `ECHO`. Only the first one from each node counts.
    pub fn echo(&mut self, from: usize, vote: Vote) -> bool {
        let fresh = self.echoes[from].is_none();
        if fresh {
            self.echoes[from] = Some(vote);
        }
        fresh
    }

    /// Record a `READY`. A node cannot change its digest, and can only vouch for more runs.
    pub fn ready(&mut self, from: usize, vote: Vote) -> bool {
        match &mut self.readies[from] {
            slot @ None => {
                *slot = Some(vote);
                true
            }
            Some(old) if old.digest == vote.digest => {
                let before = old.except.len();
                old.except
                    .retain(|run| vote.except.binary_search(run).is_ok());
                old.except.len() != before
            }
            Some(_) => false,
        }
    }

    /// This node's own `ECHO`, if it sent one.
    pub fn my_echo(&self) -> Option<&Vote> {
        self.echoes[self.me].as_ref()
    }

    /// This node's own `READY`, if it sent one.
    pub fn my_ready(&self) -> Option<&Vote> {
        self.readies[self.me].as_ref()
    }

    /// The `READY` this node must send now, if there is a new one. It is recorded as sent.
    pub fn next_ready(&mut self) -> Option<Vote> {
        let digest = match self.my_ready() {
            Some(mine) if mine.except.is_empty() => return None,
            Some(mine) => mine.digest,
            None => self.ready_digest()?,
        };
        let mut except: Vec<u32> = self
            .votes_for(&digest)
            .flat_map(|vote| vote.except.iter().copied())
            .filter(|&run| {
                count(&self.echoes, |v| v.vouches(&digest, run)) < self.quorum.strong()
                    && count(&self.readies, |v| v.vouches(&digest, run)) < self.quorum.weak()
            })
            .collect();
        except.sort_unstable();
        except.dedup();
        let vote = Vote { digest, except };
        self.ready(self.me, vote)
            .then(|| self.readies[self.me].clone())?
    }

    fn votes_for<'a>(&'a self, digest: &'a Digest) -> impl Iterator<Item = &'a Vote> {
        let all = self.echoes.iter().chain(&self.readies);
        all.flatten().filter(move |vote| vote.digest == *digest)
    }

    fn ready_digest(&self) -> Option<Digest> {
        let candidates = self.echoes.iter().chain(&self.readies).flatten();
        candidates.map(|vote| vote.digest).find(|digest| {
            count(&self.echoes, |v| v.digest == *digest) >= self.quorum.strong()
                || count(&self.readies, |v| v.digest == *digest) >= self.quorum.weak()
        })
    }

    /// The digest ordered at this position, once a strong quorum is ready for it.
    pub fn ordered(&self) -> Option<Digest> {
        let candidates = self.readies.iter().flatten().map(|vote| vote.digest);
        candidates
            .into_iter()
            .find(|digest| count(&self.readies, |v| v.digest == *digest) >= self.quorum.strong())
    }

    /// Whether `run` of the ordered batch `digest` takes effect.
    pub fn takes_effect(&self, digest: &Digest, run: u32) -> bool {
        count(&self.readies, |v| v.vouches(digest, run)) >= self.quorum.strong()
    }

    /// Whether votes that are still missing could decide whether `run` takes effect.
    pub fn undecided(&self, digest: &Digest, run: u32) -> bool {
        let vouched = count(&self.echoes, |v| v.vouches(digest, run)) >= self.quorum.strong()
            || count(&self.readies, |v| v.vouches(digest, run)) >= self.quorum.weak();
        !self.takes_effect(digest, run) && (vouched || self.echoes.contains(&None))
    }

    /// Whether any node withheld its vouching for any run of `digest`.
    pub fn contested(&self, digest: &Digest) -> bool {
        self.votes_for(digest).any(|vote| !vote.except.is_empty())
    }

    /// Nodes that say they are ready for `digest`, so at least one honest node among a weak quorum
    /// of them holds the batch.
    pub fn holders<'a>(&'a self, digest: &'a Digest) -> impl Iterator<Item = usize> + 'a {
        let votes = self.readies.iter().enumerate();
        votes
            .filter(move |(_, vote)| vote.as_ref().is_some_and(|v| v.digest == *digest))
            .map(|(node, _)| node)
    }
}

fn count(votes: &[Option<Vote>], test: impl Fn(&Vote) -> bool) -> usize {
    votes.iter().flatten().filter(|vote| test(vote)).count()
}

#[cfg(test)]
mod tests {
    use super::*;

    const A: Digest = [0xA; 32];
    const B: Digest = [0xB; 32];

    fn vote(digest: Digest, except: &[u32]) -> Vote {
        Vote {
            digest,
            except: except.to_vec(),
        }
    }

    #[test]
    fn quorum_sizes_overlap_in_an_honest_node() {
        assert_eq!(Quorum::new(3), None);
        for nodes in 4..=super::super::MAX_NODES {
            let q = Quorum::new(nodes).unwrap();
            let faulty = q.weak() - 1;
            assert!(2 * q.strong() - nodes > faulty, "{nodes} nodes");
            assert!(
                nodes - faulty >= q.strong(),
                "{nodes} nodes can still finish"
            );
        }
        let four = Quorum::new(4).unwrap();
        assert_eq!((four.strong(), four.weak()), (3, 2));
    }

    /// What a message in flight carries.
    #[derive(Clone)]
    enum Msg {
        Echo(Vote),
        Ready(Vote),
    }

    struct Rng(u64);
    impl Rng {
        fn next(&mut self, below: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 % below as u64) as usize
        }
    }

    /// Node 3 is faulty: it sends any mix of votes to anyone. The proposer may be faulty with it
    /// and show different batches to different nodes. Messages arrive in random order. Whatever
    /// happens, honest nodes must agree on the digest and on the verdict of every run.
    #[test]
    fn honest_nodes_agree_under_random_faults_and_message_orders() {
        const RUNS: u32 = 3;
        let quorum = Quorum::new(4).unwrap();
        let (mut ordered_cases, mut split_tag_cases) = (0, 0);
        for seed in 1..=60_000u64 {
            let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
            let mut nodes: Vec<Tally> = (0..3).map(|me| Tally::new(quorum, me)).collect();
            let mut inbox: Vec<(usize, usize, Msg)> = Vec::new();
            let equivocates = rng.next(2) == 0;
            // Which honest nodes got a good tag for each run.
            let good: Vec<usize> = (0..RUNS).map(|_| rng.next(8)).collect();
            for (me, node) in nodes.iter_mut().enumerate() {
                let digest = if equivocates && rng.next(2) == 0 {
                    B
                } else {
                    A
                };
                let except: Vec<u32> = (0..RUNS)
                    .filter(|&r| good[r as usize] >> me & 1 == 0)
                    .collect();
                let echo = vote(digest, &except);
                node.echo(me, echo.clone());
                inbox.extend(
                    (0..3)
                        .filter(|&to| to != me)
                        .map(|to| (me, to, Msg::Echo(echo.clone()))),
                );
            }
            for to in 0..3 {
                for _ in 0..rng.next(5) {
                    let except: Vec<u32> = (0..RUNS).filter(|_| rng.next(2) == 0).collect();
                    let v = vote(if rng.next(2) == 0 { A } else { B }, &except);
                    let msg = if rng.next(2) == 0 {
                        Msg::Echo(v)
                    } else {
                        Msg::Ready(v)
                    };
                    inbox.push((3, to, msg));
                }
            }
            while !inbox.is_empty() {
                let (from, to, msg) = inbox.swap_remove(rng.next(inbox.len()));
                match msg {
                    Msg::Echo(v) => nodes[to].echo(from, v),
                    Msg::Ready(v) => nodes[to].ready(from, v),
                };
                if let Some(ready) = nodes[to].next_ready() {
                    let peers = (0..3).filter(|&peer| peer != to);
                    inbox.extend(peers.map(|peer| (to, peer, Msg::Ready(ready.clone()))));
                }
            }
            let ordered: Vec<_> = nodes.iter().map(Tally::ordered).collect();
            assert!(
                ordered.windows(2).all(|w| w[0] == w[1]),
                "seed {seed}: {ordered:?}"
            );
            let Some(digest) = ordered[0] else { continue };
            ordered_cases += 1;
            for run in 0..RUNS {
                let verdicts: Vec<_> = nodes.iter().map(|n| n.takes_effect(&digest, run)).collect();
                assert!(
                    verdicts.windows(2).all(|w| w[0] == w[1]),
                    "seed {seed} run {run}: {verdicts:?}"
                );
                let checked_by_honest = good[run as usize].count_ones();
                assert!(
                    !verdicts[0] || checked_by_honest >= 1,
                    "seed {seed}: forged run {run} took effect"
                );
                assert!(
                    verdicts[0] || equivocates || checked_by_honest < 3,
                    "seed {seed}: honest run {run} was held"
                );
                split_tag_cases += u32::from(!verdicts[0]);
            }
        }
        assert!(
            ordered_cases > 10_000 && split_tag_cases > 1_000,
            "the test must reach both outcomes"
        );
    }

    #[test]
    fn a_node_cannot_vote_twice_or_take_back_a_vouch() {
        let mut t = Tally::new(Quorum::new(4).unwrap(), 0);
        assert!(t.echo(1, vote(A, &[])));
        assert!(!t.echo(1, vote(B, &[])));
        assert!(t.ready(2, vote(A, &[1, 4])));
        assert!(!t.ready(2, vote(B, &[])));
        assert!(
            t.ready(2, vote(A, &[4, 9])),
            "vouching for run 1 as well is allowed"
        );
        assert_eq!(t.readies[2], Some(vote(A, &[4])));
    }

    #[test]
    fn batch_without_faults_is_ordered_after_two_steps() {
        let mut t = Tally::new(Quorum::new(4).unwrap(), 0);
        t.echo(0, vote(A, &[]));
        t.echo(1, vote(A, &[]));
        assert_eq!(t.next_ready(), None);
        t.echo(2, vote(A, &[]));
        assert_eq!(t.next_ready(), Some(vote(A, &[])));
        assert_eq!(t.next_ready(), None, "sent only once");
        t.ready(1, vote(A, &[]));
        assert_eq!(t.ordered(), None);
        t.ready(2, vote(A, &[]));
        assert_eq!(t.ordered(), Some(A));
        assert!(t.takes_effect(&A, 0) && !t.contested(&A));
    }
}
