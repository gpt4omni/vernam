//! Connections between nodes, and the messages on them.
//!
//! Every pair of nodes shares a secret that no other node knows. A connection starts with fresh
//! random numbers from both sides, which give it its own two keys, so nothing recorded on one
//! connection can be replayed on another. Every message carries a tag over its digest and its place
//! in the connection.

use std::io::{self, Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::time::Duration;

use super::LaneError;
use super::quorum::{Digest, Quorum, Vote};
use crate::blake3::Domain;
use crate::field::{ct_eq_16, fill_os_random};

const HELLO_MAGIC: [u8; 4] = *b"VLN1";
const HELLO_LEN: usize = 40;
const CONNECT_TIMEOUT: Duration = Duration::from_millis(1500);
/// How long a peer may stop in the middle of a message.
pub const STALL_TIMEOUT: Duration = Duration::from_secs(10);
/// Votes waiting for a node are dropped above this. It asks for them again later.
pub const MAX_OUTBOX: usize = 4 * 1024 * 1024;
/// A full outbox plus the largest vote.
const MAX_VOTES_LEN: usize = MAX_OUTBOX + 64 + 4 * super::batch::MAX_BATCH_RUNS;

const LINK_KEY: Domain = Domain::new("Vernam lane link key V1");
const LINK_TAG: Domain = Domain::new("Vernam lane link message tag V1");
const HANDSHAKE_INFO: Domain = Domain::new("Vernam lane link handshake V1");
const VOTES: Domain = Domain::new("Vernam lane votes V1");

/// What a connection is for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Role {
    /// Batches of the dialing node's own lane.
    Batches = 1,
    /// Votes of the dialing node.
    Votes = 2,
    /// Requests for batches the dialing node is missing.
    Fetch = 3,
    /// A client. It has no link secret, because everything it sends is signed by itself.
    Client = 4,
}

/// First message on every connection.
#[derive(Debug, Clone, Copy)]
pub struct Hello {
    pub role: Role,
    pub from: usize,
    pub to: usize,
    nonce: [u8; 32],
}

impl Hello {
    fn new(role: Role, from: usize, to: usize) -> Self {
        let mut nonce = [0u8; 32];
        fill_os_random(&mut nonce);
        Self {
            role,
            from,
            to,
            nonce,
        }
    }

    fn to_bytes(self) -> [u8; HELLO_LEN] {
        let mut out = [0u8; HELLO_LEN];
        out[..4].copy_from_slice(&HELLO_MAGIC);
        out[4] = self.role as u8;
        out[5] = self.from as u8;
        out[6] = self.to as u8;
        out[8..].copy_from_slice(&self.nonce);
        out
    }

    /// First message of a client.
    pub fn client() -> [u8; HELLO_LEN] {
        Self::new(Role::Client, 0, 0).to_bytes()
    }

    /// Read the first message of an accepted connection.
    pub fn read(stream: &mut TcpStream) -> Result<Self, LaneError> {
        stream.set_nodelay(true)?;
        stream.set_read_timeout(Some(STALL_TIMEOUT))?;
        stream.set_write_timeout(Some(STALL_TIMEOUT))?;
        let mut b = [0u8; HELLO_LEN];
        stream.read_exact(&mut b)?;
        let role = match b[4] {
            1 => Role::Batches,
            2 => Role::Votes,
            3 => Role::Fetch,
            4 => Role::Client,
            _ => return Err(LaneError::Invalid("unknown connection role")),
        };
        if b[..4] != HELLO_MAGIC || b[7] != 0 {
            return Err(LaneError::Invalid("not a lane connection"));
        }
        Ok(Self {
            role,
            from: usize::from(b[5]),
            to: usize::from(b[6]),
            nonce: *b.last_chunk().expect("hello holds a nonce"),
        })
    }
}

/// One direction of an authenticated connection.
pub struct Link {
    key: [u8; 32],
    count: u64,
}

impl Link {
    fn new(
        secret: &[u8; 32],
        chain_id: u64,
        hello: &Hello,
        answer: &[u8; 32],
        from_dialer: bool,
    ) -> Self {
        let mut msg = [0u8; 32 + 8 + HELLO_LEN + 32 + 1];
        msg[..32].copy_from_slice(secret);
        msg[32..40].copy_from_slice(&chain_id.to_le_bytes());
        msg[40..80].copy_from_slice(&hello.to_bytes());
        msg[80..112].copy_from_slice(answer);
        msg[112] = u8::from(from_dialer);
        Self {
            key: LINK_KEY.hash_secret(&mut msg),
            count: 0,
        }
    }

    /// Tag of the next message, which has this digest.
    pub fn tag(&mut self, digest: &Digest) -> [u8; 16] {
        let mut msg = [0u8; 72];
        msg[..32].copy_from_slice(&self.key);
        msg[32..40].copy_from_slice(&self.count.to_le_bytes());
        msg[40..].copy_from_slice(digest);
        self.count += 1;
        *LINK_TAG
            .hash_secret(&mut msg)
            .first_chunk()
            .expect("32-byte digest")
    }

    /// Check the tag of the next message.
    pub fn check(&mut self, digest: &Digest, tag: &[u8; 16]) -> Result<(), LaneError> {
        if ct_eq_16(&self.tag(digest), tag) {
            Ok(())
        } else {
            Err(LaneError::Invalid("wrong message tag"))
        }
    }
}

/// An authenticated connection.
pub struct Peer {
    pub stream: TcpStream,
    pub send: Link,
    pub receive: Link,
}

/// Connect to `address`. Returns the connection and the number the other side answered with.
pub fn dial(
    address: SocketAddr,
    role: Role,
    (from, to): (usize, usize),
    secret: &[u8; 32],
    chain_id: u64,
) -> Result<(Peer, u64), LaneError> {
    let mut stream = TcpStream::connect_timeout(&address, CONNECT_TIMEOUT)?;
    stream.set_nodelay(true)?;
    stream.set_read_timeout(Some(STALL_TIMEOUT))?;
    stream.set_write_timeout(Some(STALL_TIMEOUT))?;
    let hello = Hello::new(role, from, to);
    stream.write_all(&hello.to_bytes())?;
    let mut answer = [0u8; 56];
    stream.read_exact(&mut answer)?;
    let nonce: [u8; 32] = *answer.first_chunk().expect("fixed length");
    let mut send = Link::new(secret, chain_id, &hello, &nonce, true);
    let mut receive = Link::new(secret, chain_id, &hello, &nonce, false);
    receive.check(
        &HANDSHAKE_INFO.hash(&answer[..40]),
        answer.last_chunk().expect("fixed length"),
    )?;
    let info = u64::from_le_bytes(answer[32..40].try_into().expect("8 bytes"));
    let proof = send.tag(&HANDSHAKE_INFO.hash(&hello.to_bytes()));
    stream.write_all(&proof)?;
    Ok((
        Peer {
            stream,
            send,
            receive,
        },
        info,
    ))
}

/// Finish the handshake of an accepted connection, answering with `info`.
pub fn accept(
    mut stream: TcpStream,
    hello: &Hello,
    secret: &[u8; 32],
    chain_id: u64,
    info: u64,
) -> Result<Peer, LaneError> {
    let mut nonce = [0u8; 32];
    fill_os_random(&mut nonce);
    let mut receive = Link::new(secret, chain_id, hello, &nonce, true);
    let mut send = Link::new(secret, chain_id, hello, &nonce, false);
    let mut answer = [0u8; 56];
    answer[..32].copy_from_slice(&nonce);
    answer[32..40].copy_from_slice(&info.to_le_bytes());
    let tag = send.tag(&HANDSHAKE_INFO.hash(&answer[..40]));
    answer[40..].copy_from_slice(&tag);
    stream.write_all(&answer)?;
    let mut proof = [0u8; 16];
    stream.read_exact(&mut proof)?;
    receive.check(&HANDSHAKE_INFO.hash(&hello.to_bytes()), &proof)?;
    Ok(Peer {
        stream,
        send,
        receive,
    })
}

/// Read exactly `buf.len()` bytes of the next message. Waits as long as the other side is silent,
/// but not if it stops halfway. `stopped` is asked about once per [`STALL_TIMEOUT`].
pub fn read_start(
    stream: &mut TcpStream,
    buf: &mut [u8],
    stopped: impl Fn() -> bool,
) -> io::Result<()> {
    let mut have = 0;
    while have < buf.len() {
        match stream.read(&mut buf[have..]) {
            Ok(0) => return Err(io::ErrorKind::UnexpectedEof.into()),
            Ok(n) => have += n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) if have == 0 && is_timeout(&e) && !stopped() => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

fn is_timeout(e: &io::Error) -> bool {
    matches!(
        e.kind(),
        io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut
    )
}

/// A message about votes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VoteMsg {
    Echo {
        lane: usize,
        seq: u64,
        vote: Vote,
    },
    Ready {
        lane: usize,
        seq: u64,
        vote: Vote,
    },
    /// How far the sender has applied each lane.
    Progress(Vec<u64>),
    /// Ask for the votes on `count` positions of a lane, starting at `seq`.
    Ask {
        lane: usize,
        seq: u64,
        count: u32,
    },
}

impl VoteMsg {
    pub fn write(&self, out: &mut Vec<u8>) {
        let mut head = |kind: u8, lane: usize, count: usize, seq: u64| {
            out.extend_from_slice(&[kind, lane as u8, 0, 0]);
            out.extend_from_slice(&(count as u32).to_le_bytes());
            out.extend_from_slice(&seq.to_le_bytes());
        };
        match self {
            Self::Echo { lane, seq, vote } | Self::Ready { lane, seq, vote } => {
                let kind = if matches!(self, Self::Echo { .. }) {
                    1
                } else {
                    2
                };
                head(kind, *lane, vote.except.len(), *seq);
                out.extend_from_slice(&vote.digest);
                out.extend(vote.except.iter().flat_map(|run| run.to_le_bytes()));
            }
            Self::Progress(lanes) => {
                head(3, 0, lanes.len(), 0);
                out.extend(lanes.iter().flat_map(|seq| seq.to_le_bytes()));
            }
            Self::Ask { lane, seq, count } => head(4, *lane, *count as usize, *seq),
        }
    }

    /// Decode all messages in `bytes`.
    pub fn read_all(mut bytes: &[u8], quorum: Quorum) -> Result<Vec<Self>, LaneError> {
        const BAD: LaneError = LaneError::Invalid("malformed vote message");
        let mut out = Vec::new();
        while !bytes.is_empty() {
            let (head, rest) = bytes.split_first_chunk::<16>().ok_or(BAD)?;
            let lane = usize::from(head[1]);
            let count = u32::from_le_bytes([head[4], head[5], head[6], head[7]]) as usize;
            let seq = u64::from_le_bytes(head[8..].try_into().expect("8 bytes"));
            if lane >= quorum.nodes() || head[2..4] != [0; 2] {
                return Err(BAD);
            }
            bytes = rest;
            out.push(match head[0] {
                kind @ (1 | 2) => {
                    let (digest, rest) = bytes.split_first_chunk::<32>().ok_or(BAD)?;
                    if count > super::batch::MAX_BATCH_RUNS {
                        return Err(BAD);
                    }
                    let (except, rest) = rest.split_at_checked(count * 4).ok_or(BAD)?;
                    bytes = rest;
                    let except: Vec<u32> = except
                        .as_chunks()
                        .0
                        .iter()
                        .map(|b| u32::from_le_bytes(*b))
                        .collect();
                    if !except.is_sorted_by(|a, b| a < b) {
                        return Err(BAD);
                    }
                    let vote = Vote {
                        digest: *digest,
                        except,
                    };
                    if kind == 1 {
                        Self::Echo { lane, seq, vote }
                    } else {
                        Self::Ready { lane, seq, vote }
                    }
                }
                3 if count == quorum.nodes() => {
                    let (lanes, rest) = bytes.split_at_checked(count * 8).ok_or(BAD)?;
                    bytes = rest;
                    Self::Progress(
                        lanes
                            .as_chunks()
                            .0
                            .iter()
                            .map(|b| u64::from_le_bytes(*b))
                            .collect(),
                    )
                }
                4 => Self::Ask {
                    lane,
                    seq,
                    count: count as u32,
                },
                _ => return Err(BAD),
            });
        }
        Ok(out)
    }
}

/// Send encoded vote messages, at most a full outbox.
pub fn send_votes(stream: &mut TcpStream, link: &mut Link, body: &[u8]) -> io::Result<()> {
    debug_assert!(body.len() <= MAX_VOTES_LEN);
    let tag = link.tag(&VOTES.hash(body));
    super::log::write_all_parts(stream, &[&(body.len() as u32).to_le_bytes(), body, &tag])
}

/// Receive one message of votes into `buf`.
pub fn receive_votes(
    stream: &mut TcpStream,
    link: &mut Link,
    buf: &mut Vec<u8>,
    stopped: impl Fn() -> bool,
) -> Result<(), LaneError> {
    let mut len = [0u8; 4];
    read_start(stream, &mut len, stopped)?;
    let len = u32::from_le_bytes(len) as usize;
    if len > MAX_VOTES_LEN {
        return Err(LaneError::Invalid("vote message is too long"));
    }
    buf.resize(len, 0);
    stream.read_exact(buf)?;
    let mut tag = [0u8; 16];
    stream.read_exact(&mut tag)?;
    link.check(&VOTES.hash(buf), &tag)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::TcpListener;

    #[test]
    fn vote_messages_round_trip_and_damage_is_refused() {
        let q = Quorum::new(4).unwrap();
        let vote = Vote {
            digest: [7; 32],
            except: vec![1, 5, 900],
        };
        let all = vec![
            VoteMsg::Echo {
                lane: 3,
                seq: 9,
                vote: vote.clone(),
            },
            VoteMsg::Ready {
                lane: 0,
                seq: u64::MAX,
                vote: Vote {
                    except: vec![],
                    ..vote.clone()
                },
            },
            VoteMsg::Progress(vec![1, 2, 3, 4]),
            VoteMsg::Ask {
                lane: 2,
                seq: 77,
                count: 7,
            },
        ];
        let mut bytes = Vec::new();
        all.iter().for_each(|m| m.write(&mut bytes));
        assert_eq!(VoteMsg::read_all(&bytes, q).unwrap(), all);
        for cut in 1..bytes.len() {
            if let Ok(some) = VoteMsg::read_all(&bytes[..cut], q) {
                assert!(all.starts_with(&some));
            }
        }
        let mut unsorted = Vec::new();
        VoteMsg::Echo {
            lane: 0,
            seq: 0,
            vote: Vote {
                except: vec![5, 5],
                ..vote
            },
        }
        .write(&mut unsorted);
        assert!(VoteMsg::read_all(&unsorted, q).is_err());
        VoteMsg::Ask {
            lane: 4,
            seq: 0,
            count: 7,
        }
        .write(&mut Vec::new());
        assert!(
            VoteMsg::read_all(&[4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], q).is_err(),
            "no lane 4"
        );
    }

    fn connect(
        dial_secret: [u8; 32],
        accept_secret: [u8; 32],
    ) -> (Result<(Peer, u64), LaneError>, Result<Peer, LaneError>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        let dialer =
            std::thread::spawn(move || dial(address, Role::Votes, (1, 0), &dial_secret, 2));
        let (mut stream, _) = listener.accept().unwrap();
        let hello = Hello::read(&mut stream).unwrap();
        assert_eq!((hello.role, hello.from, hello.to), (Role::Votes, 1, 0));
        let accepted = accept(stream, &hello, &accept_secret, 2, 42);
        (dialer.join().unwrap(), accepted)
    }

    #[test]
    fn handshake_needs_the_shared_secret_and_messages_cannot_be_replayed() {
        let (dialed, accepted) = connect([1; 32], [2; 32]);
        assert!(dialed.is_err() && accepted.is_err(), "wrong secret");

        let (dialed, accepted) = connect([1; 32], [1; 32]);
        let ((mut out, info), mut inn) = (dialed.unwrap(), accepted.unwrap());
        assert_eq!(info, 42);
        let mut buf = Vec::new();
        send_votes(&mut out.stream, &mut out.send, b"first").unwrap();
        receive_votes(&mut inn.stream, &mut inn.receive, &mut buf, || false).unwrap();
        assert_eq!(buf, b"first");
        out.send.count = 1;
        send_votes(&mut out.stream, &mut out.send, b"first").unwrap();
        let again = receive_votes(&mut inn.stream, &mut inn.receive, &mut buf, || false);
        assert!(again.is_err(), "a repeated message must not pass");

        let (dialed, _accepted) = connect([1; 32], [1; 32]);
        let mut other = dialed.unwrap().0;
        assert_ne!(
            other.send.key, out.send.key,
            "every connection has its own keys"
        );
        assert_ne!(other.send.key, other.receive.key);
        assert_ne!(other.send.tag(&[0; 32]), other.send.tag(&[0; 32]));
    }
}
