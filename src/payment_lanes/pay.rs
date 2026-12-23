//! Pays from a wallet: opens a session for exactly these payments, and signs them as one run.

use std::net::SocketAddr;
use std::time::{Duration, Instant};

use super::cli::today;
use super::quorum::Quorum;
use super::run::{SenderKeys, session_key_root};
use super::{LaneClient, Reply, ReplyStatus};
use crate::field::{fill_os_random, zeroize_slice};
use crate::ots_session::{
    SESSION_DELEGATION_VERSION, SessionDelegationCert, SessionDelegationHeader, SessionLane,
};
use crate::ots_wal::OtsKeystoreWal;

/// What to pay, and from where.
pub struct Order {
    /// The account to pay from. It belongs to the wallet, or to nobody yet.
    pub account: u16,
    /// Recipient and amount of each payment.
    pub payments: Vec<(u16, u64)>,
    /// Fee for each payment.
    pub fee: u32,
}

fn done(reply: Reply) -> Result<String, String> {
    match reply.status {
        ReplyStatus::Applied => Ok(reply.text),
        ReplyStatus::Refused => Err(format!("refused: {}", reply.text)),
        ReplyStatus::Held => Err(format!(
            "too few nodes could confirm the payments, so the money is reserved but not moved ({})",
            reply.text
        )),
    }
}

/// Pay `order` through `nodes`, listed by ID. Uses up one of the wallet's one-time signatures. Returns
/// the place in the lane once 3 of 4 nodes agreed.
pub fn pay(
    wallet: &mut OtsKeystoreWal,
    nodes: &[SocketAddr],
    order: &Order,
) -> Result<String, String> {
    let quorum = Quorum::new(nodes.len()).ok_or("a network has 4 to 16 nodes")?;
    let lane = usize::from(order.account) % nodes.len();
    let total = order.payments.iter().try_fold(0u64, |sum, (_, amount)| {
        sum.checked_add(*amount)?.checked_add(u64::from(order.fee))
    });
    let total = total.ok_or("the payments add up to too much")?;

    // Find out who is there before using up a signature.
    let mut clients: Vec<Option<LaneClient>> = nodes
        .iter()
        .map(|&node| LaneClient::connect(node).ok())
        .collect();
    if clients[lane].is_none() {
        return Err(format!(
            "node {lane} at {} does not answer. It leads the lane of account {}, so the account has to wait for it",
            nodes[lane], order.account
        ));
    }
    if clients.iter().flatten().count() < quorum.strong() {
        return Err(format!(
            "fewer than {} nodes answer, so nothing can be agreed",
            quorum.strong()
        ));
    }

    let mut secret = [0u8; 36];
    fill_os_random(&mut secret);
    let session = u32::from_le_bytes(*secret.last_chunk().expect("36 bytes"));
    let chain_id = wallet.network().chain_id();
    let keys = SenderKeys::derive(
        secret.first_chunk().expect("36 bytes"),
        chain_id,
        session,
        nodes.len(),
    );
    zeroize_slice(&mut secret);
    let mut run = Vec::new();
    keys.sign_run(0, order.fee, &order.payments, &mut run)
        .map_err(|e| e.to_string())?;
    // The session is good for these payments and nothing else.
    let header = SessionDelegationHeader {
        version: SESSION_DELEGATION_VERSION,
        chain_id,
        shard_id: 0,
        epoch_start: 0,
        epoch_end: today() + 1,
        max_spend_cap: total,
        max_seq: order.payments.len() as u64,
        allowed_lane: SessionLane::Express,
        owner_address: wallet.address(),
        session_key_root: session_key_root(session, &keys.commitments()),
        owner_account_idx: Some(u32::from(order.account)),
    };
    let cert =
        SessionDelegationCert::sign_offline(wallet, header, None).map_err(|e| e.to_string())?;

    let ask = |client: &mut LaneClient,
               send: &dyn Fn(&mut LaneClient) -> Result<(), super::LaneError>| {
        send(client)
            .and_then(|()| client.receive())
            .map_err(|e| e.to_string())
            .and_then(done)
    };
    let home = clients[lane].as_mut().expect("checked above");
    ask(home, &|c| c.open(0, session, &keys.commitments(), &cert))?;
    let mut ready = 0;
    let mut problem = String::new();
    for (node, client) in clients.iter_mut().enumerate() {
        let Some(client) = client else { continue };
        // Another node may learn of the session a moment later than the one that leads the lane.
        let deadline = Instant::now() + Duration::from_secs(5);
        loop {
            match ask(client, &|c| {
                c.give_key(0, lane, session, keys.node_key(node))
            }) {
                Ok(_) => ready += 1,
                Err(_) if Instant::now() < deadline => {
                    std::thread::sleep(Duration::from_millis(20));
                    continue;
                }
                Err(e) => problem = format!("node {node}: {e}"),
            }
            break;
        }
    }
    if ready < quorum.strong() {
        return Err(format!(
            "only {ready} nodes took their key, so nothing was paid ({problem})"
        ));
    }
    let home = clients[lane].as_mut().expect("checked above");
    ask(home, &|c| c.submit(1, &run))
}
