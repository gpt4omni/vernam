//! Bounded, non-authoritative catch-up cache. The committed snapshot always
//! determines the mining tip. The cache contains only public gossip payloads.

use super::{
    NetworkDifficultyController, PUBLIC_MINING_MIN_DIFF_DEVNET, TestnetState, VernamAddress,
    compute_public_mining_challenge, compute_public_mining_pow_digest, hex_encode, json_escape,
    parse_hex_32, parse_json_str, parse_json_u64,
};
use std::collections::VecDeque;

const HISTORY_FILE: &str = "mining_history.bin";
const MAX_PROOFS: usize = 256;
const MAX_PROOF_BYTES: usize = 512;

pub(super) fn proof_json(
    height: u64,
    challenge: &[u8; 32],
    prev: &[u8; 32],
    payout: &str,
    nonce: u64,
    difficulty: u64,
    timestamp: u64,
) -> String {
    format!(
        concat!(
            "{{\"height\":{},\"challenge_hex\":\"{}\",\"prev_work_hash\":\"{}\",",
            "\"payout_address\":\"{}\",\"nonce\":{},\"required_diff\":{},",
            "\"solve_timestamp_secs\":{}}}"
        ),
        height,
        hex_encode(challenge),
        hex_encode(prev),
        json_escape(payout),
        nonce,
        difficulty,
        timestamp,
    )
}

#[derive(Debug)]
struct Proof {
    height: u64,
    prev: [u8; 32],
    hash: [u8; 32],
    payout: String,
    timestamp: u64,
    body: String,
}

impl Proof {
    fn parse(body: &str, chain_id: u64) -> Option<Self> {
        if body.len() > MAX_PROOF_BYTES {
            return None;
        }
        let height = parse_json_u64(body, "height")?;
        let prev = parse_hex_32(&parse_json_str(body, "prev_work_hash")?)?;
        let payout = parse_json_str(body, "payout_address")?;
        let (_, address) = VernamAddress::from_bech32m(&payout).ok()?;
        let nonce = parse_json_u64(body, "nonce")?;
        let difficulty = parse_json_u64(body, "required_diff")?;
        let ts = parse_json_u64(body, "solve_timestamp_secs")?;
        if (height == 0 && prev != [0; 32])
            || address.as_bytes() == &[0; 32]
            || difficulty < PUBLIC_MINING_MIN_DIFF_DEVNET
        {
            return None;
        }
        // Recompute the challenge from the local chain and allow exactly the
        // public fields in the canonical format, never a raw request body.
        let challenge = compute_public_mining_challenge(chain_id, height, &prev);
        let canonical = proof_json(height, &challenge, &prev, &payout, nonce, difficulty, ts);
        if canonical != body {
            return None;
        }
        let hash = compute_public_mining_pow_digest(&challenge, &payout, ts, nonce);
        NetworkDifficultyController::meets_target(&hash, difficulty).then_some(Self {
            height,
            prev,
            hash,
            payout,
            timestamp: ts,
            body: canonical,
        })
    }

    fn ends_at(&self, next_height: u64, tip: &[u8; 32]) -> bool {
        self.height.checked_add(1) == Some(next_height) && self.hash == *tip
    }
}

#[derive(Debug, Default)]
pub(super) struct MiningHistory(VecDeque<Proof>);

impl MiningHistory {
    fn matches_tip(&self, next_height: u64, tip: &[u8; 32]) -> bool {
        self.0.back().is_some_and(|p| p.ends_at(next_height, tip))
    }

    fn push(&mut self, proof: Proof) {
        if !self.matches_tip(proof.height, &proof.prev) {
            // A missed write must never splice different chain segments together.
            self.0.clear();
        }
        if self.0.len() == MAX_PROOFS {
            self.0.pop_front();
        }
        self.0.push_back(proof);
    }

    fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.0.len() * (MAX_PROOF_BYTES + 1));
        for proof in &self.0 {
            out.extend_from_slice(proof.body.as_bytes());
            out.push(b'\n');
        }
        out
    }

    fn decode(bytes: &[u8], chain_id: u64, next_height: u64, tip: &[u8; 32]) -> Option<Self> {
        if bytes.len() > (MAX_PROOF_BYTES + 1) * MAX_PROOFS {
            return None;
        }
        let mut history = Self::default();
        for line in std::str::from_utf8(bytes)
            .ok()?
            .strip_suffix('\n')?
            .split('\n')
        {
            let proof = Proof::parse(line, chain_id)?;
            if history.0.len() >= MAX_PROOFS
                || (!history.0.is_empty() && !history.matches_tip(proof.height, &proof.prev))
            {
                return None;
            }
            history.0.push_back(proof);
        }
        history.matches_tip(next_height, tip).then_some(history)
    }
}

impl TestnetState {
    /// Call only after a successful snapshot commit. A cache failure cannot
    /// invalidate an accepted block or cause it to be applied twice.
    pub(super) fn remember_mined_proof(&mut self, body: String) {
        let Some(proof) = Proof::parse(&body, self.chain_id)
            .filter(|p| p.ends_at(self.public_mining_height, &self.prev_work_hash))
        else {
            self.mining_history = MiningHistory::default();
            self.last_persist_error = Some("mining proof does not match committed tip".into());
            return;
        };
        self.mining_history.push(proof);
        if let Some(store) = self.store.as_mut()
            && let Err(err) = store.save_aux_blob(HISTORY_FILE, &self.mining_history.encode())
        {
            self.last_persist_error = Some(format!("save {HISTORY_FILE}: {err}"));
        }
    }

    pub(super) fn restore_mining_history(&mut self) {
        self.mining_history = MiningHistory::default();
        let Some(store) = &self.store else { return };
        match store.load_aux_blob(HISTORY_FILE) {
            Ok(None) => {}
            Ok(Some(bytes)) => {
                if let Some(history) = MiningHistory::decode(
                    &bytes,
                    self.chain_id,
                    self.public_mining_height,
                    &self.prev_work_hash,
                ) {
                    // Only restore metadata from a validated suffix ending at the committed
                    // tip. Never apply balances, difficulty samples or blocks a second time.
                    self.recent_public_miners.clear();
                    let start = history
                        .0
                        .len()
                        .saturating_sub(super::PUBLIC_MINING_ANTI_CARTEL_WINDOW);
                    for proof in history.0.iter().skip(start) {
                        self.last_public_mining_ts =
                            self.last_public_mining_ts.max(proof.timestamp);
                        self.record_recent_public_miner(
                            proof.payout.to_ascii_lowercase(),
                            proof.timestamp,
                        );
                    }
                    self.mining_history = history;
                } else {
                    self.last_persist_error =
                        Some(format!("ignored stale or invalid {HISTORY_FILE}"));
                }
            }
            Err(err) => self.last_persist_error = Some(format!("load {HISTORY_FILE}: {err}")),
        }
    }

    pub(super) fn mined_proof(&self, height: u64) -> Option<String> {
        let history = &self.mining_history;
        if !history.matches_tip(self.public_mining_height, &self.prev_work_hash) {
            return None;
        }
        let offset = height.checked_sub(history.0.front()?.height)?;
        Some(history.0.get(usize::try_from(offset).ok()?)?.body.clone())
    }
}

#[cfg(test)]
mod tests {
    use super::super::{HttpRequest, Network, TestnetConfig, TestnetServer, now_unix_secs};
    use super::*;
    use std::sync::{Arc, Mutex};

    fn solved(height: u64, prev: [u8; 32], ts: u64) -> Proof {
        let chain_id = Network::Testnet.chain_id();
        let challenge = compute_public_mining_challenge(chain_id, height, &prev);
        let payout = VernamAddress::from_bytes([42; 32]).to_bech32m(Network::Testnet);
        let diff = PUBLIC_MINING_MIN_DIFF_DEVNET;
        let nonce = (0..100_000)
            .find(|n| {
                let digest = compute_public_mining_pow_digest(&challenge, &payout, ts, *n);
                NetworkDifficultyController::meets_target(&digest, diff)
            })
            .unwrap();
        let body = proof_json(height, &challenge, &prev, &payout, nonce, diff, ts);
        Proof::parse(&body, chain_id).unwrap()
    }

    #[test]
    fn only_contiguous_public_proofs_ending_at_the_snapshot_are_restored() {
        let a = solved(0, [0; 32], 100);
        let b = solved(1, a.hash, 101);
        let fork = solved(0, [0; 32], 102);
        let gap = solved(2, a.hash, 103);
        let chain = Network::Testnet.chain_id();
        let pair = |x: &Proof, y: &Proof| format!("{}\n{}\n", x.body, y.body).into_bytes();
        let bytes = pair(&a, &b);
        assert!(MiningHistory::decode(&bytes, chain, 2, &b.hash).is_some());
        assert!(MiningHistory::decode(&bytes, chain, 3, &b.hash).is_none());
        assert!(MiningHistory::decode(&bytes, chain, 2, &a.hash).is_none());
        assert!(MiningHistory::decode(&bytes, chain + 1, 2, &b.hash).is_none());
        assert!(MiningHistory::decode(&pair(&fork, &b), chain, 2, &b.hash).is_none());
        assert!(MiningHistory::decode(&pair(&a, &gap), chain, 3, &gap.hash).is_none());
        let extra = a.body.replace('}', ",\"unexpected\":true}");
        assert!(Proof::parse(&extra, chain).is_none());
    }

    #[test]
    fn history_evicts_oldest_proof_at_capacity() {
        let mut history = MiningHistory::default();
        let mut prev = [0; 32];
        for h in 0..=MAX_PROOFS as u64 {
            let proof = solved(h, prev, 100 + h);
            prev = proof.hash;
            history.push(proof);
        }
        assert_eq!(history.0.len(), MAX_PROOFS);
        assert_eq!(history.0.front().unwrap().height, 1);
        let bytes = history.encode();
        let chain = Network::Testnet.chain_id();
        let next = MAX_PROOFS as u64 + 1;
        assert!(MiningHistory::decode(&bytes, chain, next, &prev).is_some());
    }

    #[test]
    fn accepted_proof_survives_restart_without_reapplying_the_block() {
        let dir = std::env::temp_dir().join(format!(
            "vrnm-history-{}-{}",
            std::process::id(),
            crate::field::random_field_elem()
        ));
        std::fs::create_dir(&dir).unwrap();
        let cfg = TestnetConfig {
            data_dir: Some(dir.clone()),
            ..TestnetConfig::default()
        };
        let proof;
        {
            let state = Arc::new(Mutex::new(TestnetState::new(cfg.clone()).unwrap()));
            // Creating durable state can outlast the initial solve window on a slow builder.
            proof = solved(0, [0; 32], now_unix_secs());
            let resp = TestnetServer::route_request(
                &state,
                &HttpRequest::post_json("/p2p/mined_block", &proof.body),
            );
            assert_eq!(resp.status_code, 200, "{}", resp.body);
            assert!(dir.join(HISTORY_FILE).is_file());
        }
        {
            let mut restored = TestnetState::new(cfg).unwrap();
            assert_eq!(restored.mined_proof(0).as_ref(), Some(&proof.body));
            assert_eq!(restored.mined_proof(1), None);
            assert_eq!(restored.public_mining_height, 1);
            assert_eq!(restored.prev_work_hash, proof.hash);
            assert_eq!(restored.last_public_mining_ts, proof.timestamp);
            assert_eq!(restored.recent_public_miners.len(), 1);
            assert_eq!(
                restored.recent_public_miners[0],
                (proof.payout.to_ascii_lowercase(), proof.timestamp)
            );
            restored.prev_work_hash = [0; 32];
            assert_eq!(restored.mined_proof(0), None);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}
