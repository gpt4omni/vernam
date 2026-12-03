//! Ring 3: Deterministic Byzantine Network Scheduler & 3-Regime Adversarial Fuzzer
//! (`tests/nest_fuzz_byzantine.rs`).
//!
//! Models a deterministic discrete-event network queue supporting message reorder,
//! drop, duplication, partition, eclipse, and rushing-adversary reveal ordering
//! across committee sizes `N in {4, 7, 10, 16}`:
//! - Regime 1 (`f = 1` & `f = (N - 1)/3` BFT Boundary): BftCluster, FinalityGuard,
//!   VernamBeacon, DynamicQuorum.
//! - Regime 2 (`f = N - 1` Dishonest Majority): SPDZ active 1-vern tamper, corrupt
//!   Beaver triples, rushing openings, quorum-signed supply inflation -> SafetyFreeze
//!   -> GlassBreakCoordinator honest-minority reconstitution with 0 coins lost/inflated.
//! - Regime 3 (PoP Mining Timing & Replay Adversary): commit-after-beacon, duplicate
//!   page/triple digests, fake liveness / unauthenticated spam, unauthorized pairings.

use std::collections::{BTreeMap, BTreeSet};

use vernam_primitives::field as kfield;

use vernam_rs::bft::{BftCluster, BftConfig, BinaryTx};
use vernam_rs::dynamic_quorum::{
    COMPILER_GCCRS, COMPILER_MRUSTC, COMPILER_RUSTC_CRANELIFT, COMPILER_RUSTC_LLVM,
    CPU_ISA_AARCH64, CPU_ISA_POWERPC64, CPU_ISA_RISCV64, CPU_ISA_X86_64,
    OS_FAMILY_FREEBSD, OS_FAMILY_LINUX, OS_FAMILY_MACOS, OS_FAMILY_OPENBSD,
    QuorumDiversityPolicy, QuorumDiversityProfile, compute_bft_params, split_secret,
    verify_committee_shares,
};
use vernam_rs::entropy_beacon::{
    BeaconConfig, IcChallenge, IcResponse, OtpChannelKey, PairwiseConsistencyCheck, RecoveryShare,
    SecretReveal, ShareEnvelope, VernamBeacon,
};
use vernam_rs::epoch_ratchet::EpochRatchetEngine;
use vernam_rs::glass_break::{
    ForkChoiceWinner, GlassBreakCoordinator, GlassBreakState, RecoveryCandidate,
    UniversalFraudCert,
};
use vernam_rs::pop_mining::{
    AuthenticatedBeaconPopSubmission, AuthenticatedPopCommitment, AuthenticatedPopSubmission,
    BeaconPairingSchedule, BilateralDeliveryReceipt, MinedPadBatch, PeerReceiptKey,
    PopAuditPolicy, PopAuditor, PopEpochCoordinator, PopError, PopMiner,
    PopPreBeaconCommitWindow, PopReplayRegistry, PopTransportProvenance,
};
use vernam_rs::protocol_bridge::{
    Sha3StateHash256, UnifiedTxAuthVerifier, bridge_state_fraud_to_safety_fraud,
    bridge_state_fraud_to_universal_cert, handover_spdz_for_glass_break_plan,
};
use vernam_rs::safety_finality::{
    BlockHeader, EquivocationProof, FinalityGuard, FraudAction, FraudProof,
    GENESIS_HEADER_HASH, HashOtsValidatorKey, QuorumCertificate, SubjectiveCheckpoint,
    ValidatorAuthRegistry, ValidatorVoteSig, VotePhase, bft_quorum_size,
};
use vernam_rs::spdz_mpc::{
    ItCwCommitmentScheme, SpdzCommitteeConfig, SpdzProtocolEngine,
};
use vernam_rs::state_validity::{
    DeterministicStateEngine, TxKind, ValidatedTx,
};
use vernam_rs::tokenomics::{MAX_SUPPLY, TokenomicsEngine};

// ============================================================================
// Deterministic PRNG & Discrete-Event Byzantine Network Scheduler
// ============================================================================

#[derive(Clone)]
struct Xoshiro256StarStar {
    s: [u64; 4],
}

impl Xoshiro256StarStar {
    fn from_seed(mut seed: u64) -> Self {
        let mut s = [0u64; 4];
        for slot in &mut s {
            seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            *slot = z ^ (z >> 31);
        }
        Self { s }
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        let result = self.s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        result
    }

    #[inline]
    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound.max(1)
    }

    #[inline]
    fn next_nonzero_field(&mut self) -> u128 {
        loop {
            let v = kfield::reduce(((self.next_u64() as u128) << 64) | (self.next_u64() as u128));
            if v != 0 {
                return v;
            }
        }
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.next_usize(i + 1);
            slice.swap(i, j);
        }
    }
}

fn scaled_iters(default_iters: usize, divisor: usize, min_iters: usize) -> usize {
    match std::env::var("VRNM_FUZZ_ITERS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&v| v > 0)
    {
        Some(n) => (n / divisor.max(1)).max(min_iters),
        None => default_iters,
    }
}

#[derive(Clone, Debug)]
struct NetEnvelope<M> {
    deliver_tick: u64,
    seq: u64,
    from: usize,
    to: usize,
    payload: M,
}

#[derive(Clone, Debug)]
struct FaultProfile {
    drop_bps: u16,
    dup_bps: u16,
    max_delay_ticks: u64,
    partition_a: BTreeSet<usize>,
    partition_b: BTreeSet<usize>,
    eclipsed_node: Option<usize>,
    rushing_adversaries: BTreeSet<usize>,
}

impl Default for FaultProfile {
    fn default() -> Self {
        Self {
            drop_bps: 0,
            dup_bps: 0,
            max_delay_ticks: 8,
            partition_a: BTreeSet::new(),
            partition_b: BTreeSet::new(),
            eclipsed_node: None,
            rushing_adversaries: BTreeSet::new(),
        }
    }
}

/// Deterministic discrete-event network queue modeling reorder, drop, duplicate,
/// network partition, eclipse, and rushing-adversary reveal ordering.
struct ByzantineNetScheduler<M: Clone> {
    rng: Xoshiro256StarStar,
    now: u64,
    next_seq: u64,
    faults: FaultProfile,
    queue: Vec<NetEnvelope<M>>,
    rushing_buffer: Vec<NetEnvelope<M>>,
    dropped_count: usize,
    duplicated_count: usize,
    delivered_count: usize,
}

impl<M: Clone> ByzantineNetScheduler<M> {
    fn new(seed: u64, faults: FaultProfile) -> Self {
        Self {
            rng: Xoshiro256StarStar::from_seed(seed),
            now: 0,
            next_seq: 0,
            faults,
            queue: Vec::new(),
            rushing_buffer: Vec::new(),
            dropped_count: 0,
            duplicated_count: 0,
            delivered_count: 0,
        }
    }

    fn is_blocked_by_topology(&self, from: usize, to: usize) -> bool {
        if let Some(victim) = self.faults.eclipsed_node {
            if (from == victim && !self.faults.rushing_adversaries.contains(&to))
                || (to == victim && !self.faults.rushing_adversaries.contains(&from))
            {
                return true;
            }
        }
        if !self.faults.partition_a.is_empty() && !self.faults.partition_b.is_empty() {
            let a_to_b =
                self.faults.partition_a.contains(&from) && self.faults.partition_b.contains(&to);
            let b_to_a =
                self.faults.partition_b.contains(&from) && self.faults.partition_a.contains(&to);
            if a_to_b || b_to_a {
                return true;
            }
        }
        false
    }

    fn send(&mut self, from: usize, to: usize, payload: M) {
        if self.is_blocked_by_topology(from, to) {
            self.dropped_count += 1;
            return;
        }
        if self.faults.drop_bps > 0 && (self.rng.next_u64() % 10_000) < (self.faults.drop_bps as u64)
        {
            self.dropped_count += 1;
            return;
        }
        let delay = if self.faults.max_delay_ticks == 0 {
            0
        } else {
            self.rng.next_u64() % (self.faults.max_delay_ticks + 1)
        };
        let env = NetEnvelope {
            deliver_tick: self.now + delay,
            seq: self.next_seq,
            from,
            to,
            payload: payload.clone(),
        };
        self.next_seq += 1;

        if self.faults.rushing_adversaries.contains(&from) {
            self.rushing_buffer.push(env.clone());
        } else {
            self.queue.push(env.clone());
        }

        if self.faults.dup_bps > 0 && (self.rng.next_u64() % 10_000) < (self.faults.dup_bps as u64) {
            let dup = NetEnvelope {
                deliver_tick: self.now + delay + 1 + (self.rng.next_u64() % 4),
                seq: self.next_seq,
                from,
                to,
                payload,
            };
            self.next_seq += 1;
            self.duplicated_count += 1;
            if self.faults.rushing_adversaries.contains(&from) {
                self.rushing_buffer.push(dup);
            } else {
                self.queue.push(dup);
            }
        }
    }

    /// Release all honest messages first (with deterministic reordering), then release
    /// buffered rushing-adversary messages so adversaries always act AFTER observing
    /// honest reveals.
    fn drain_all_rushing_last(&mut self) -> Vec<NetEnvelope<M>> {
        self.queue.sort_by_key(|e| (e.deliver_tick, e.seq));
        let mut honest_out = Vec::with_capacity(self.queue.len());
        honest_out.append(&mut self.queue);
        self.rng.shuffle(&mut honest_out);

        let mut adv_out = Vec::with_capacity(self.rushing_buffer.len());
        adv_out.append(&mut self.rushing_buffer);
        self.rng.shuffle(&mut adv_out);

        honest_out.extend(adv_out);
        self.delivered_count += honest_out.len();
        honest_out
    }
}

fn empty_vote_sig(validator_id: u64) -> ValidatorVoteSig {
    ValidatorVoteSig {
        validator_id,
        ots_sig_bytes: Vec::new(),
        uss_tag: None,
    }
}

fn make_diverse_profile(idx: usize) -> QuorumDiversityProfile {
    let os_list = [
        OS_FAMILY_LINUX,
        OS_FAMILY_FREEBSD,
        OS_FAMILY_OPENBSD,
        OS_FAMILY_MACOS,
    ];
    let isa_list = [
        CPU_ISA_X86_64,
        CPU_ISA_AARCH64,
        CPU_ISA_RISCV64,
        CPU_ISA_POWERPC64,
    ];
    let comp_list = [
        COMPILER_RUSTC_LLVM,
        COMPILER_RUSTC_CRANELIFT,
        COMPILER_GCCRS,
        COMPILER_MRUSTC,
    ];
    QuorumDiversityProfile {
        os_family: os_list[idx % 4],
        cpu_isa: isa_list[idx % 4],
        compiler_lineage: comp_list[idx % 4],
        asn: 64_500 + (idx as u32),
        geo_cell_id: (idx as u16) + 1,
    }
}

fn make_committee_keys(
    n: usize,
    id_offset: u64,
    seed_tag: u8,
) -> (Vec<HashOtsValidatorKey>, ValidatorAuthRegistry) {
    let mut reg = ValidatorAuthRegistry::new();
    let mut keys = Vec::with_capacity(n);
    for i in 0..n {
        let vid = id_offset + (i as u64);
        let mut seed = [0u8; 32];
        seed[0] = (vid & 0xFF) as u8;
        seed[1] = seed_tag;
        seed[2] = ((vid >> 8) & 0xFF) as u8;
        let k = HashOtsValidatorKey::from_seed_with_height(vid, seed, 6);
        reg.register_public_key(k.public_key());
        keys.push(k);
    }
    (keys, reg)
}

fn make_header(
    shard_id: u16,
    height: u64,
    epoch: u64,
    view: u64,
    proposer_id: u64,
    prev_header_hash: [u8; 32],
    state_tag: u8,
    total_minted: u64,
    total_burned: u64,
) -> BlockHeader {
    BlockHeader {
        shard_id,
        height,
        epoch,
        view,
        proposer_id,
        prev_header_hash,
        tx_root: [state_tag; 32],
        state_root: [state_tag.wrapping_add(1); 32],
        validator_set_root: [0x22u8; 32],
        nullifier_root: [state_tag.wrapping_add(2); 32],
        total_minted,
        total_burned,
        circulating_supply: total_minted.saturating_sub(total_burned),
        timestamp_secs: height,
    }
}

fn sign_qc(
    header: &BlockHeader,
    phase: VotePhase,
    signer_indices: &[usize],
    keys: &[HashOtsValidatorKey],
) -> QuorumCertificate {
    let msg = header.vote_sign_bytes(phase);
    let sigs: Vec<ValidatorVoteSig> = signer_indices
        .iter()
        .map(|&idx| keys[idx].sign_message(&msg))
        .collect();
    QuorumCertificate {
        height: header.height,
        view: header.view,
        phase,
        header_hash: header.header_hash(),
        signatures: sigs,
    }
}

// ============================================================================
// REGIME 1: f = 1 & f = (N - 1)/3 BFT Boundary Across N in {4, 7, 10, 16}
// ============================================================================

#[test]
fn fuzz_byzantine_regime1_bft_finality_quorum_and_beacon() {
    let committee_sizes = [4usize, 7, 10, 16];
    let mut rng = Xoshiro256StarStar::from_seed(0xB7F1_0001_CAFE_BEEF);
    let quorum_checks = scaled_iters(400, 25, 40);

    // 1a. 100% Honest Quorum Intersection + DynamicQuorum Shamir share verification across N in {4,7,10,16}.
    for &n in &committee_sizes {
        let params = compute_bft_params(n).expect("valid BFT params");
        let f = params.max_faults;
        let q = params.threshold;
        assert_eq!(f, (n - 1) / 3);
        assert_eq!(q, bft_quorum_size(n));
        assert!(2 * q >= n + f + 1, "quorum intersection violated for N={n}");

        let all_ids: Vec<u64> = (1..=(n as u64)).collect();
        let byz_set: BTreeSet<u64> = all_ids[..f].iter().copied().collect();

        for _ in 0..quorum_checks {
            let mut perm_a = all_ids.clone();
            let mut perm_b = all_ids.clone();
            rng.shuffle(&mut perm_a);
            rng.shuffle(&mut perm_b);
            let qa: BTreeSet<u64> = perm_a[..q].iter().copied().collect();
            let qb: BTreeSet<u64> = perm_b[..q].iter().copied().collect();
            let inter: Vec<u64> = qa.intersection(&qb).copied().collect();
            assert!(inter.len() >= f + 1, "intersection < f+1 for N={n}");
            let honest_inter = inter.iter().filter(|id| !byz_set.contains(id)).count();
            assert!(
                honest_inter >= 1,
                "zero honest validators in quorum intersection for N={n}, f={f}"
            );
        }

        // DynamicQuorum Shamir polynomial consistency check: 1 tampered share caught!
        let secret = rng.next_nonzero_field();
        let shares = split_secret(secret, f + 1, &all_ids).expect("split_secret");
        let ok_rep = verify_committee_shares(&shares, f + 1).expect("honest verify");
        assert!(ok_rep.is_consistent && ok_rep.suspected_validators.is_empty());

        let mut tampered = shares.clone();
        tampered[0] = tampered[0].with_y(kfield::add_mod(tampered[0].y(), 1));
        let bad_rep = verify_committee_shares(&tampered, f + 1).expect("tampered verify");
        assert!(
            !bad_rep.is_consistent,
            "1-share tamper must break degree consistency for N={n}"
        );
    }

    // 1b. FinalityGuard under f=1 and f=(N-1)/3 equivocation, reordered/duplicated delivery,
    //     partitioned forks, and false-slashing attempts across N in {4, 7, 10, 16}.
    for (ci, &n) in committee_sizes.iter().enumerate() {
        let f = (n - 1) / 3;
        let q = bft_quorum_size(n);
        let (keys, reg) = make_committee_keys(n, 0, (ci as u8) + 10);
        let committee: BTreeSet<u64> = (0..n as u64).collect();

        let mut guard_a = FinalityGuard::new(n, 0).expect("guard_a");
        guard_a.set_active_committee(committee.clone());
        let mut guard_b = FinalityGuard::new(n, 0).expect("guard_b");
        guard_b.set_active_committee(committee.clone());

        let mut prev_hash = GENESIS_HEADER_HASH;
        let mut minted = 0u64;
        let heights = scaled_iters(12, 800, 4);

        for h in 1..=(heights as u64) {
            let reward = vernam_rs::state_validity::epoch_reward(h);
            minted += reward;
            let hdr_honest = make_header(
                0,
                h,
                h,
                0,
                (h as usize % n) as u64,
                prev_hash,
                h as u8,
                minted,
                0,
            );
            let hdr_fork = make_header(
                0,
                h,
                h,
                0,
                (h as usize % n) as u64,
                prev_hash,
                (h as u8).wrapping_add(99),
                minted,
                0,
            );

            let honest_indices: Vec<usize> = (f..n).collect();
            let qc_honest = sign_qc(&hdr_honest, VotePhase::Commit, &honest_indices[..q], &keys);

            let byz_indices: Vec<usize> = (0..f).collect();
            let qc_fork_insufficient = sign_qc(&hdr_fork, VotePhase::Commit, &byz_indices, &keys);

            let mut faults = FaultProfile::default();
            faults.dup_bps = 3000;
            faults.max_delay_ticks = 6;
            faults.rushing_adversaries = byz_indices.iter().copied().collect();
            let mut net = ByzantineNetScheduler::new(0x1000 + (n as u64) * 100 + h, faults);

            net.send(f, 0, (hdr_honest.clone(), qc_honest.clone()));
            net.send(f, 1, (hdr_honest.clone(), qc_honest.clone()));
            net.send(0, 0, (hdr_fork.clone(), qc_fork_insufficient.clone()));
            net.send(0, 1, (hdr_fork.clone(), qc_fork_insufficient.clone()));

            for env in net.drain_all_rushing_last() {
                let (hdr, qc) = env.payload;
                let guard = if env.to == 0 {
                    &mut guard_a
                } else {
                    &mut guard_b
                };
                let res = guard.check_and_lock_header(&hdr, &qc, &reg);
                if hdr.header_hash() == hdr_fork.header_hash() {
                    assert!(
                        res.is_err(),
                        "insufficient Byzantine fork QC must NEVER finalize (N={n}, h={h})"
                    );
                } else {
                    assert!(
                        res.is_ok(),
                        "honest QC must finalize idempotently (N={n}, h={h}): {res:?}"
                    );
                }
            }

            assert_eq!(
                guard_a.locked_header(h).unwrap().header_hash(),
                guard_b.locked_header(h).unwrap().header_hash(),
                "conflicting finalized headers at height {h} for N={n}"
            );

            // Submit equivocation proof for ONLY f <= (N-1)/3 Byzantine validators:
            // Must slash ONLY Byzantine validators, NEVER freeze L1, and NEVER slash honest!
            if h == 1 {
                for &byz_id in &byz_indices {
                    let sig_a =
                        keys[byz_id].sign_message(&hdr_honest.vote_sign_bytes(VotePhase::Commit));
                    let sig_b =
                        keys[byz_id].sign_message(&hdr_fork.vote_sign_bytes(VotePhase::Commit));
                    let eq = EquivocationProof {
                        validator_id: byz_id as u64,
                        height: h,
                        view_a: 0,
                        view_b: 0,
                        phase: VotePhase::Commit,
                        phase_b: Some(VotePhase::Commit),
                        header_a: hdr_honest.clone(),
                        sig_a,
                        header_b: hdr_fork.clone(),
                        sig_b,
                    };
                    let act = guard_a
                        .submit_fraud_proof(FraudProof::Equivocation(eq), &reg)
                        .expect("valid Byzantine equivocation proof");
                    assert!(
                        matches!(act, FraudAction::SlashValidators { .. }),
                        "<= f equivocation must slash WITHOUT freezing L1 (N={n}, f={f})"
                    );
                }
                assert!(
                    !guard_a.is_safety_frozen(),
                    "L1 must NOT freeze under <= f equivocation (N={n})"
                );

                // Attempt FALSE SLASHING of honest validator `f` using mismatched signature!
                let honest_vid = f as u64;
                let honest_sig =
                    keys[f].sign_message(&hdr_honest.vote_sign_bytes(VotePhase::Commit));
                let fake_eq = EquivocationProof {
                    validator_id: honest_vid,
                    height: h,
                    view_a: 0,
                    view_b: 0,
                    phase: VotePhase::Commit,
                    phase_b: Some(VotePhase::Commit),
                    header_a: hdr_honest.clone(),
                    sig_a: honest_sig.clone(),
                    header_b: hdr_fork.clone(),
                    sig_b: honest_sig,
                };
                assert!(
                    guard_a
                        .submit_fraud_proof(FraudProof::Equivocation(fake_eq), &reg)
                        .is_err(),
                    "forged equivocation proof against honest validator MUST be rejected"
                );
                for hon in f..n {
                    assert!(
                        !guard_a.slashed_equivocators().contains(&(hon as u64)),
                        "honest validator {hon} was falsely slashed!"
                    );
                }
            }

            prev_hash = hdr_honest.header_hash();
        }
    }

    // 1c. BftCluster under offline/partitioned f=1 validators + view changes + quorum sync.
    struct FuzzBftTxAuth;
    impl vernam_rs::safety_finality::TxAuthVerifier for FuzzBftTxAuth {
        fn verify_tx_auth(
            &self,
            tx_bytes: &[u8],
            sender: &[u8],
            auth_proof: &[u8],
        ) -> Result<vernam_rs::safety_finality::Digest32, String> {
            let expected = vernam_rs::safety_finality::domain_digest_256(
                b"VRNM_FUZZ_BFT_AUTH_V1",
                &[sender, tx_bytes],
            );
            if auth_proof != expected.as_slice() {
                return Err("fuzz BFT auth mismatch".to_string());
            }
            Ok(vernam_rs::safety_finality::domain_digest_256(
                b"VRNM_FUZZ_BFT_NULL_V1",
                &[sender, tx_bytes],
            ))
        }
    }

    let bft_cfg = BftConfig::new(4, 1_000).expect("4-validator BFT");
    let mut init_bals = BTreeMap::new();
    for a in 0..8u32 {
        init_bals.insert(a, 100_000);
    }
    let mut cluster = BftCluster::new(bft_cfg, init_bals, 128, 16, 8);
    for a in 0..8u32 {
        cluster.register_account_pubkey(a, a.to_le_bytes().to_vec());
    }
    let mut bft_spent = BTreeSet::new();
    cluster.set_online(3, false).unwrap();
    let mut nonce = 1u64;
    for blk in 0..4 {
        if blk == 2 {
            cluster
                .execute_view_change(1)
                .expect("view change with f=1 offline");
        }
        let sender = (blk % 4) as u32;
        let tx = BinaryTx::new(
            sender,
            ((blk + 1) % 4) as u32,
            500,
            nonce,
            nonce,
        );
        nonce += 1;
        let pk = sender.to_le_bytes();
        let raw = tx.to_bytes();
        let sig = vernam_rs::safety_finality::domain_digest_256(
            b"VRNM_FUZZ_BFT_AUTH_V1",
            &[&pk[..], &raw[..]],
        );
        cluster
            .propose_and_finalize_authenticated_batch(
                vec![tx],
                &[(&pk[..], &sig[..])],
                &FuzzBftTxAuth,
                &mut bft_spent,
            )
            .expect("BftCluster must finalize with f=1 offline");
    }
    cluster.set_online(3, true).unwrap();
    let synced = cluster.sync_validator_from_quorum(3).expect("sync val 3");
    assert_eq!(synced, 4);
    for v in 0..4 {
        assert_eq!(
            cluster.validators[v].ledger.tip_tag,
            cluster.validators[0].ledger.tip_tag,
            "BftCluster validator {v} diverged after partition heal"
        );
    }

    // 1d. VernamBeacon under reordered delivery + f=(N-1)/3 silent withholding dealers across N in {4, 7}.
    for &n in &[4usize, 7usize] {
        let f = (n - 1) / 3;
        let threshold = f + 1;
        let bcfg = BeaconConfig::new(threshold, n).expect("beacon cfg");
        let mut nodes: Vec<VernamBeacon> = (0..n)
            .map(|id| VernamBeacon::new(bcfg, 1, id as u32).expect("beacon node"))
            .collect();

        let mut sks: Vec<Vec<OtpChannelKey>> = (0..n).map(|_| Vec::with_capacity(n)).collect();
        let mut rks: Vec<Vec<OtpChannelKey>> = (0..n).map(|_| Vec::with_capacity(n)).collect();
        for d in 0..n {
            for r in 0..n {
                let (sk, rk) = OtpChannelKey::generate_pair_for_config(&bcfg);
                sks[d].push(sk);
                rks[r].push(rk);
            }
        }

        // Deal commit envelopes through reordered ByzantineNetScheduler.
        let mut env_net: ByzantineNetScheduler<ShareEnvelope> = ByzantineNetScheduler::new(
            0xBEAC_0001 + n as u64,
            FaultProfile {
                dup_bps: 0,
                max_delay_ticks: 10,
                rushing_adversaries: (0..f).collect(),
                ..Default::default()
            },
        );
        for d in 0..n {
            let refs: Vec<(u32, &OtpChannelKey)> =
                (0..n).map(|r| (r as u32, &sks[d][r])).collect();
            let secret = rng.next_nonzero_field();
            let envs = nodes[d]
                .generate_commit_envelopes_with_secret(secret, &refs)
                .expect("deal beacon envelopes");
            for (r, env) in envs.into_iter().enumerate() {
                env_net.send(d, r, env);
            }
        }
        for msg in env_net.drain_all_rushing_last() {
            nodes[msg.to]
                .receive_commit_envelope(&msg.payload, &rks[msg.to][msg.from])
                .expect("receive commit envelope");
        }

        // Reordered pairwise consistency checks.
        let mut chk_net: ByzantineNetScheduler<PairwiseConsistencyCheck> =
            ByzantineNetScheduler::new(0xBEAC_0002 + n as u64, FaultProfile::default());
        for d in 0..n {
            for chk in nodes[d].generate_pairwise_checks() {
                chk_net.send(d, chk.to_id as usize, chk);
            }
        }
        for msg in chk_net.drain_all_rushing_last() {
            assert!(nodes[msg.to].verify_pairwise_check(&msg.payload).unwrap());
        }

        // Reordered zero-knowledge Rabin-Ben-Or IC-MAC challenges & responses.
        let mut ic_ch_net: ByzantineNetScheduler<IcChallenge> =
            ByzantineNetScheduler::new(0xBEAC_0010 + n as u64, FaultProfile::default());
        for v in 0..n {
            for ch in nodes[v].generate_ic_challenges() {
                ic_ch_net.send(v, ch.holder_id as usize, ch);
            }
        }
        let mut ic_resp_net: ByzantineNetScheduler<IcResponse> =
            ByzantineNetScheduler::new(0xBEAC_0011 + n as u64, FaultProfile::default());
        for msg in ic_ch_net.drain_all_rushing_last() {
            let resp = nodes[msg.to]
                .answer_ic_challenge(&msg.payload)
                .expect("answer IC challenge");
            ic_resp_net.send(msg.to, msg.from, resp);
        }
        for msg in ic_resp_net.drain_all_rushing_last() {
            assert!(nodes[msg.to].verify_ic_response(&msg.payload).unwrap());
        }

        // Lock commit phase on all honest nodes.
        for node in &mut nodes {
            let qualified = node.lock_commit_phase().expect("lock_commit_phase");
            assert_eq!(qualified.len(), n);
        }

        // Exchange IC-MAC-authenticated committee shares for C-07 degree verification
        // AND recover all f withheld dealer secrets (0..f) via reordered queue!
        let mut rec_net: ByzantineNetScheduler<RecoveryShare> =
            ByzantineNetScheduler::new(0xBEAC_0004 + n as u64, FaultProfile::default());
        for dealer_id in 0..n {
            for holder_id in 0..n {
                if holder_id == dealer_id {
                    continue;
                }
                // Honest holders (f..n) broadcast recovery shares; Byzantine nodes (0..f) withhold.
                if holder_id < f {
                    continue;
                }
                let share = nodes[holder_id]
                    .generate_recovery_share(dealer_id as u32)
                    .expect("generate recovery share");
                for target in f..n {
                    rec_net.send(holder_id, target, share.clone());
                }
            }
        }
        for msg in rec_net.drain_all_rushing_last() {
            let _ = nodes[msg.to].receive_recovery_share(&msg.payload).unwrap();
        }

        // f Byzantine dealers (0..f) WITHHOLD their reveals; honest dealers (f..n) reveal via reordered queue!
        let mut rev_net: ByzantineNetScheduler<SecretReveal> =
            ByzantineNetScheduler::new(0xBEAC_0003 + n as u64, FaultProfile::default());
        for d in f..n {
            let rev = nodes[d].generate_reveal().expect("honest reveal");
            for r in f..n {
                rev_net.send(d, r, rev.clone());
            }
        }
        for msg in rev_net.drain_all_rushing_last() {
            assert!(nodes[msg.to].receive_reveal(&msg.payload).unwrap());
        }

        let expected = nodes[f].finalize_epoch().expect("honest finalize beacon");
        for honest_id in (f + 1)..n {
            let got = nodes[honest_id]
                .finalize_epoch()
                .expect("honest finalize beacon");
            assert_eq!(
                got.gamma, expected.gamma,
                "honest beacon gamma diverged under withholding for N={n}"
            );
            assert_eq!(got.qualified_validators, expected.qualified_validators);
            assert_eq!(got.reconstructed_validators, expected.reconstructed_validators);
        }
    }
}

// ============================================================================
// REGIME 2: f = N - 1 Dishonest Majority -> Detection, Taint, SafetyFreeze & Glass-Break
// ============================================================================

#[test]
fn fuzz_byzantine_regime2_dishonest_majority_spdz_freeze_and_glass_break() {
    let committee_sizes = [4usize, 7, 10, 16];
    let mut rng = Xoshiro256StarStar::from_seed(0xB7F2_0002_DEAD_C0DE);
    let commit = ItCwCommitmentScheme::new_random();
    let chain_id = vernam_rs::address::Network::Mainnet.chain_id();

    for (ci, &n) in committee_sizes.iter().enumerate() {
        // 2a. f = N - 1 SPDZ active 1-vern share/MAC tamper + corrupt Beaver triple + rushing openings!
        let cfg = SpdzCommitteeConfig::new(n, 32).expect("spdz cfg");
        let engine = SpdzProtocolEngine::new(cfg).expect("spdz engine");

        let secret = 1_000_000u128 + (ci as u128) * 777;
        let mut auth = engine.deal_secret(secret).expect("deal");
        let mut net: ByzantineNetScheduler<(usize, u128, u128)> = ByzantineNetScheduler::new(
            0x59D2_0000 + n as u64,
            FaultProfile {
                rushing_adversaries: (0..(n - 1)).collect(),
                ..Default::default()
            },
        );
        for p in 0..n {
            let sh = &auth.shares()[p];
            net.send(p, n - 1, (p, sh.value, sh.mac));
        }
        let delivered = net.drain_all_rushing_last();
        assert_eq!(delivered[0].from, n - 1);

        // Corrupt coalition (party 0) injects +1 vern inflation on value share.
        auth.shares_mut()[0].value = kfield::add_mod(auth.shares()[0].value, 1);
        let open_err = engine.open_and_mac_check(100 + ci as u64, &auth, &commit);
        assert!(
            open_err.is_err(),
            "N-1 rushing 1-vern SPDZ tamper MUST abort for N={n}"
        );
        assert!(
            engine.is_tainted(),
            "epoch MUST immediately latch tainted for N={n}"
        );
        assert!(
            engine.deal_secret(1).is_err(),
            "tainted epoch MUST fail closed on all subsequent dealings"
        );

        // Corrupt Beaver triple (c = a*b + 1) caught 100% by sacrifice_verify_triple!
        let engine2 = SpdzProtocolEngine::new(cfg).expect("fresh spdz engine");
        let mut bad_triple = engine2.generate_beaver_triple().unwrap();
        let sac_triple = engine2.generate_beaver_triple().unwrap();
        let one_auth = engine2.share_public_const(1).unwrap();
        bad_triple.c = bad_triple.c.add(&one_auth).unwrap();
        let chal = rng.next_nonzero_field();
        assert!(
            engine2
                .sacrifice_verify_triple(200 + ci as u64, bad_triple, sac_triple, chal, &commit)
                .is_err(),
            "corrupt Beaver triple MUST be caught 100% for N={n}"
        );

        // 2b. f = N - 1 Quorum-Signed Invalid Supply-Inflation Header -> Immediate SafetyFreeze
        //     -> GlassBreakCoordinator honest-minority reconstitution -> 0 coins lost or inflated!
        let shard_id = ci as u16;
        let epoch = 1u64;
        let total_vals = n + 4;
        let mut reg = ValidatorAuthRegistry::new();
        let mut keys: BTreeMap<u64, HashOtsValidatorKey> = BTreeMap::new();
        let active_ids: Vec<u64> = (0..n as u64).collect();
        let standby_ids: Vec<u64> = (100..(100 + 4u64)).collect();
        for (idx, &vid) in active_ids.iter().chain(standby_ids.iter()).enumerate() {
            let mut seed = [0u8; 32];
            seed[0] = (vid & 0xFF) as u8;
            seed[1] = (ci as u8).wrapping_add(0x80);
            seed[2] = idx as u8;
            let k = HashOtsValidatorKey::from_seed_with_height(vid, seed, 6);
            reg.register_public_key(k.public_key());
            keys.insert(vid, k);
        }
        assert_eq!(keys.len(), total_vals);

        let mut tokenomics = TokenomicsEngine::with_defaults();
        for &vid in &active_ids {
            tokenomics.register_genesis_validator(vid).unwrap();
        }
        let pre_attack_minted = tokenomics.total_minted();

        let state_eng = DeterministicStateEngine::<Sha3StateHash256>::genesis();
        let pub_tx_v = UnifiedTxAuthVerifier::public_ots(chain_id, 1);

        let genesis_bft_hdr = BlockHeader {
            shard_id,
            height: 0,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: GENESIS_HEADER_HASH,
            tx_root: state_eng.tip_header().tx_root,
            state_root: state_eng.tip_header().consensus_state_root(),
            validator_set_root: [0x22u8; 32],
            nullifier_root: state_eng.tip_header().nullifier_root,
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 0,
        };
        let safe_cp = SubjectiveCheckpoint {
            height: 0,
            header_hash: genesis_bft_hdr.header_hash(),
            state_root: genesis_bft_hdr.state_root,
            validator_set_root: genesis_bft_hdr.validator_set_root,
        };

        let mut guard = FinalityGuard::new(n, 0).unwrap();
        guard.set_chain_id(chain_id);
        guard.set_active_committee_for_epoch(epoch, active_ids.iter().copied().collect());
        guard.pin_checkpoint_with_supply(safe_cp.clone(), 0, 0).unwrap();

        let mut gb = GlassBreakCoordinator::new(
            shard_id,
            epoch,
            active_ids.clone(),
            safe_cp.clone(),
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        gb.set_chain_id(chain_id);
        gb.record_known_parent_header(genesis_bft_hdr.clone()).unwrap();

        // N - 1 corrupt validators (0..n-1) quorum-sign an invalid supply-inflation header (MAX_SUPPLY + 1)!
        let mut bad_state_hdr = state_eng.tip_header().clone();
        bad_state_hdr.prev_block_hash = state_eng.tip_header().header_hash::<Sha3StateHash256>();
        bad_state_hdr.height = 1;
        bad_state_hdr.epoch = epoch;
        bad_state_hdr.supply.total_minted = MAX_SUPPLY + 1;
        bad_state_hdr.supply.circulating_supply = MAX_SUPPLY + 1;
        bad_state_hdr.supply.liquid_supply = MAX_SUPPLY + 1;
        let evil_mint = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: [0xEEu8; 32],
            amount: MAX_SUPPLY + 1,
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        let state_fp = state_eng
            .audit_proposed_block(&bad_state_hdr, &[evil_mint], &pub_tx_v)
            .expect_err("1 honest full node emits StateFraudProof on inflation");

        let offending_bft_hdr = BlockHeader {
            shard_id,
            height: 1,
            epoch,
            view: 0,
            proposer_id: 0,
            prev_header_hash: genesis_bft_hdr.header_hash(),
            tx_root: bad_state_hdr.tx_root,
            state_root: bad_state_hdr.consensus_state_root(),
            validator_set_root: [0x22u8; 32],
            nullifier_root: bad_state_hdr.nullifier_root,
            total_minted: bad_state_hdr.supply.total_minted,
            total_burned: bad_state_hdr.supply.total_burned,
            circulating_supply: bad_state_hdr.supply.circulating_supply,
            timestamp_secs: 1,
        };
        let vote_msg = offending_bft_hdr.vote_sign_bytes(VotePhase::Commit);
        let cartel_sigs: Vec<ValidatorVoteSig> = (0..(n - 1))
            .map(|i| keys[&(i as u64)].sign_message(&vote_msg))
            .collect();
        let offending_qc = QuorumCertificate {
            height: offending_bft_hdr.height,
            view: offending_bft_hdr.view,
            phase: VotePhase::Commit,
            header_hash: offending_bft_hdr.header_hash(),
            signatures: cartel_sigs.clone(),
        };

        // 1. Bridge into FinalityGuard -> MUST trigger immediate SafetyFreeze!
        let safety_fp = bridge_state_fraud_to_safety_fraud(
            &state_fp,
            &pub_tx_v,
            genesis_bft_hdr.clone(),
            offending_bft_hdr.clone(),
            offending_qc,
        )
        .expect("bridge to safety fraud proof");
        let act = guard
            .submit_fraud_proof(safety_fp, &reg)
            .expect("submit state fraud proof to FinalityGuard");
        assert!(
            matches!(act, FraudAction::SlashAndSafetyFreeze { .. }),
            "N-1 supply inflation MUST trigger immediate SafetyFreeze for N={n}"
        );
        assert!(guard.is_safety_frozen());
        let honest_survivor = (n - 1) as u64;
        assert!(!guard.slashed_equivocators().contains(&honest_survivor));

        // 2. Bridge into GlassBreakCoordinator -> MUST slash all N - 1 offenders and Freeze!
        let ucert: UniversalFraudCert = bridge_state_fraud_to_universal_cert(
            &state_fp,
            Some(&genesis_bft_hdr),
            &offending_bft_hdr,
            VotePhase::Commit,
            chain_id,
            &cartel_sigs,
            &reg,
            None,
        )
        .expect("bridge to UniversalFraudCert");
        let (_slashed_vern, entered_freeze) = gb
            .ingest_fraud_cert(ucert, &reg, &mut tokenomics)
            .expect("ingest UniversalFraudCert into GlassBreakCoordinator");
        assert!(entered_freeze, "GlassBreakCoordinator must enter Frozen state");
        assert!(gb.is_frozen());
        assert_eq!(gb.proven_offenders().len(), n - 1);
        assert!(!gb.proven_offenders().contains(&honest_survivor));

        // 3. Deterministic honest-minority reconstitution (1 honest survivor + 4 diverse standby validators).
        let mut candidates = Vec::new();
        for (i, &vid) in active_ids.iter().enumerate() {
            candidates.push(RecoveryCandidate {
                validator_id: vid,
                was_honest_core_survivor: vid == honest_survivor,
                verified_pop_epochs: 10,
                diversity: make_diverse_profile(i),
            });
        }
        for (j, &vid) in standby_ids.iter().enumerate() {
            candidates.push(RecoveryCandidate {
                validator_id: vid,
                was_honest_core_survivor: false,
                verified_pop_epochs: 5,
                diversity: make_diverse_profile(n + j),
            });
        }

        let plan = gb
            .propose_reconstitution(&candidates, 5)
            .expect("honest-minority reconstitution plan");
        assert!(plan.reconstituted_committee.len() >= 4);
        for &vid in &plan.reconstituted_committee {
            assert!(
                !gb.proven_offenders().contains(&vid),
                "proven offender {vid} leaked into reconstituted committee!"
            );
        }
        assert!(
            plan.reconstituted_committee.contains(&honest_survivor),
            "honest core survivor must be prioritized into recovery committee"
        );

        let mut rec_hdr = plan.build_genesis_header();
        let rec_msg = rec_hdr.sign_bytes();
        let q_new = bft_quorum_size(plan.reconstituted_committee.len());
        for &vid in &plan.reconstituted_committee[..q_new] {
            rec_hdr.signatures.push(keys[&vid].sign_message(&rec_msg));
        }

        let activated = gb
            .activate_recovery(rec_hdr.clone(), &reg)
            .expect("activate Glass-Break recovery");
        assert!(matches!(gb.state(), GlassBreakState::Recovered { .. }));

        guard.pin_recovery_plan(&plan);
        guard
            .apply_glass_break_recovery(&activated, &reg, &plan.reconstituted_committee)
            .expect("FinalityGuard unfreeze via verified Glass-Break recovery");
        assert!(
            !guard.is_safety_frozen(),
            "FinalityGuard must cleanly resume after Glass-Break"
        );

        // Fork choice MUST reject any competing cartel branch!
        let cartel_ids: Vec<u64> = (0..(n - 1) as u64).collect();
        assert_eq!(
            gb.choose_canonical_fork(&cartel_ids, 999_999),
            ForkChoiceWinner::RecoveryBranch,
            "slashed cartel branch must NEVER win fork choice"
        );

        // Verify SPDZ shielded balances survive Glass-Break handover with 0 coins lost or inflated!
        let old_spdz =
            SpdzProtocolEngine::new(SpdzCommitteeConfig::default_for_parties(n).unwrap()).unwrap();
        let bals = [12_345_678u128, 87_654_322u128];
        let old_slots: Vec<_> = bals
            .iter()
            .map(|&b| EpochRatchetEngine::deal_epoch_bound_slot(epoch, &old_spdz, b).unwrap())
            .collect();
        let mut ratchet = EpochRatchetEngine::new(epoch);
        let handed = handover_spdz_for_glass_break_plan(
            &gb,
            &mut ratchet,
            &plan,
            &activated,
            &reg,
            9000 + ci as u64,
            old_spdz,
            old_slots,
            &commit,
        )
        .expect("SPDZ handover after Glass-Break");
        let mut post_sum = 0u128;
        for (idx, slot) in handed.slots.iter().enumerate() {
            let v = EpochRatchetEngine::verify_epoch_bound_slot(
                9100 + (ci as u64) * 10 + (idx as u64),
                plan.recovery_epoch,
                &handed.engine,
                slot,
                &commit,
            )
            .expect("verify post-handover shielded slot");
            assert_eq!(v, bals[idx], "shielded balance altered across Glass-Break!");
            post_sum += v;
        }
        assert_eq!(
            post_sum,
            bals.iter().sum::<u128>(),
            "0 coins lost or inflated across Glass-Break"
        );
        assert_eq!(
            tokenomics.total_minted(),
            pre_attack_minted,
            "0 inflationary coins minted"
        );
    }
}

// ============================================================================
// REGIME 3: PoP Mining Timing, Replay, Fake Liveness & Counterparty Adversary
// ============================================================================

#[test]
fn fuzz_byzantine_regime3_pop_timing_replay_liveness_and_pairing() {
    let rounds = scaled_iters(16, 600, 4);
    let mut rng = Xoshiro256StarStar::from_seed(0xB7F3_0003_9090_AAAA);

    for round in 0..rounds {
        let n = if round % 2 == 0 { 4usize } else { 7usize };
        let active_validators: Vec<u64> = (0..n as u64).collect();
        let (keys, auth) = make_committee_keys(n, 0, (round as u8).wrapping_add(40));

        let mut tokenomics = TokenomicsEngine::with_defaults();
        for &vid in &active_validators {
            tokenomics.register_genesis_validator(vid).unwrap();
        }
        let epoch = tokenomics.current_epoch();
        let pairing_gamma = rng.next_nonzero_field();
        let mut challenge_gamma = rng.next_nonzero_field();
        if challenge_gamma == pairing_gamma {
            challenge_gamma = kfield::add_mod(challenge_gamma, 1);
            if challenge_gamma == 0 {
                challenge_gamma = 2;
            }
        }

        let schedule = BeaconPairingSchedule::derive(epoch, &active_validators, pairing_gamma)
            .expect("derive pairing schedule");

        let mut peer_keys = BTreeMap::new();
        for &vid in &active_validators {
            let cp = schedule.expected_counterparty(vid).unwrap();
            peer_keys.insert((vid, cp), PeerReceiptKey::generate());
        }

        // Open pre-beacon commit window and register validator 0's honest commitment.
        let mut window = PopPreBeaconCommitWindow::open(epoch, pairing_gamma).unwrap();
        let cp0 = schedule.expected_counterparty(0).unwrap();
        let (mut b0, c0, r0) =
            PopMiner::mine_bilateral_pad_batch(0, cp0, epoch, 16, 16, &peer_keys[&(0, cp0)])
                .unwrap();
        let mut auth_c0 = AuthenticatedPopCommitment {
            commitment: c0.clone(),
            validator_sig: empty_vote_sig(0),
        };
        auth_c0.validator_sig = keys[0].sign_message(&auth_c0.canonical_sign_bytes());
        window
            .register_commitment(auth_c0.clone(), &auth)
            .expect("pre-beacon commit 0");

        // Attack 3a: Equal challenge_gamma == pairing_gamma MUST fail!
        assert!(
            window.seal_with_challenge_beacon(pairing_gamma).is_err(),
            "C-14: challenge_gamma == pairing_gamma must be rejected"
        );

        // Seal window with fresh challenge beacon.
        window
            .seal_with_challenge_beacon(challenge_gamma)
            .expect("seal window");

        // Attack 3b: Commit-AFTER-beacon attempt by validator 1 MUST be 100% rejected!
        let cp1 = schedule.expected_counterparty(1).unwrap();
        let (_b1, c1, _r1) =
            PopMiner::mine_bilateral_pad_batch(1, cp1, epoch, 16, 16, &peer_keys[&(1, cp1)])
                .unwrap();
        let mut late_c1 = AuthenticatedPopCommitment {
            commitment: c1,
            validator_sig: empty_vote_sig(1),
        };
        late_c1.validator_sig = keys[1].sign_message(&late_c1.canonical_sign_bytes());
        assert!(
            window.register_commitment(late_c1, &auth).is_err(),
            "C-14: commit-after-beacon MUST be 100% rejected"
        );

        // Attack 3c: Unauthorized counterparty pairing (wrong peer != schedule.expected_counterparty(0))!
        let wrong_cp = active_validators
            .iter()
            .copied()
            .find(|&v| v != 0 && v != cp0)
            .unwrap();
        let wrong_peer_key = PeerReceiptKey::generate();
        let wrong_rcpt = BilateralDeliveryReceipt::issue_from_peer_batch(
            0,
            wrong_cp,
            epoch,
            &b0.pad_pages,
            &b0.beaver_triples,
            b0.qkd_telemetry,
            &wrong_peer_key,
        )
        .unwrap();
        let ch0 = PopAuditor::issue_beacon_challenge_for_commitment(&c0, challenge_gamma).unwrap();
        let p0 = PopMiner::answer_challenge(&mut b0, &ch0);

        let mut bad_pair_sub = AuthenticatedPopSubmission {
            authenticated_commitment: auth_c0.clone(),
            proof: p0.clone(),
            proof_sig: empty_vote_sig(0),
            peer_receipt: wrong_rcpt,
            counterparty_sig: empty_vote_sig(wrong_cp),
            provenance: PopTransportProvenance::Tier1EtsiQkd,
        };
        bad_pair_sub.proof_sig = keys[0].sign_message(&bad_pair_sub.proof_sign_bytes());
        bad_pair_sub.counterparty_sig =
            keys[wrong_cp as usize].sign_message(&bad_pair_sub.receipt_sign_bytes());
        let mut replay = PopReplayRegistry::default();
        assert!(
            PopAuditor::verify_authenticated_beacon_bilateral_proof(
                &bad_pair_sub,
                &ch0,
                &window,
                &peer_keys,
                &schedule,
                &mut replay,
                &PopAuditPolicy::default(),
                &auth,
                false,
            )
            .is_err(),
            "unauthorized counterparty pairing MUST be 100% rejected"
        );

        // Attack 3d: Unauthenticated spoofed submission MUST NOT poison seen_validators!
        let bogus_sig = ValidatorVoteSig {
            validator_id: 0,
            ots_sig_bytes: vec![0xDE, 0xAD],
            uss_tag: None,
        };
        let spoof_sub = AuthenticatedBeaconPopSubmission {
            submission: AuthenticatedPopSubmission {
                authenticated_commitment: auth_c0.clone(),
                proof: p0.clone(),
                proof_sig: bogus_sig.clone(),
                peer_receipt: r0.clone(),
                counterparty_sig: bogus_sig,
                provenance: PopTransportProvenance::Tier1EtsiQkd,
            },
            challenge: ch0.clone(),
        };

        let mut honest_sub_inner = AuthenticatedPopSubmission {
            authenticated_commitment: auth_c0.clone(),
            proof: p0.clone(),
            proof_sig: empty_vote_sig(0),
            peer_receipt: r0.clone(),
            counterparty_sig: empty_vote_sig(cp0),
            provenance: PopTransportProvenance::Tier1EtsiQkd,
        };
        honest_sub_inner.proof_sig = keys[0].sign_message(&honest_sub_inner.proof_sign_bytes());
        honest_sub_inner.counterparty_sig =
            keys[cp0 as usize].sign_message(&honest_sub_inner.receipt_sign_bytes());
        let honest_sub = AuthenticatedBeaconPopSubmission {
            submission: honest_sub_inner,
            challenge: ch0.clone(),
        };

        let mut verified_liveness = BTreeMap::new();
        verified_liveness.insert(0u64, (100u64, 100u64));
        let report = PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch(
            &window,
            &active_validators,
            &peer_keys,
            &verified_liveness,
            &mut tokenomics,
            &mut replay,
            &[spoof_sub, honest_sub],
            &auth,
            false,
        )
        .expect("epoch coordinator runs");
        assert_eq!(report.accepted.len(), 1);
        assert_eq!(report.accepted[0].validator_id, 0);
        assert_eq!(report.rejected.len(), 1);

        // Attack 3e: Duplicate page digest & duplicate Beaver triple digest recycling in next epoch!
        let opened_pages: BTreeSet<usize> =
            p0.audited_pad_samples.iter().map(|(idx, _)| *idx).collect();
        let unopened_page_idx = (0..16).find(|i| !opened_pages.contains(i)).unwrap();
        let unopened_beaver_idx = (0..16).find(|&i| i != p0.audited_triple_index).unwrap();

        let next_epoch = epoch + 1;
        let fresh = PopMiner::mine_pad_batch(0, 16, 16).unwrap();
        let k_next = PeerReceiptKey::generate();

        let mut rec_pages = fresh.pad_pages.clone();
        rec_pages[0] = b0.pad_pages[unopened_page_idx].clone();
        let mut b_dup_page = MinedPadBatch::from_raw_parts(
            0,
            rec_pages,
            fresh.beaver_triples.clone(),
            fresh.qkd_telemetry,
        );
        let c_dup_page = PopMiner::commit_batch_for_epoch(&b_dup_page, next_epoch);
        let r_dup_page = BilateralDeliveryReceipt::issue_from_peer_batch(
            0,
            cp0,
            next_epoch,
            &b_dup_page.pad_pages,
            &b_dup_page.beaver_triples,
            b_dup_page.qkd_telemetry,
            &k_next,
        )
        .unwrap();
        let ch_next = PopAuditor::issue_challenge(0, next_epoch);
        let p_dup_page = PopMiner::answer_challenge(&mut b_dup_page, &ch_next);
        assert!(
            matches!(
                PopAuditor::verify_bilateral_proof(
                    &c_dup_page,
                    &ch_next,
                    &p_dup_page,
                    Some(&r_dup_page),
                    Some(&k_next),
                    &mut replay,
                ),
                Err(PopError::CrossEpochPadReplay { .. })
            ),
            "duplicate pad page digest MUST be 100% rejected"
        );

        let mut rec_triples = fresh.beaver_triples.clone();
        rec_triples[0] = b0.beaver_triples[unopened_beaver_idx].clone();
        let mut b_dup_bv = MinedPadBatch::from_raw_parts(
            0,
            fresh.pad_pages.clone(),
            rec_triples,
            fresh.qkd_telemetry,
        );
        let c_dup_bv = PopMiner::commit_batch_for_epoch(&b_dup_bv, next_epoch);
        let r_dup_bv = BilateralDeliveryReceipt::issue_from_peer_batch(
            0,
            cp0,
            next_epoch,
            &b_dup_bv.pad_pages,
            &b_dup_bv.beaver_triples,
            b_dup_bv.qkd_telemetry,
            &k_next,
        )
        .unwrap();
        let p_dup_bv = PopMiner::answer_challenge(&mut b_dup_bv, &ch_next);
        assert!(
            matches!(
                PopAuditor::verify_bilateral_proof(
                    &c_dup_bv,
                    &ch_next,
                    &p_dup_bv,
                    Some(&r_dup_bv),
                    Some(&k_next),
                    &mut replay,
                ),
                Err(PopError::CrossEpochPadReplay { .. })
            ),
            "duplicate Beaver triple digest MUST be 100% rejected"
        );

        // Attack 3f: Zero verified liveness (fake liveness claim) receives strictly 0 reward!
        let mut tok_zero = TokenomicsEngine::with_defaults();
        for &vid in &active_validators {
            tok_zero.register_genesis_validator(vid).unwrap();
        }
        let mut replay_zero = PopReplayRegistry::default();
        let mut zero_liveness = BTreeMap::new();
        zero_liveness.insert(0u64, (0u64, 100u64));
        let mut fresh_b =
            PopMiner::mine_bilateral_pad_batch(0, cp0, epoch, 16, 16, &peer_keys[&(0, cp0)])
                .unwrap();
        let mut win_zero = PopPreBeaconCommitWindow::open(epoch, pairing_gamma).unwrap();
        let mut ac_z = AuthenticatedPopCommitment {
            commitment: fresh_b.1.clone(),
            validator_sig: empty_vote_sig(0),
        };
        ac_z.validator_sig = keys[0].sign_message(&ac_z.canonical_sign_bytes());
        win_zero.register_commitment(ac_z.clone(), &auth).unwrap();
        win_zero
            .seal_with_challenge_beacon(challenge_gamma)
            .unwrap();
        let ch_z =
            PopAuditor::issue_beacon_challenge_for_commitment(&fresh_b.1, challenge_gamma).unwrap();
        let pz = PopMiner::answer_challenge(&mut fresh_b.0, &ch_z);
        let mut sub_z_inner = AuthenticatedPopSubmission {
            authenticated_commitment: ac_z,
            proof: pz,
            proof_sig: empty_vote_sig(0),
            peer_receipt: fresh_b.2,
            counterparty_sig: empty_vote_sig(cp0),
            provenance: PopTransportProvenance::Tier1EtsiQkd,
        };
        sub_z_inner.proof_sig = keys[0].sign_message(&sub_z_inner.proof_sign_bytes());
        sub_z_inner.counterparty_sig =
            keys[cp0 as usize].sign_message(&sub_z_inner.receipt_sign_bytes());
        let sub_z = AuthenticatedBeaconPopSubmission {
            submission: sub_z_inner,
            challenge: ch_z,
        };
        let rep_z = PopEpochCoordinator::run_authenticated_beacon_bilateral_audited_epoch(
            &win_zero,
            &active_validators,
            &peer_keys,
            &zero_liveness,
            &mut tok_zero,
            &mut replay_zero,
            &[sub_z],
            &auth,
            false,
        )
        .unwrap();
        assert_eq!(
            rep_z.settlement.total_distributed, 0,
            "zero verified liveness must yield strictly 0 PoP reward"
        );
    }
}
