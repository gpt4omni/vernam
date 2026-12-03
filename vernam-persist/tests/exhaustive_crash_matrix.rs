#![forbid(unsafe_code)]

//! ASI-Gap-2 Exhaustive On-Disk Crash-Matrix Verification Suite for `vernam-persist`:
//! Systematic byte-by-byte truncation & single-bitflip crash matrix against real on-disk
//! `DurableKernel` (`MANIFEST.current`, `MANIFEST.anchor`, `delta_<s>.bin`, `hwm_<s>.bin`,
//! `state_<s>.bin`) and `OtsWalStore` (`nest_ots_wal.bin`, `nest_ots_hwm.bin`).
//!
//! Proves that 100% of corrupted, truncated, bitflipped, rolled-back, or half-written disks
//! either fail closed with an explicit `Err(PersistError)` OR recover cleanly to an intact,
//! supply-conserved, monotonic-leaf state (NEVER silent corruption, NEVER leaf regression,
//! NEVER unfreezing a frozen kernel!).

use std::fs;
use std::path::{Path, PathBuf};

use vernam_persist::{
    AccountId, BondTx, CreateAndFundAccount, DurableKernel, EpochBarrierAction, ExpressTx,
    KERNEL_HEADER_BYTES, KernelStateHeader, NEST_OTS_HWM_FILE, NEST_OTS_WAL_FILE, OtsWalStore,
    PersistError, SafetyFreezeState, ShieldDepositTx, WaveProposal,
    compute_header_hash_from_bytes, compute_wave_ops_root,
    durable_kernel::MANIFEST_TOTAL_BYTES,
};
use vernam_primitives::bft_sm::compute_bft_params;
use vernam_primitives::domains::{DomainTag, ReplayContext};
use vernam_primitives::proof_tokens::{
    CanonicalAuthPayload, PhaseHeaderFinality, PqSignerKey, QuorumVoteInput, VerifiedAuth,
    VerifiedQuorumCert, compute_committee_root,
};
use vernam_primitives::supply::VERN_PER_VRNM;
use vernam_primitives::turnstile::ShieldedPoolId;

const CHAIN_ID: u64 = 42;
const MANIFEST_ANCHOR_LEN: usize = 88;
const OTS_WAL_LEN: usize = 81;
const OTS_HWM_LEN: usize = 48;

fn make_temp_dir(tag: &str) -> PathBuf {
    let p = std::env::temp_dir().join(format!(
        "vernam_crash_matrix_{}_{}",
        std::process::id(),
        tag
    ));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).unwrap();
    p
}

fn snapshot_dir_files(dir: &Path) -> Vec<(String, Vec<u8>)> {
    let mut files = Vec::new();
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if path.is_file() {
            let name = entry.file_name().to_string_lossy().to_string();
            if name.starts_with(".nest_") {
                continue;
            }
            files.push((name, fs::read(&path).unwrap()));
        }
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    files
}

fn materialize_snapshot(dir: &Path, snapshot: &[(String, Vec<u8>)]) {
    let _ = fs::remove_dir_all(dir);
    fs::create_dir_all(dir).unwrap();
    for (name, bytes) in snapshot {
        fs::write(dir.join(name), bytes).unwrap();
    }
}

fn make_sorted_committee(seeds: [[u8; 32]; 4]) -> ([PqSignerKey; 4], [[u8; 32]; 4], [u8; 32]) {
    let mut signers = [
        PqSignerKey::from_seed(seeds[0], 4).unwrap(),
        PqSignerKey::from_seed(seeds[1], 4).unwrap(),
        PqSignerKey::from_seed(seeds[2], 4).unwrap(),
        PqSignerKey::from_seed(seeds[3], 4).unwrap(),
    ];
    for i in 1..4 {
        let mut j = i;
        while j > 0 && signers[j].public_key() < signers[j - 1].public_key() {
            signers.swap(j, j - 1);
            j -= 1;
        }
    }
    let pubkeys = [
        signers[0].public_key(),
        signers[1].public_key(),
        signers[2].public_key(),
        signers[3].public_key(),
    ];
    let comm_root = compute_committee_root(&pubkeys);
    (signers, pubkeys, comm_root)
}

#[allow(clippy::too_many_arguments)]
fn sign_finality_qc(
    chain_id: u64,
    epoch: u64,
    height: u64,
    view: u64,
    digest: [u8; 32],
    comm_root: [u8; 32],
    signers: &[PqSignerKey; 4],
    pubkeys: &[[u8; 32]; 4],
    leaf: u64,
) -> VerifiedQuorumCert<PhaseHeaderFinality> {
    let params = compute_bft_params(4).unwrap();
    let ctx = ReplayContext::new(chain_id, 0, epoch, 0, DomainTag::BftHeaderFinality);
    let votes = [
        QuorumVoteInput {
            validator_id: 0,
            signature: signers[0]
                .sign_qc_vote(leaf, &ctx, 0, height, view, &digest, &comm_root)
                .unwrap(),
        },
        QuorumVoteInput {
            validator_id: 1,
            signature: signers[1]
                .sign_qc_vote(leaf, &ctx, 1, height, view, &digest, &comm_root)
                .unwrap(),
        },
        QuorumVoteInput {
            validator_id: 2,
            signature: signers[2]
                .sign_qc_vote(leaf, &ctx, 2, height, view, &digest, &comm_root)
                .unwrap(),
        },
    ];
    VerifiedQuorumCert::verify_and_mint(
        ctx, height, view, digest, comm_root, params, pubkeys, &votes,
    )
    .unwrap()
}

fn sign_auth<T: CanonicalAuthPayload>(
    payload: T,
    ctx: ReplayContext,
    expected_domain: DomainTag,
    signer: &PqSignerKey,
    ots_leaf: u64,
) -> VerifiedAuth<T> {
    let addr = signer.signer_addr();
    let pubkey = signer.public_key();
    let dig = payload.canonical_payload_digest();
    let sig = signer.sign_auth(ots_leaf, &ctx, &dig).unwrap();
    VerifiedAuth::verify_and_mint(payload, ctx, expected_domain, addr, &pubkey, ots_leaf, &sig)
        .unwrap()
}

/// Golden invariants asserted whenever a `DurableKernel` recovers from disk.
#[derive(Clone, Debug)]
struct GoldenKernelState {
    header: KernelStateHeader,
    balances: Vec<u64>,
    bonded: Vec<u64>,
    active_pools: usize,
    draining_pools: usize,
}

impl GoldenKernelState {
    fn capture(dk: &DurableKernel) -> Self {
        let mut balances = Vec::with_capacity(dk.active_accounts());
        let mut bonded = Vec::with_capacity(dk.active_accounts());
        for i in 0..dk.active_accounts() {
            let id = AccountId(i as u32);
            balances.push(dk.balance_of(id).unwrap());
            bonded.push(dk.bonded_balance_of(id));
        }
        Self {
            header: *dk.header(),
            balances,
            bonded,
            active_pools: dk.active_pool_count(),
            draining_pools: dk.draining_pool_count(),
        }
    }

    fn assert_intact(&self, recovered: &DurableKernel, case: &str) {
        recovered
            .header()
            .verify_invariants()
            .unwrap_or_else(|e| panic!("{case}: recovered header violated invariants: {e:?}"));
        assert_eq!(
            *recovered.header(),
            self.header,
            "{case}: recovered header diverged from golden committed state"
        );
        assert_eq!(
            recovered.active_accounts(),
            self.balances.len(),
            "{case}: active_accounts mismatch"
        );
        for (i, &bal) in self.balances.iter().enumerate() {
            assert_eq!(
                recovered.balance_of(AccountId(i as u32)),
                Some(bal),
                "{case}: account {i} balance mismatch"
            );
            assert_eq!(
                recovered.bonded_balance_of(AccountId(i as u32)),
                self.bonded[i],
                "{case}: account {i} bonded balance mismatch"
            );
        }
        assert_eq!(recovered.active_pool_count(), self.active_pools);
        assert_eq!(recovered.draining_pool_count(), self.draining_pools);
    }
}

// ============================================================================
// 1. DurableKernel Systematic Truncation + Single-Bitflip + Crash-Window Matrix
// ============================================================================

#[test]
fn test_exhaustive_durable_kernel_truncation_and_bitflip_crash_matrix() {
    let base_dir = make_temp_dir("dk_golden");
    let work_dir = make_temp_dir("dk_work");
    let (signers, pubkeys, comm_root) =
        make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
    let seed = [0x4Au8; 32];
    let boot_nonce = [0xBBu8; 32];

    let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
    let bob = PqSignerKey::from_seed([0xB2u8; 32], 4).unwrap();
    let charlie_addr = [0xCCu8; 32];

    let seq1_manifest: Vec<u8>;
    let seq1_anchor: Vec<u8>;
    let golden_seq2: GoldenKernelState;

    // Build a realistic multi-wave committed DurableKernel (seq=0 -> seq=1 -> seq=2).
    {
        let mut dk = DurableKernel::open_or_genesis(
            &base_dir,
            CHAIN_ID,
            comm_root,
            seed,
            [0u8; 32],
            &[
                (alice.signer_addr(), 100 * VERN_PER_VRNM),
                (bob.signer_addr(), 60 * VERN_PER_VRNM),
            ],
        )
        .unwrap();
        dk.try_reserve_for_wave(4, 16).unwrap();

        // Wave 1: transfer + create_and_fund + bond + open_pool + shield_deposit + pop
        let exp1 = [sign_auth(
            ExpressTx {
                sender_id: AccountId(0),
                recipient_id: AccountId(1),
                amount: 10 * VERN_PER_VRNM,
                fee: 100,
                ots_leaf: 0,
            },
            ReplayContext::new(CHAIN_ID, 0, 0, 0, DomainTag::ExpressTxAuth),
            DomainTag::ExpressTxAuth,
            &alice,
            0,
        )];
        let create1 = [sign_auth(
            CreateAndFundAccount {
                sender_id: AccountId(0),
                recipient_addr: charlie_addr,
                amount: 5 * VERN_PER_VRNM,
                fee: 50,
                ots_leaf: 1,
            },
            ReplayContext::new(CHAIN_ID, 0, 0, 0, DomainTag::CreateAndFundAccountAuth),
            DomainTag::CreateAndFundAccountAuth,
            &alice,
            1,
        )];
        let bond1 = [sign_auth(
            BondTx {
                sender_id: AccountId(0),
                amount: 15 * VERN_PER_VRNM,
                ots_leaf: 2,
            },
            ReplayContext::new(CHAIN_ID, 0, 0, 0, DomainTag::BondStakeAuth),
            DomainTag::BondStakeAuth,
            &alice,
            2,
        )];
        let dep1 = [sign_auth(
            ShieldDepositTx {
                pool_id: ShieldedPoolId(1),
                sender_id: AccountId(1),
                amount: 12 * VERN_PER_VRNM,
                ots_leaf: 0,
            },
            ReplayContext::new(CHAIN_ID, 0, 0, 1, DomainTag::ShieldDepositAuth),
            DomainTag::ShieldDepositAuth,
            &bob,
            0,
        )];
        let open_caps = [500 * VERN_PER_VRNM];
        let mut p1 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 1,
            new_view: 1,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &bond1,
            mint_epoch: Some((0, AccountId(0))),
            express_txs: &exp1,
            create_and_fund_txs: &create1,
            fee_recipient: AccountId(0),
            open_pools: &open_caps,
            shield_deposits: &dep1,
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: Some((1, 5, [0x77u8; 32])),
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: Some(EpochBarrierAction::BeginResharingDrain),
        };
        let c1 = dk.preview_candidate_header(&p1).unwrap();
        p1.proposed_header_hash = c1.compute_header_hash();
        p1.claimed_header_bytes = Some(c1.to_canonical_bytes());
        let qc1 = sign_finality_qc(
            CHAIN_ID,
            0,
            1,
            1,
            p1.proposed_header_hash,
            comm_root,
            &signers,
            &pubkeys,
            0,
        );
        dk.commit_wave(&p1, &qc1).unwrap();

        seq1_manifest = fs::read(base_dir.join("MANIFEST.current")).unwrap();
        seq1_anchor = fs::read(base_dir.join("MANIFEST.anchor")).unwrap();

        // Wave 2: Express transfer + FinalizeEpochRotation
        let exp2 = [sign_auth(
            ExpressTx {
                sender_id: AccountId(1),
                recipient_id: AccountId(2),
                amount: 2 * VERN_PER_VRNM,
                fee: 40,
                ots_leaf: 1,
            },
            ReplayContext::new(CHAIN_ID, 0, 0, 0, DomainTag::ExpressTxAuth),
            DomainTag::ExpressTxAuth,
            &bob,
            1,
        )];
        let mut p2 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 2,
            new_view: 2,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &exp2,
            create_and_fund_txs: &[],
            fee_recipient: AccountId(0),
            open_pools: &[],
            shield_deposits: &[],
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: None,
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: Some(EpochBarrierAction::FinalizeEpochRotation),
        };
        let c2 = dk.preview_candidate_header(&p2).unwrap();
        p2.proposed_header_hash = c2.compute_header_hash();
        p2.claimed_header_bytes = Some(c2.to_canonical_bytes());
        let qc2 = sign_finality_qc(
            CHAIN_ID,
            0,
            2,
            2,
            p2.proposed_header_hash,
            comm_root,
            &signers,
            &pubkeys,
            1,
        );
        dk.commit_wave(&p2, &qc2).unwrap();
        assert_eq!(dk.header().manifest_seq(), 2);
        assert_eq!(dk.header().height(), 2);
        golden_seq2 = GoldenKernelState::capture(&dk);
    }

    let snap = snapshot_dir_files(&base_dir);
    let manifest_orig = fs::read(base_dir.join("MANIFEST.current")).unwrap();
    let anchor_orig = fs::read(base_dir.join("MANIFEST.anchor")).unwrap();
    let delta_orig = fs::read(base_dir.join("delta_2.bin")).unwrap();
    let hwm_orig = fs::read(base_dir.join("hwm_2.bin")).unwrap();
    let state_orig = fs::read(base_dir.join("state_2.bin")).unwrap();
    assert_eq!(manifest_orig.len(), MANIFEST_TOTAL_BYTES);
    assert_eq!(anchor_orig.len(), MANIFEST_ANCHOR_LEN);

    let mut cases_verified = 0usize;

    // Sanity check: intact snapshot recovers bit-for-bit.
    materialize_snapshot(&work_dir, &snap);
    {
        let recovered = DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).unwrap();
        golden_seq2.assert_intact(&recovered, "intact_baseline");
        cases_verified += 1;
    }

    // 1a. Truncation matrix on MANIFEST.current at EVERY critical structural offset + trailing bytes.
    let manifest_trunc_offsets: [usize; 44] = [
        0, 1, 4, 7, 8, 9, 15, 16, 23, 24, 31, 39, 40, 47, 55, 56, 59, 60, 68, 70, 78, 86, 94, 102,
        111, 112, 154, 194, 203, 211, 219, 251, 283, 315, 347, 379, 411, 443, 475, 507, 508, 515,
        521, 522,
    ];
    for &cut in &manifest_trunc_offsets {
        materialize_snapshot(&work_dir, &snap);
        fs::write(work_dir.join("MANIFEST.current"), &manifest_orig[..cut]).unwrap();
        assert!(
            DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).is_err(),
            "MANIFEST.current truncated to {cut} MUST fail closed"
        );
        cases_verified += 1;
    }
    for extra in [1usize, 16usize] {
        materialize_snapshot(&work_dir, &snap);
        let mut extended = manifest_orig.clone();
        extended.extend(std::iter::repeat_n(0xAAu8, extra));
        fs::write(work_dir.join("MANIFEST.current"), &extended).unwrap();
        assert!(
            DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).is_err(),
            "MANIFEST.current with {extra} trailing bytes MUST fail closed"
        );
        cases_verified += 1;
    }

    // 1b. Exhaustive byte-by-byte single-bitflip matrix across ALL 523 bytes of MANIFEST.current!
    for byte_idx in 0..manifest_orig.len() {
        materialize_snapshot(&work_dir, &snap);
        let mut flipped = manifest_orig.clone();
        flipped[byte_idx] ^= 0x01 << (byte_idx % 8);
        fs::write(work_dir.join("MANIFEST.current"), &flipped).unwrap();
        assert!(
            DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).is_err(),
            "MANIFEST.current bitflip at byte {byte_idx} MUST fail closed"
        );
        cases_verified += 1;
    }

    // 1c. Exhaustive truncation matrix on ALL 88 lengths of MANIFEST.anchor + trailing bytes!
    for cut in 0..anchor_orig.len() {
        materialize_snapshot(&work_dir, &snap);
        fs::write(work_dir.join("MANIFEST.anchor"), &anchor_orig[..cut]).unwrap();
        assert!(
            DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).is_err(),
            "MANIFEST.anchor truncated to {cut} MUST fail closed"
        );
        cases_verified += 1;
    }
    {
        materialize_snapshot(&work_dir, &snap);
        let mut ext = anchor_orig.clone();
        ext.push(0x00);
        fs::write(work_dir.join("MANIFEST.anchor"), &ext).unwrap();
        assert!(DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).is_err());
        cases_verified += 1;
    }

    // 1d. Exhaustive byte-by-byte single-bitflip matrix across ALL 88 bytes of MANIFEST.anchor!
    for byte_idx in 0..anchor_orig.len() {
        materialize_snapshot(&work_dir, &snap);
        let mut flipped = anchor_orig.clone();
        flipped[byte_idx] ^= 0x80 >> (byte_idx % 8);
        fs::write(work_dir.join("MANIFEST.anchor"), &flipped).unwrap();
        assert!(
            DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).is_err(),
            "MANIFEST.anchor bitflip at byte {byte_idx} MUST fail closed"
        );
        cases_verified += 1;
    }

    // 1e. Exhaustive truncation + byte-by-byte bitflip matrix across delta_2.bin, hwm_2.bin, state_2.bin!
    for (fname, orig) in [
        ("delta_2.bin", &delta_orig),
        ("hwm_2.bin", &hwm_orig),
        ("state_2.bin", &state_orig),
    ] {
        // Critical truncation points + trailing byte
        let mut cuts: Vec<usize> = vec![0, 1, 4, 7, 8, 12, 16, orig.len() / 2, orig.len() - 1];
        cuts.retain(|&c| c < orig.len());
        cuts.sort_unstable();
        cuts.dedup();
        for cut in cuts {
            materialize_snapshot(&work_dir, &snap);
            fs::write(work_dir.join(fname), &orig[..cut]).unwrap();
            assert!(
                matches!(
                    DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce),
                    Err(PersistError::PayloadDigestMismatch)
                ),
                "{fname} truncated to {cut} MUST fail with PayloadDigestMismatch"
            );
            cases_verified += 1;
        }
        // Trailing byte
        {
            materialize_snapshot(&work_dir, &snap);
            let mut ext = orig.clone();
            ext.push(0x55);
            fs::write(work_dir.join(fname), &ext).unwrap();
            assert!(matches!(
                DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce),
                Err(PersistError::PayloadDigestMismatch)
            ));
            cases_verified += 1;
        }
        // Single-bitflip at EVERY byte of the payload file!
        for byte_idx in 0..orig.len() {
            materialize_snapshot(&work_dir, &snap);
            let mut flipped = orig.clone();
            flipped[byte_idx] ^= 1u8 << (byte_idx % 8);
            fs::write(work_dir.join(fname), &flipped).unwrap();
            assert!(
                matches!(
                    DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce),
                    Err(PersistError::PayloadDigestMismatch)
                ),
                "{fname} bitflip at byte {byte_idx} MUST fail with PayloadDigestMismatch"
            );
            cases_verified += 1;
        }
    }

    // 1f. Missing-file deletion matrix (each critical file deleted individually -> fail closed!).
    for missing in [
        "MANIFEST.current",
        "MANIFEST.anchor",
        "delta_2.bin",
        "hwm_2.bin",
        "state_2.bin",
    ] {
        materialize_snapshot(&work_dir, &snap);
        fs::remove_file(work_dir.join(missing)).unwrap();
        assert!(
            DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).is_err(),
            "deleting {missing} MUST fail closed"
        );
        // Also verify open_or_genesis NEVER resets to genesis when MANIFEST.current is deleted!
        if missing == "MANIFEST.current" {
            assert!(matches!(
                DurableKernel::open_or_genesis(&work_dir, CHAIN_ID, comm_root, seed, boot_nonce, &[]),
                Err(PersistError::MissingWalOrManifest)
            ));
        }
        cases_verified += 1;
    }

    // 1g. Crash-window & orphan-file & rollback matrix!
    // Case A: Pre-rename crash leaving truncated/corrupt orphan files for seq=3 -> recovers cleanly to seq=2 and cleans orphans!
    {
        materialize_snapshot(&work_dir, &snap);
        fs::write(work_dir.join("delta_3.bin"), b"partial_delta").unwrap();
        fs::write(work_dir.join("hwm_3.bin"), b"").unwrap();
        fs::write(work_dir.join("state_3.bin"), b"garbage_state").unwrap();
        fs::write(work_dir.join("MANIFEST.tmp.3"), &manifest_orig[..40]).unwrap();
        fs::write(work_dir.join("MANIFEST.anchor.tmp.3"), &anchor_orig[..12]).unwrap();
        let recovered = DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).unwrap();
        golden_seq2.assert_intact(&recovered, "pre_rename_orphan_recovery");
        for orphan in [
            "delta_3.bin",
            "hwm_3.bin",
            "state_3.bin",
            "MANIFEST.tmp.3",
            "MANIFEST.anchor.tmp.3",
        ] {
            assert!(!work_dir.join(orphan).exists(), "orphan {orphan} must be pruned on boot");
        }
        cases_verified += 1;
    }

    // Case B: Crash AFTER MANIFEST.current rename (seq=2) and BEFORE MANIFEST.anchor rename (anchor=seq1):
    //   - Intact payloads -> cleanly recovers seq=2 and advances MANIFEST.anchor!
    {
        materialize_snapshot(&work_dir, &snap);
        fs::write(work_dir.join("MANIFEST.anchor"), &seq1_anchor).unwrap();
        let recovered = DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).unwrap();
        golden_seq2.assert_intact(&recovered, "post_manifest_pre_anchor_recovery");
        assert_ne!(fs::read(work_dir.join("MANIFEST.anchor")).unwrap(), seq1_anchor);
        cases_verified += 1;
    }
    //   - Corrupted payload in that same crash window -> fails closed AND NEVER advances MANIFEST.anchor!
    for corrupt_target in ["delta_2.bin", "hwm_2.bin", "state_2.bin"] {
        materialize_snapshot(&work_dir, &snap);
        fs::write(work_dir.join("MANIFEST.anchor"), &seq1_anchor).unwrap();
        let mut bytes = fs::read(work_dir.join(corrupt_target)).unwrap();
        bytes[0] ^= 0xFF;
        fs::write(work_dir.join(corrupt_target), &bytes).unwrap();
        assert!(matches!(
            DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce),
            Err(PersistError::PayloadDigestMismatch)
        ));
        assert_eq!(
            fs::read(work_dir.join("MANIFEST.anchor")).unwrap(),
            seq1_anchor,
            "MANIFEST.anchor must NOT advance when {corrupt_target} is corrupt"
        );
        cases_verified += 1;
    }

    // Case C: Rollback attack (MANIFEST.current rolled back to seq=1 while MANIFEST.anchor is at seq=2) -> fail closed!
    {
        materialize_snapshot(&work_dir, &snap);
        fs::write(work_dir.join("MANIFEST.current"), &seq1_manifest).unwrap();
        assert!(matches!(
            DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce),
            Err(PersistError::CorruptManifest)
        ));
        cases_verified += 1;
    }

    // Case D: Wrong seed, wrong chain_id, wrong shard_id -> fail closed!
    {
        materialize_snapshot(&work_dir, &snap);
        let mut bad_seed = seed;
        bad_seed[0] ^= 1;
        assert!(matches!(
            DurableKernel::open_existing(&work_dir, CHAIN_ID, bad_seed, boot_nonce),
            Err(PersistError::MacVerificationFailed)
        ));
        assert!(DurableKernel::open_existing(&work_dir, CHAIN_ID + 1, seed, boot_nonce).is_err());
        assert!(matches!(
            DurableKernel::open_or_genesis_on_shard(&work_dir, CHAIN_ID, 1, comm_root, seed, boot_nonce, &[]),
            Err(PersistError::CorruptManifest)
        ));
        cases_verified += 3;
    }

    assert!(
        cases_verified >= 1_000,
        "expected >= 1,000 DurableKernel crash-matrix cases, verified {cases_verified}"
    );

    let _ = fs::remove_dir_all(&base_dir);
    let _ = fs::remove_dir_all(&work_dir);
}

// ============================================================================
// 2. Frozen-Kernel Unfreeze-Immunity Crash Matrix (NEVER Unfreezes!)
// ============================================================================

#[test]
fn test_exhaustive_frozen_kernel_unfreeze_immunity_crash_matrix() {
    let base_dir = make_temp_dir("dk_frozen_golden");
    let work_dir = make_temp_dir("dk_frozen_work");
    let (signers, pubkeys, comm_root) =
        make_sorted_committee([[5u8; 32], [6u8; 32], [7u8; 32], [8u8; 32]]);
    let seed = [0x99u8; 32];
    let boot_nonce = [0xD1u8; 32];

    let pre_freeze_manifest: Vec<u8>;
    let pre_freeze_anchor: Vec<u8>;
    let frozen_golden: GoldenKernelState;

    {
        let mut dk = DurableKernel::open_or_genesis(
            &base_dir,
            CHAIN_ID,
            comm_root,
            seed,
            [0u8; 32],
            &[([0x11u8; 32], 50 * VERN_PER_VRNM)],
        )
        .unwrap();

        // Commit wave 1 normally (seq=1)
        let mut p1 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 1,
            new_view: 1,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(0),
            open_pools: &[],
            shield_deposits: &[],
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: None,
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: None,
        };
        let c1 = dk.preview_candidate_header(&p1).unwrap();
        p1.proposed_header_hash = c1.compute_header_hash();
        p1.claimed_header_bytes = Some(c1.to_canonical_bytes());
        let qc1 = sign_finality_qc(
            CHAIN_ID,
            0,
            1,
            1,
            p1.proposed_header_hash,
            comm_root,
            &signers,
            &pubkeys,
            0,
        );
        dk.commit_wave(&p1, &qc1).unwrap();
        pre_freeze_manifest = fs::read(base_dir.join("MANIFEST.current")).unwrap();
        pre_freeze_anchor = fs::read(base_dir.join("MANIFEST.anchor")).unwrap();

        // Trigger canonically-bound Byzantine invalid state freeze at seq=2!
        let mut bad_p = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 2,
            new_view: 2,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(0),
            open_pools: &[],
            shield_deposits: &[],
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: Some((9, 9, [0xF0u8; 32])),
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: None,
        };
        let mut claimed = dk.header().to_canonical_bytes();
        claimed[10..18].copy_from_slice(&2u64.to_le_bytes());
        claimed[26..34].copy_from_slice(&2u64.to_le_bytes());
        claimed[34..42].copy_from_slice(&2u64.to_le_bytes());
        claimed[191..223].copy_from_slice(&compute_wave_ops_root(&bad_p));
        claimed[319..351].copy_from_slice(&dk.header().compute_header_hash());
        let bad_hash = compute_header_hash_from_bytes(&claimed);
        bad_p.proposed_header_hash = bad_hash;
        bad_p.claimed_header_bytes = Some(claimed);
        let qc_bad = sign_finality_qc(
            CHAIN_ID,
            0,
            2,
            2,
            bad_hash,
            comm_root,
            &signers,
            &pubkeys,
            1,
        );
        assert!(matches!(
            dk.commit_wave(&bad_p, &qc_bad),
            Err(PersistError::QuorumSignedInvalidState { reason_code: 103 })
        ));
        assert!(matches!(
            dk.header().freeze_state(),
            SafetyFreezeState::Frozen {
                reason_code: 103,
                ..
            }
        ));
        frozen_golden = GoldenKernelState::capture(&dk);
    }

    let snap = snapshot_dir_files(&base_dir);
    let frozen_manifest = fs::read(base_dir.join("MANIFEST.current")).unwrap();
    let assert_never_unfrozen = |dir: &Path, case: &str| {
        match DurableKernel::open_existing(dir, CHAIN_ID, seed, boot_nonce) {
            Err(_) => {}
            Ok(dk) => {
                assert!(
                    matches!(dk.header().freeze_state(), SafetyFreezeState::Frozen { .. }),
                    "{case}: CRITICAL VIOLATION - frozen kernel unfroze!"
                );
                frozen_golden.assert_intact(&dk, case);
            }
        }
    };

    // 2a. Attempt direct unfreeze by flipping freeze_tag byte (60 + 51 = 111) to 0 or zeroing freeze block.
    {
        materialize_snapshot(&work_dir, &snap);
        let mut tampered = frozen_manifest.clone();
        tampered[60 + 51] = 0; // SafetyFreezeState::Active tag
        fs::write(work_dir.join("MANIFEST.current"), &tampered).unwrap();
        assert!(DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).is_err());

        for b in &mut tampered[60 + 51..60 + 94] {
            *b = 0;
        }
        fs::write(work_dir.join("MANIFEST.current"), &tampered).unwrap();
        assert!(DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).is_err());
    }

    // 2b. Bitflip EVERY byte in the 43-byte freeze header region + 16-byte MAC region!
    for idx in (60 + 51..60 + 94).chain(MANIFEST_TOTAL_BYTES - 16..MANIFEST_TOTAL_BYTES) {
        materialize_snapshot(&work_dir, &snap);
        let mut flipped = frozen_manifest.clone();
        flipped[idx] ^= 0xFF;
        fs::write(work_dir.join("MANIFEST.current"), &flipped).unwrap();
        assert!(
            DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).is_err(),
            "frozen manifest bitflip at {idx} MUST fail closed"
        );
    }

    // 2c. Rollback MANIFEST.current to pre-freeze seq=1 while MANIFEST.anchor is at frozen seq=2 -> MUST fail closed!
    {
        materialize_snapshot(&work_dir, &snap);
        fs::write(work_dir.join("MANIFEST.current"), &pre_freeze_manifest).unwrap();
        assert!(matches!(
            DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce),
            Err(PersistError::CorruptManifest)
        ));
    }

    // 2d. Crash window: MANIFEST.current is frozen seq=2, MANIFEST.anchor is pre-freeze seq=1 -> MUST recover STILL-FROZEN!
    {
        materialize_snapshot(&work_dir, &snap);
        fs::write(work_dir.join("MANIFEST.anchor"), &pre_freeze_anchor).unwrap();
        let dk = DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).unwrap();
        assert!(matches!(
            dk.header().freeze_state(),
            SafetyFreezeState::Frozen {
                reason_code: 103,
                ..
            }
        ));
        frozen_golden.assert_intact(&dk, "frozen_crash_window_recovery");
    }

    // 2e. Orphan tmp files alongside frozen seq=2 -> recovers STILL-FROZEN!
    {
        materialize_snapshot(&work_dir, &snap);
        fs::write(work_dir.join("MANIFEST.tmp.3"), &pre_freeze_manifest).unwrap();
        fs::write(work_dir.join("delta_3.bin"), b"orphan").unwrap();
        assert_never_unfrozen(&work_dir, "frozen_with_orphans");
    }

    // 2f. Truncations around freeze header & deletions -> NEVER unfreezes!
    for cut in [0usize, 8, 60, 110, 111, 112, 120, 153, 154, 506, 522] {
        materialize_snapshot(&work_dir, &snap);
        fs::write(work_dir.join("MANIFEST.current"), &frozen_manifest[..cut]).unwrap();
        assert_never_unfrozen(&work_dir, &format!("frozen_trunc_{cut}"));
    }
    for missing in ["MANIFEST.current", "MANIFEST.anchor", "delta_1.bin", "state_1.bin"] {
        materialize_snapshot(&work_dir, &snap);
        fs::remove_file(work_dir.join(missing)).unwrap();
        assert!(DurableKernel::open_existing(&work_dir, CHAIN_ID, seed, boot_nonce).is_err());
        if missing == "MANIFEST.current" {
            assert!(matches!(
                DurableKernel::open_or_genesis(&work_dir, CHAIN_ID, comm_root, seed, boot_nonce, &[]),
                Err(PersistError::MissingWalOrManifest)
            ));
        }
    }

    let _ = fs::remove_dir_all(&base_dir);
    let _ = fs::remove_dir_all(&work_dir);
    let _ = KERNEL_HEADER_BYTES;
}

// ============================================================================
// 3. OtsWalStore Exhaustive Byte-by-Byte Truncation, Bitflip & Monotonicity Matrix
// ============================================================================

#[test]
fn test_exhaustive_ots_wal_truncation_bitflip_and_monotonic_crash_matrix() {
    let base_dir = make_temp_dir("ots_golden");
    let work_dir = make_temp_dir("ots_work");
    let seed = [0x63u8; 32];

    let wal_at_4: Vec<u8>;
    let hwm_at_4: Vec<u8>;
    let wal_at_5: Vec<u8>;
    let hwm_at_5: Vec<u8>;
    let wal_at_6: Vec<u8>;

    {
        let mut wal = OtsWalStore::open(&base_dir, CHAIN_ID, seed).unwrap();
        for i in 0u64..4u64 {
            let leaf = wal.burn_leaf_and_fsync([i as u8; 32], 1).unwrap();
            assert_eq!(leaf.consume_for_signing(|idx, _, _| idx), i);
        }
        assert_eq!(wal.next_leaf_index(), 4);
        wal_at_4 = fs::read(base_dir.join(NEST_OTS_WAL_FILE)).unwrap();
        hwm_at_4 = fs::read(base_dir.join(NEST_OTS_HWM_FILE)).unwrap();

        let l4 = wal.burn_leaf_and_fsync([0x44u8; 32], 2).unwrap();
        assert_eq!(l4.consume_for_signing(|idx, _, _| idx), 4);
        assert_eq!(wal.next_leaf_index(), 5);
        wal_at_5 = fs::read(base_dir.join(NEST_OTS_WAL_FILE)).unwrap();
        hwm_at_5 = fs::read(base_dir.join(NEST_OTS_HWM_FILE)).unwrap();

        let l5 = wal.burn_leaf_and_fsync([0x55u8; 32], 2).unwrap();
        assert_eq!(l5.consume_for_signing(|idx, _, _| idx), 5);
        wal_at_6 = fs::read(base_dir.join(NEST_OTS_WAL_FILE)).unwrap();
    }

    assert_eq!(wal_at_5.len(), OTS_WAL_LEN);
    assert_eq!(hwm_at_5.len(), OTS_HWM_LEN);

    let write_pair = |dir: &Path, wal_b: &[u8], hwm_b: &[u8]| {
        let _ = fs::remove_dir_all(dir);
        fs::create_dir_all(dir).unwrap();
        fs::write(dir.join(NEST_OTS_WAL_FILE), wal_b).unwrap();
        fs::write(dir.join(NEST_OTS_HWM_FILE), hwm_b).unwrap();
    };

    let mut cases_verified = 0usize;

    // 3a. Exhaustive truncation of EVERY length 0..81 of nest_ots_wal.bin + trailing bytes!
    for cut in 0..OTS_WAL_LEN {
        write_pair(&work_dir, &wal_at_5[..cut], &hwm_at_5);
        assert!(
            OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed).is_err(),
            "nest_ots_wal.bin truncated to {cut} MUST fail closed"
        );
        cases_verified += 1;
    }
    for extra in [1usize, 16usize] {
        let mut ext = wal_at_5.clone();
        ext.extend(std::iter::repeat_n(0xCCu8, extra));
        write_pair(&work_dir, &ext, &hwm_at_5);
        assert!(OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed).is_err());
        cases_verified += 1;
    }

    // 3b. Exhaustive truncation of EVERY length 0..48 of nest_ots_hwm.bin + trailing bytes!
    for cut in 0..OTS_HWM_LEN {
        write_pair(&work_dir, &wal_at_5, &hwm_at_5[..cut]);
        assert!(
            OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed).is_err(),
            "nest_ots_hwm.bin truncated to {cut} MUST fail closed"
        );
        cases_verified += 1;
    }
    for extra in [1usize, 16usize] {
        let mut ext = hwm_at_5.clone();
        ext.extend(std::iter::repeat_n(0xCCu8, extra));
        write_pair(&work_dir, &wal_at_5, &ext);
        assert!(OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed).is_err());
        cases_verified += 1;
    }

    // 3c. Exhaustive single-bitflip across ALL 81 bytes of nest_ots_wal.bin!
    for byte_idx in 0..OTS_WAL_LEN {
        let mut flipped = wal_at_5.clone();
        flipped[byte_idx] ^= 1u8 << (byte_idx % 8);
        write_pair(&work_dir, &flipped, &hwm_at_5);
        assert!(
            OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed).is_err(),
            "nest_ots_wal.bin bitflip at byte {byte_idx} MUST fail closed"
        );
        cases_verified += 1;
    }
    // Plus all 8 bit positions on critical WAL offsets (magic[0], next_leaf[8], tier[48], mac_salt[49], mac[65], mac[80])
    for &byte_idx in &[0usize, 8, 15, 48, 49, 65, 80] {
        for bit in 0u8..8u8 {
            let mut flipped = wal_at_5.clone();
            flipped[byte_idx] ^= 1u8 << bit;
            write_pair(&work_dir, &flipped, &hwm_at_5);
            assert!(OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed).is_err());
            cases_verified += 1;
        }
    }

    // 3d. Exhaustive single-bitflip across ALL 48 bytes of nest_ots_hwm.bin!
    for byte_idx in 0..OTS_HWM_LEN {
        let mut flipped = hwm_at_5.clone();
        flipped[byte_idx] ^= 1u8 << (byte_idx % 8);
        write_pair(&work_dir, &wal_at_5, &flipped);
        assert!(
            OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed).is_err(),
            "nest_ots_hwm.bin bitflip at byte {byte_idx} MUST fail closed"
        );
        cases_verified += 1;
    }
    for &byte_idx in &[0usize, 8, 16, 32, 47] {
        for bit in 0u8..8u8 {
            let mut flipped = hwm_at_5.clone();
            flipped[byte_idx] ^= 1u8 << bit;
            write_pair(&work_dir, &wal_at_5, &flipped);
            assert!(OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed).is_err());
            cases_verified += 1;
        }
    }

    // 3e. Monotonic crash-window recovery, rollback rejection, gap > 1 rejection, missing files & residue!
    // Crash window: WAL=5, HWM=4 -> MUST recover cleanly to next_leaf=5 (NEVER regress to 4!), advance HWM, next burn = 5!
    {
        write_pair(&work_dir, &wal_at_5, &hwm_at_4);
        let mut recovered = OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed).unwrap();
        assert_eq!(recovered.next_leaf_index(), 5, "leaf MUST NOT regress below 5");
        let next = recovered.burn_leaf_and_fsync([0xABu8; 32], 1).unwrap();
        assert_eq!(next.consume_for_signing(|idx, _, _| idx), 5);
        assert_eq!(recovered.next_leaf_index(), 6);
        cases_verified += 1;
    }

    // Rollback: WAL=4, HWM=5 -> MUST fail closed (CorruptWal)!
    {
        write_pair(&work_dir, &wal_at_4, &hwm_at_5);
        assert!(matches!(
            OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed),
            Err(PersistError::CorruptWal)
        ));
        cases_verified += 1;
    }

    // Gap > 1: WAL=6, HWM=4 -> MUST fail closed (CorruptWal)!
    {
        write_pair(&work_dir, &wal_at_6, &hwm_at_4);
        assert!(matches!(
            OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed),
            Err(PersistError::CorruptWal)
        ));
        cases_verified += 1;
    }

    // Missing WAL or HWM -> fail closed on BOTH open() and open_existing() (NEVER reset to leaf 0!)
    {
        write_pair(&work_dir, &wal_at_5, &hwm_at_5);
        fs::remove_file(work_dir.join(NEST_OTS_WAL_FILE)).unwrap();
        assert!(matches!(
            OtsWalStore::open(&work_dir, CHAIN_ID, seed),
            Err(PersistError::MissingWalOrManifest)
        ));
        assert!(matches!(
            OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed),
            Err(PersistError::MissingWalOrManifest)
        ));

        write_pair(&work_dir, &wal_at_5, &hwm_at_5);
        fs::remove_file(work_dir.join(NEST_OTS_HWM_FILE)).unwrap();
        assert!(matches!(
            OtsWalStore::open(&work_dir, CHAIN_ID, seed),
            Err(PersistError::MissingWalOrManifest)
        ));
        assert!(matches!(
            OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed),
            Err(PersistError::MissingWalOrManifest)
        ));
        cases_verified += 4;
    }

    // Both missing but .tmp residue exists -> open() MUST fail closed (NEVER reset to leaf 0!)
    for tmp_name in ["nest_ots_wal.bin.tmp.5", "nest_ots_hwm.bin.tmp.5"] {
        let _ = fs::remove_dir_all(&work_dir);
        fs::create_dir_all(&work_dir).unwrap();
        fs::write(work_dir.join(tmp_name), b"partial_tmp").unwrap();
        assert!(matches!(
            OtsWalStore::open(&work_dir, CHAIN_ID, seed),
            Err(PersistError::MissingWalOrManifest)
        ));
        cases_verified += 1;
    }

    // Stale .tmp residue alongside valid WAL=5 + HWM=5 -> recovers cleanly to 5 and prunes tmp!
    {
        write_pair(&work_dir, &wal_at_5, &hwm_at_5);
        fs::write(work_dir.join("nest_ots_wal.bin.tmp.6"), b"stale").unwrap();
        fs::write(work_dir.join("nest_ots_hwm.bin.tmp.6"), b"stale").unwrap();
        let recovered = OtsWalStore::open_existing(&work_dir, CHAIN_ID, seed).unwrap();
        assert_eq!(recovered.next_leaf_index(), 5);
        assert!(!work_dir.join("nest_ots_wal.bin.tmp.6").exists());
        assert!(!work_dir.join("nest_ots_hwm.bin.tmp.6").exists());
        cases_verified += 1;
    }

    // Wrong seed / wrong chain_id -> MacVerificationFailed!
    {
        write_pair(&work_dir, &wal_at_5, &hwm_at_5);
        let mut bad_seed = seed;
        bad_seed[31] ^= 1;
        assert!(matches!(
            OtsWalStore::open_existing(&work_dir, CHAIN_ID, bad_seed),
            Err(PersistError::MacVerificationFailed)
        ));
        assert!(matches!(
            OtsWalStore::open_existing(&work_dir, CHAIN_ID + 1, seed),
            Err(PersistError::MacVerificationFailed)
        ));
        cases_verified += 2;
    }

    assert!(
        cases_verified >= 350,
        "expected >= 350 OtsWalStore crash-matrix cases, verified {cases_verified}"
    );

    let _ = fs::remove_dir_all(&base_dir);
    let _ = fs::remove_dir_all(&work_dir);
}
