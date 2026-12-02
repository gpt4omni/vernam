//! End-to-end integration tests for `vernam-persist::DurableKernel`, multi-wave commits,
//! authenticated `ExpressTx` / `CreateAndFundAccount` / `ShieldDepositTx` /
//! `AuthenticatedShieldWithdraw`, quorum-authenticated SPDZ sum audit migration, 2-phase
//! epoch barrier, reboot recovery with persisted `TurnstileRegistry` + `pop_replay_nonces`
//! (`CRIT-02`), exclusive lockfile + fail-closed missing WAL/manifest (`HIGH-01`),
//! freeze-I/O fail-closed latch (`LOW-05`), manifest tamper rejection, and `BootStatusAck`
//! committee-root + 2-Sybil defense (`CRIT-03`).

use std::fs;
use std::path::PathBuf;

use vernam_persist::{
    AccountId, AuthenticatedShieldWithdraw, CreateAndFundAccount, DurableKernel,
    EpochBarrierAction, EpochPhase, ExpressTx, NEST_OTS_WAL_FILE, OtsWalStore, PersistError,
    SafetyFreezeState, ShieldDepositTx, ShieldWithdrawTx, WaveProposal,
};
use vernam_primitives::bft_sm::compute_bft_params;
use vernam_primitives::domains::{DomainTag, ReplayContext};
use vernam_primitives::field::{PublicField, SecretField};
use vernam_primitives::proof_tokens::{
    BootQuorumMode, BootStatusAck, CanonicalAuthPayload, PhaseHeaderFinality, PhasePrepare,
    PhaseShieldWithdraw, PhaseTurnstileAudit, QuorumVoteInput, VerifiedAuth, VerifiedQuorumCert,
    compute_boot_ack_tag, compute_committee_root, compute_keyed_auth_tag, compute_qc_vote_tag,
    derive_signer_addr,
};
use vernam_primitives::spdz::{EpochTaintLatch, SpdzKernelError, verify_mac_residuals_with_token};
use vernam_primitives::supply::VERN_PER_VRNM;
use vernam_primitives::turnstile::{
    ShieldedPoolId, TurnstileSolvencyAnomaly, compute_turnstile_audit_transcript_digest,
};

fn temp_dir(tag: &str) -> PathBuf {
    let p = std::env::temp_dir().join(format!("vernam_e2e_{}_{}", std::process::id(), tag));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).unwrap();
    p
}

fn sign_header_qc(
    chain_id: u64,
    epoch: u64,
    height: u64,
    view: u64,
    digest: [u8; 32],
    comm_root: [u8; 32],
    keys: &[[u8; 32]; 4],
) -> VerifiedQuorumCert<PhaseHeaderFinality> {
    let params = compute_bft_params(4).unwrap();
    let ctx = ReplayContext::new(chain_id, 0, epoch, 0, DomainTag::BftHeaderFinality);
    let votes = [
        QuorumVoteInput {
            validator_id: 0,
            tag: compute_qc_vote_tag(&keys[0], &ctx, height, view, &digest, &comm_root),
        },
        QuorumVoteInput {
            validator_id: 1,
            tag: compute_qc_vote_tag(&keys[1], &ctx, height, view, &digest, &comm_root),
        },
        QuorumVoteInput {
            validator_id: 2,
            tag: compute_qc_vote_tag(&keys[2], &ctx, height, view, &digest, &comm_root),
        },
    ];
    VerifiedQuorumCert::verify_and_mint(ctx, height, view, digest, comm_root, params, keys, &votes)
        .unwrap()
}

fn sign_withdraw_qc(
    chain_id: u64,
    epoch: u64,
    pool_id: ShieldedPoolId,
    height: u64,
    view: u64,
    payload_digest: [u8; 32],
    comm_root: [u8; 32],
    keys: &[[u8; 32]; 4],
) -> VerifiedQuorumCert<PhaseShieldWithdraw> {
    let params = compute_bft_params(4).unwrap();
    let ctx = ReplayContext::new(chain_id, 0, epoch, pool_id.0, DomainTag::ShieldWithdrawAuth);
    let votes = [
        QuorumVoteInput {
            validator_id: 0,
            tag: compute_qc_vote_tag(&keys[0], &ctx, height, view, &payload_digest, &comm_root),
        },
        QuorumVoteInput {
            validator_id: 1,
            tag: compute_qc_vote_tag(&keys[1], &ctx, height, view, &payload_digest, &comm_root),
        },
        QuorumVoteInput {
            validator_id: 2,
            tag: compute_qc_vote_tag(&keys[2], &ctx, height, view, &payload_digest, &comm_root),
        },
    ];
    VerifiedQuorumCert::verify_and_mint(
        ctx,
        height,
        view,
        payload_digest,
        comm_root,
        params,
        keys,
        &votes,
    )
    .unwrap()
}

fn sign_auth<T: CanonicalAuthPayload>(
    payload: T,
    ctx: ReplayContext,
    expected_domain: DomainTag,
    signer_key: &[u8; 32],
    ots_leaf: u64,
) -> VerifiedAuth<T> {
    let addr = derive_signer_addr(signer_key);
    let dig = payload.canonical_payload_digest();
    let tag = compute_keyed_auth_tag(signer_key, &addr, ots_leaf, &ctx, &dig);
    VerifiedAuth::verify_and_mint(payload, ctx, expected_domain, addr, signer_key, ots_leaf, &tag)
        .unwrap()
}

#[test]
fn test_durable_kernel_full_lifecycle_reboot_shielded_withdraw_and_pop_replay_protection() {
    let dir = temp_dir("lifecycle");
    let keys = [[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]];
    let comm_root = compute_committee_root(&keys);
    let seed = [0x22u8; 32];

    let alice_key = [0xA1u8; 32];
    let bob_key = [0xB2u8; 32];
    let charlie_key = [0xC3u8; 32];
    let alice_addr = derive_signer_addr(&alice_key);
    let bob_addr = derive_signer_addr(&bob_key);
    let charlie_addr = derive_signer_addr(&charlie_key);

    let pop_nonce_wave1 = [0x77u8; 32];
    let committed_h2_mst: [u8; 32];
    let committed_h2_sum: u64;
    let committed_h2_draining_root: [u8; 32];
    let pid: ShieldedPoolId;

    {
        let mut dk = DurableKernel::open_or_genesis(
            &dir,
            1,
            comm_root,
            seed,
            [0u8; 32],
            &[(alice_addr, 100 * VERN_PER_VRNM), (bob_addr, 50 * VERN_PER_VRNM)],
        )
        .unwrap();
        pid = dk.open_shielded_pool(1_000 * VERN_PER_VRNM).unwrap();
        dk.try_reserve_for_wave(4, 16).unwrap();

        // Wave 1: Authenticated Express transfer + CreateAndFundAccount (Charlie) +
        // Authenticated Shielded Deposit + PoP submission + BeginResharingDrain.
        let express = [sign_auth(
            ExpressTx {
                sender_id: AccountId(0),
                recipient_id: AccountId(1),
                amount: 10 * VERN_PER_VRNM,
                fee: 100,
                ots_leaf: 0,
            },
            ReplayContext::new(1, 0, 0, 0, DomainTag::ExpressTxAuth),
            DomainTag::ExpressTxAuth,
            &alice_key,
            0,
        )];
        let create_charlie = [sign_auth(
            CreateAndFundAccount {
                sender_id: AccountId(0),
                recipient_addr: charlie_addr,
                amount: 5 * VERN_PER_VRNM,
                fee: 50,
                ots_leaf: 1,
            },
            ReplayContext::new(1, 0, 0, 0, DomainTag::CreateAndFundAccountAuth),
            DomainTag::CreateAndFundAccountAuth,
            &alice_key,
            1,
        )];
        let deposits = [sign_auth(
            ShieldDepositTx {
                pool_id: pid,
                sender_id: AccountId(1),
                amount: 20 * VERN_PER_VRNM,
            },
            ReplayContext::new(1, 0, 0, pid.0, DomainTag::ShieldDepositAuth),
            DomainTag::ShieldDepositAuth,
            &bob_key,
            0,
        )];
        let f1_rotations = [pid]; // f=1 SPDZ abort rotates spdz_epoch 0 -> 1 without freezing!

        let mut p1 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            new_height: 1,
            new_view: 0,
            slash_bond_amount: 0,
            slashed_validators: &[],
            unbond_amount: 0,
            unbond_recipient: None,
            bond_amount: 10 * VERN_PER_VRNM,
            bond_sender: Some(AccountId(0)),
            mint_epoch: Some((0, AccountId(0))),
            express_txs: &express,
            create_and_fund_txs: &create_charlie,
            fee_recipient: AccountId(1),
            shield_deposits: &deposits,
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &f1_rotations,
            pop_submission: Some((0, 1, pop_nonce_wave1)),
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: Some(EpochBarrierAction::BeginResharingDrain),
        };
        let cand1 = dk.preview_candidate_header(&p1).unwrap();
        p1.proposed_header_hash = cand1.compute_header_hash();

        // Record PrepareQC first to verify live LockState integration!
        let prep_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BftVotePrepare);
        let params = compute_bft_params(4).unwrap();
        let prep_votes = [
            QuorumVoteInput {
                validator_id: 0,
                tag: compute_qc_vote_tag(
                    &keys[0],
                    &prep_ctx,
                    1,
                    0,
                    &p1.proposed_header_hash,
                    &comm_root,
                ),
            },
            QuorumVoteInput {
                validator_id: 1,
                tag: compute_qc_vote_tag(
                    &keys[1],
                    &prep_ctx,
                    1,
                    0,
                    &p1.proposed_header_hash,
                    &comm_root,
                ),
            },
            QuorumVoteInput {
                validator_id: 2,
                tag: compute_qc_vote_tag(
                    &keys[2],
                    &prep_ctx,
                    1,
                    0,
                    &p1.proposed_header_hash,
                    &comm_root,
                ),
            },
        ];
        let prep_qc = VerifiedQuorumCert::<PhasePrepare>::verify_and_mint(
            prep_ctx,
            1,
            0,
            p1.proposed_header_hash,
            comm_root,
            params,
            &keys,
            &prep_votes,
        )
        .unwrap();
        dk.record_prepare_qc(&prep_qc).unwrap();
        assert!(dk.lock_state().has_lock);

        let qc1 = sign_header_qc(1, 0, 1, 0, p1.proposed_header_hash, comm_root, &keys);
        let h1 = dk.commit_wave(&p1, &qc1).unwrap();
        assert_eq!(h1.height(), 1);
        assert_eq!(h1.shielded_total_locked(), 20 * VERN_PER_VRNM);
        assert_eq!(
            h1.epoch_phase(),
            EpochPhase::ResharingDrain {
                from_epoch: 0,
                to_epoch: 1
            }
        );
        assert_eq!(h1.freeze_state(), SafetyFreezeState::Active);
        assert_eq!(dk.lock_state().committed_height, 1);
        assert_eq!(dk.lookup_addr(&charlie_addr), Some(AccountId(2)));
        assert_eq!(dk.balance_of(AccountId(2)), Some(5 * VERN_PER_VRNM));
        assert!(dk.has_pop_nonce(&pop_nonce_wave1));

        // Wave 2: Slash BEFORE Unbond + quorum-authenticated SPDZ sum-audit anomaly migration
        // + FinalizeEpochRotation (epoch 0 -> 1).
        let latch = EpochTaintLatch::new(0, 1); // spdz_epoch == 1 after Wave 1 rotation!
        let residuals = [
            SecretField::ZERO,
            SecretField::ZERO,
            SecretField::ZERO,
            SecretField::ZERO,
        ];
        let delta = PublicField::from_u64(1);
        let anomaly = latch
            .with_exclusive_opening(|tok| {
                let receipt = verify_mac_residuals_with_token(tok, &residuals)?;
                let transcript = compute_turnstile_audit_transcript_digest(
                    1,
                    0,
                    0,
                    1,
                    pid,
                    receipt.opening_seq(),
                    &comm_root,
                    delta,
                    receipt.residual_count(),
                    &receipt.residuals_digest(),
                );
                let actx = ReplayContext::new(1, 0, 0, pid.0, DomainTag::FraudCertTurnstile);
                let avotes = [
                    QuorumVoteInput {
                        validator_id: 0,
                        tag: compute_qc_vote_tag(&keys[0], &actx, 2, 1, &transcript, &comm_root),
                    },
                    QuorumVoteInput {
                        validator_id: 1,
                        tag: compute_qc_vote_tag(&keys[1], &actx, 2, 1, &transcript, &comm_root),
                    },
                    QuorumVoteInput {
                        validator_id: 2,
                        tag: compute_qc_vote_tag(&keys[2], &actx, 2, 1, &transcript, &comm_root),
                    },
                ];
                let audit_qc = VerifiedQuorumCert::<PhaseTurnstileAudit>::verify_and_mint(
                    actx, 2, 1, transcript, comm_root, params, &keys, &avotes,
                )
                .unwrap();
                let a = TurnstileSolvencyAnomaly::from_verified_audit(
                    pid, 0, delta, &receipt, &audit_qc,
                )
                .unwrap();
                Ok::<_, SpdzKernelError>((a, receipt))
            })
            .unwrap();
        let anomalies = [anomaly];

        let mut p2 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            new_height: 2,
            new_view: 1,
            slash_bond_amount: 4 * VERN_PER_VRNM,
            slashed_validators: &[AccountId(2)],
            unbond_amount: 6 * VERN_PER_VRNM,
            unbond_recipient: Some(AccountId(0)),
            bond_amount: 0,
            bond_sender: None,
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(1),
            shield_deposits: &[],
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &anomalies,
            spdz_f1_rotations: &[],
            pop_submission: None,
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: Some(EpochBarrierAction::FinalizeEpochRotation),
        };
        let cand2 = dk.preview_candidate_header(&p2).unwrap();
        p2.proposed_header_hash = cand2.compute_header_hash();
        let qc2 = sign_header_qc(1, 0, 2, 1, p2.proposed_header_hash, comm_root, &keys);
        let h2 = *dk.commit_wave(&p2, &qc2).unwrap();
        assert_eq!(h2.height(), 2);
        assert_eq!(h2.epoch(), 1);
        assert_eq!(h2.epoch_phase(), EpochPhase::Active(1));
        assert_eq!(h2.supply().total_bonded, 0);
        assert_eq!(h2.shielded_total_locked(), 20 * VERN_PER_VRNM);
        assert_eq!(dk.draining_pool_count(), 1);
        assert_eq!(dk.lock_state().committed_height, 2);
        committed_h2_mst = h2.mst_root();
        committed_h2_sum = h2.express_balances_sum();
        committed_h2_draining_root = h2.draining_pools_root();
    }

    // Reboot from disk (`CRIT-02`):
    // 1. Must restore TurnstileRegistry (20 VRNM locked in draining pool 1) and pop_replay_nonces.
    // 2. Must enter BootSyncOnly, reject wrong-nonce Sybil ack, and accept >= 2f+1 acks.
    // 3. Wave 3 AFTER reboot: withdraw 12 VRNM from the restored draining pool back to Bob
    //    (proving zero shielded fund loss and zero ConservationMismatch L1 freeze!).
    // 4. Wave 4 AFTER reboot: attempt to replay pop_nonce_wave1 -> MUST be rejected!
    let boot_nonce = [0xEEu8; 32];
    {
        let mut dk_reboot =
            DurableKernel::open_or_genesis(&dir, 1, comm_root, seed, boot_nonce, &[]).unwrap();
        assert_eq!(dk_reboot.header().height(), 2);
        assert_eq!(dk_reboot.header().epoch(), 1);
        assert_eq!(dk_reboot.header().mst_root(), committed_h2_mst);
        assert_eq!(dk_reboot.header().express_balances_sum(), committed_h2_sum);
        assert_eq!(dk_reboot.header().shielded_total_locked(), 20 * VERN_PER_VRNM);
        assert_eq!(dk_reboot.header().draining_pools_root(), committed_h2_draining_root);
        assert_eq!(dk_reboot.draining_pool_count(), 1);
        assert!(dk_reboot.has_pop_nonce(&pop_nonce_wave1));
        assert!(!dk_reboot.boot_sync_gate().is_active());

        let params = compute_bft_params(4).unwrap();
        let boot_ctx = ReplayContext::new(1, 0, 1, 0, DomainTag::BootStatusAck);
        let stale_nonce = [0x01u8; 32];
        let sybil_ack = BootStatusAck::verify_and_mint(
            0,
            boot_ctx,
            stale_nonce,
            2,
            [0u8; 32],
            comm_root,
            &keys,
            &compute_boot_ack_tag(
                &keys[0],
                &boot_ctx,
                0,
                &stale_nonce,
                2,
                &[0u8; 32],
                &comm_root,
            ),
        )
        .unwrap();
        assert!(
            dk_reboot
                .complete_boot_sync(&[sybil_ack], params, BootQuorumMode::ActiveCommitteeCatchUp)
                .is_err()
        );

        let acks: Vec<BootStatusAck> = (0..3u64)
            .map(|vid| {
                BootStatusAck::verify_and_mint(
                    vid,
                    boot_ctx,
                    boot_nonce,
                    2,
                    [0u8; 32],
                    comm_root,
                    &keys,
                    &compute_boot_ack_tag(
                        &keys[vid as usize],
                        &boot_ctx,
                        vid,
                        &boot_nonce,
                        2,
                        &[0u8; 32],
                        &comm_root,
                    ),
                )
                .unwrap()
            })
            .collect();
        dk_reboot
            .complete_boot_sync(&acks, params, BootQuorumMode::CoordinatedTotalRestart)
            .unwrap();
        assert!(dk_reboot.boot_sync_gate().is_active());

        // CRIT-02 regression: Commit Wave 3 withdrawing 12 VRNM from restored draining pool!
        let bob_before = dk_reboot.balance_of(AccountId(1)).unwrap();
        let wd_req = ShieldWithdrawTx {
            pool_id: pid,
            recipient_id: AccountId(1),
            amount: 12 * VERN_PER_VRNM,
        };
        let wd_auth = sign_auth(
            wd_req,
            ReplayContext::new(1, 0, 1, pid.0, DomainTag::ShieldWithdrawAuth),
            DomainTag::ShieldWithdrawAuth,
            &bob_key,
            0,
        );
        let wd_qc = sign_withdraw_qc(
            1,
            1,
            pid,
            3,
            0,
            wd_auth.payload_digest(),
            comm_root,
            &keys,
        );
        let withdrawals = [AuthenticatedShieldWithdraw {
            auth: wd_auth,
            withdraw_qc: wd_qc,
        }];
        let mut p3 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            new_height: 3,
            new_view: 0,
            slash_bond_amount: 0,
            slashed_validators: &[],
            unbond_amount: 0,
            unbond_recipient: None,
            bond_amount: 0,
            bond_sender: None,
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(1),
            shield_deposits: &[],
            shield_withdrawals: &withdrawals,
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: None,
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: None,
        };
        let cand3 = dk_reboot.preview_candidate_header(&p3).unwrap();
        p3.proposed_header_hash = cand3.compute_header_hash();
        let qc3 = sign_header_qc(1, 1, 3, 0, p3.proposed_header_hash, comm_root, &keys);
        let h3 = dk_reboot.commit_wave(&p3, &qc3).unwrap();
        assert_eq!(h3.height(), 3);
        assert_eq!(h3.shielded_total_locked(), 8 * VERN_PER_VRNM);
        assert_eq!(h3.freeze_state(), SafetyFreezeState::Active);
        assert_eq!(
            dk_reboot.balance_of(AccountId(1)),
            Some(bob_before + 12 * VERN_PER_VRNM)
        );

        // CRIT-02 regression: Replaying pop_nonce_wave1 across reboot MUST fail!
        let p4_replay = WaveProposal {
            proposed_header_hash: [0xDDu8; 32],
            new_height: 4,
            new_view: 0,
            slash_bond_amount: 0,
            slashed_validators: &[],
            unbond_amount: 0,
            unbond_recipient: None,
            bond_amount: 0,
            bond_sender: None,
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(1),
            shield_deposits: &[],
            shield_withdrawals: &[],
            spdz_solvency_anomalies: &[],
            spdz_f1_rotations: &[],
            pop_submission: Some((1, 2, pop_nonce_wave1)),
            circuit_ops: None,
            commit_checkpoint_mst: false,
            epoch_barrier: None,
        };
        assert!(dk_reboot.preview_candidate_header(&p4_replay).is_err());
        let qc4_replay = sign_header_qc(1, 1, 4, 0, [0xDDu8; 32], comm_root, &keys);
        assert!(matches!(
            dk_reboot.commit_wave(&p4_replay, &qc4_replay),
            Err(PersistError::QuorumSignedInvalidState { reason_code: 103 })
        ));
    }

    // Tamper 1 byte in MANIFEST.current -> MUST fail MAC verification on boot!
    let manifest_path = dir.join("MANIFEST.current");
    let mut raw = fs::read(&manifest_path).unwrap();
    raw[50] ^= 0x01;
    fs::write(&manifest_path, &raw).unwrap();
    assert!(matches!(
        DurableKernel::open_or_genesis(&dir, 1, comm_root, seed, boot_nonce, &[]),
        Err(PersistError::MacVerificationFailed)
    ));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ots_wal_and_durable_kernel_locking_and_missing_file_fail_closed() {
    let dir = temp_dir("high01_locks");
    let keys = [[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]];
    let comm_root = compute_committee_root(&keys);
    let seed = [0x66u8; 32];

    // 1. OtsWalStore: concurrent open fails with LockContention; deleting nest_ots_wal.bin
    //    while nest_ots_hwm.bin remains fails closed with MissingWalOrManifest!
    {
        let mut wal = OtsWalStore::open(&dir, 1, seed).unwrap();
        assert!(matches!(
            OtsWalStore::open(&dir, 1, seed),
            Err(PersistError::LockContention)
        ));
        let leaf = wal.burn_leaf_and_fsync([0xABu8; 32], 1).unwrap();
        assert_eq!(leaf.consume_for_signing(|i, _, _| i), 0);
    }
    fs::remove_file(dir.join(NEST_OTS_WAL_FILE)).unwrap();
    assert!(matches!(
        OtsWalStore::open(&dir, 1, seed),
        Err(PersistError::MissingWalOrManifest)
    ));

    // 2. DurableKernel: deleting MANIFEST.current while MANIFEST.anchor/state files exist
    //    fails closed with MissingWalOrManifest instead of resetting to genesis!
    let kdir = temp_dir("high01_kernel");
    {
        let dk = DurableKernel::open_or_genesis(&kdir, 1, comm_root, seed, [0u8; 32], &[]).unwrap();
        assert!(matches!(
            DurableKernel::open_or_genesis(&kdir, 1, comm_root, seed, [0u8; 32], &[]),
            Err(PersistError::LockContention)
        ));
        drop(dk);
    }
    fs::remove_file(kdir.join("MANIFEST.current")).unwrap();
    assert!(matches!(
        DurableKernel::open_or_genesis(&kdir, 1, comm_root, seed, [0u8; 32], &[]),
        Err(PersistError::MissingWalOrManifest)
    ));

    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_dir_all(&kdir);
}

#[cfg(unix)]
#[test]
fn test_freeze_io_failure_latches_frozen_in_memory_instead_of_stuck_staged_nonce() {
    use std::os::unix::fs::PermissionsExt;

    let dir = temp_dir("low05_freeze_io");
    let keys = [[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]];
    let comm_root = compute_committee_root(&keys);
    let seed = [0x88u8; 32];

    let mut dk =
        DurableKernel::open_or_genesis(&dir, 1, comm_root, seed, [0u8; 32], &[([1u8; 32], 10_000)])
            .unwrap();

    // Make storage directory read-only so persisting StagedFreezeCommit fails with Io error!
    let orig_perms = fs::metadata(&dir).unwrap().permissions();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o500)).unwrap();

    let bad_digest = [0x42u8; 32];
    let qc = sign_header_qc(1, 0, 1, 0, bad_digest, comm_root, &keys);
    let prop = WaveProposal {
        proposed_header_hash: bad_digest,
        new_height: 1,
        new_view: 0,
        slash_bond_amount: 0,
        slashed_validators: &[],
        unbond_amount: 0,
        unbond_recipient: None,
        bond_amount: 0,
        bond_sender: None,
        mint_epoch: None,
        express_txs: &[],
        create_and_fund_txs: &[],
        fee_recipient: AccountId(0),
        shield_deposits: &[],
        shield_withdrawals: &[],
        spdz_solvency_anomalies: &[],
        spdz_f1_rotations: &[],
        pop_submission: None,
        circuit_ops: None,
        commit_checkpoint_mst: true,
        epoch_barrier: None,
    };
    assert!(matches!(dk.commit_wave(&prop, &qc), Err(PersistError::Io(_))));

    // Restore permissions so cleanup works, and verify subsequent commit_wave returns
    // KernelFrozen (NOT StageAlreadyInFlight)!
    fs::set_permissions(&dir, orig_perms).unwrap();
    assert!(matches!(
        dk.header().freeze_state(),
        SafetyFreezeState::Frozen { .. }
    ));
    assert!(matches!(
        dk.commit_wave(&prop, &qc),
        Err(PersistError::KernelFrozen(_))
    ));

    drop(dk);
    let _ = fs::remove_dir_all(&dir);
}
