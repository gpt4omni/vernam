//! End-to-end integration tests for `vernam-persist::DurableKernel`, multi-wave commits,
//! asymmetric post-quantum authenticated `ExpressTx` / `CreateAndFundAccount` /
//! `ShieldDepositTx` / `AuthenticatedShieldWithdraw`, wave-gated `open_pools` (`MED-02`),
//! shielded deposit/withdrawal replay rejection across reboots (`CRIT-01`), quorum-authenticated
//! SPDZ sum audit migration, 2-phase epoch barrier, lagging reboot catch-up without deadlock
//! (`HIGH-01`, `HIGH-05`), crash-safe OS `try_lock()` (`HIGH-02`), and freeze-I/O fail-closed
//! latch (`LOW-05`).

use std::fs;
use std::path::PathBuf;

use vernam_persist::{
    AccountId, AuthenticatedShieldWithdraw, BondTx, CreateAndFundAccount, DurableKernel,
    EpochBarrierAction, EpochPhase, ExpressTx, KERNEL_HEADER_BYTES, NEST_OTS_WAL_FILE,
    OtsWalStore, PersistError, SafetyFreezeState, ShieldDepositTx, ShieldWithdrawTx, UnbondTx,
    WaveProposal, compute_header_hash_from_bytes, compute_wave_ops_root,
};
use vernam_primitives::bft_sm::compute_bft_params;
use vernam_primitives::domains::{DomainTag, ReplayContext};
use vernam_primitives::field::{PublicField, SecretField};
use vernam_primitives::proof_tokens::{
    BootQuorumMode, BootStatusAck, CanonicalAuthPayload, PhaseHeaderFinality, PhasePrepare,
    PhaseShieldWithdraw, PhaseTurnstileAudit, PqSignerKey, QuorumVoteInput, VerifiedAuth,
    VerifiedQuorumCert, compute_committee_root,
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

fn make_sorted_committee(seeds: [[u8; 32]; 4]) -> ([PqSignerKey; 4], [[u8; 32]; 4], [u8; 32]) {
    let mut signers = [
        PqSignerKey::from_seed(seeds[0], 5).unwrap(),
        PqSignerKey::from_seed(seeds[1], 5).unwrap(),
        PqSignerKey::from_seed(seeds[2], 5).unwrap(),
        PqSignerKey::from_seed(seeds[3], 5).unwrap(),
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
fn sign_header_qc(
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

#[allow(clippy::too_many_arguments)]
fn sign_withdraw_qc(
    chain_id: u64,
    epoch: u64,
    pool_id: ShieldedPoolId,
    height: u64,
    view: u64,
    payload_digest: [u8; 32],
    comm_root: [u8; 32],
    signers: &[PqSignerKey; 4],
    pubkeys: &[[u8; 32]; 4],
    leaf: u64,
) -> VerifiedQuorumCert<PhaseShieldWithdraw> {
    let params = compute_bft_params(4).unwrap();
    let ctx = ReplayContext::new(chain_id, 0, epoch, pool_id.0, DomainTag::ShieldWithdrawAuth);
    let votes = [
        QuorumVoteInput {
            validator_id: 0,
            signature: signers[0]
                .sign_qc_vote(leaf, &ctx, 0, height, view, &payload_digest, &comm_root)
                .unwrap(),
        },
        QuorumVoteInput {
            validator_id: 1,
            signature: signers[1]
                .sign_qc_vote(leaf, &ctx, 1, height, view, &payload_digest, &comm_root)
                .unwrap(),
        },
        QuorumVoteInput {
            validator_id: 2,
            signature: signers[2]
                .sign_qc_vote(leaf, &ctx, 2, height, view, &payload_digest, &comm_root)
                .unwrap(),
        },
    ];
    VerifiedQuorumCert::verify_and_mint(
        ctx,
        height,
        view,
        payload_digest,
        comm_root,
        params,
        pubkeys,
        &votes,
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

#[test]
fn test_durable_kernel_full_lifecycle_reboot_shielded_withdraw_and_pop_replay_protection() {
    let dir = temp_dir("lifecycle");
    let (signers, pubkeys, comm_root) =
        make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
    let seed = [0x22u8; 32];

    let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
    let bob = PqSignerKey::from_seed([0xB2u8; 32], 4).unwrap();
    let charlie = PqSignerKey::from_seed([0xC3u8; 32], 4).unwrap();
    let alice_addr = alice.signer_addr();
    let bob_addr = bob.signer_addr();
    let charlie_addr = charlie.signer_addr();

    let pop_nonce_wave1 = [0x77u8; 32];
    let committed_h2_mst: [u8; 32];
    let committed_h2_sum: u64;
    let committed_h2_draining_root: [u8; 32];
    let committed_h2_hash: [u8; 32];
    let pid = ShieldedPoolId(1);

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
        assert_eq!(dk.next_pool_id(), 1);
        dk.try_reserve_for_wave(4, 16).unwrap();

        // Wave 1: Wave-gated open_pools (MED-02) + Authenticated Express transfer +
        // CreateAndFundAccount (Charlie) + Authenticated Shielded Deposit (with ots_leaf=0) +
        // PoP submission + BeginResharingDrain.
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
            &alice,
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
            &alice,
            1,
        )];
        let deposits = [sign_auth(
            ShieldDepositTx {
                pool_id: pid,
                sender_id: AccountId(1),
                amount: 20 * VERN_PER_VRNM,
                ots_leaf: 0,
            },
            ReplayContext::new(1, 0, 0, pid.0, DomainTag::ShieldDepositAuth),
            DomainTag::ShieldDepositAuth,
            &bob,
            0,
        )];
        let open_caps = [1_000 * VERN_PER_VRNM];
        let f1_rotations = [pid];
        let bonds = [
            sign_auth(
                BondTx {
                    sender_id: AccountId(0),
                    amount: 10 * VERN_PER_VRNM,
                    ots_leaf: 2,
                },
                ReplayContext::new(1, 0, 0, 0, DomainTag::BondStakeAuth),
                DomainTag::BondStakeAuth,
                &alice,
                2,
            ),
            sign_auth(
                BondTx {
                    sender_id: AccountId(1),
                    amount: 4 * VERN_PER_VRNM,
                    ots_leaf: 1,
                },
                ReplayContext::new(1, 0, 0, 0, DomainTag::BondStakeAuth),
                DomainTag::BondStakeAuth,
                &bob,
                1,
            ),
        ];

        let mut p1 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 1,
            new_view: 0,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &bonds,
            mint_epoch: Some((0, AccountId(0))),
            express_txs: &express,
            create_and_fund_txs: &create_charlie,
            fee_recipient: AccountId(1),
            open_pools: &open_caps,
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
        p1.claimed_header_bytes = Some(cand1.to_canonical_bytes());

        // Record PrepareQC first to verify live LockState integration!
        let prep_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BftVotePrepare);
        let params = compute_bft_params(4).unwrap();
        let prep_votes = [
            QuorumVoteInput {
                validator_id: 0,
                signature: signers[0]
                    .sign_qc_vote(0, &prep_ctx, 0, 1, 0, &p1.proposed_header_hash, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 1,
                signature: signers[1]
                    .sign_qc_vote(0, &prep_ctx, 1, 1, 0, &p1.proposed_header_hash, &comm_root)
                    .unwrap(),
            },
            QuorumVoteInput {
                validator_id: 2,
                signature: signers[2]
                    .sign_qc_vote(0, &prep_ctx, 2, 1, 0, &p1.proposed_header_hash, &comm_root)
                    .unwrap(),
            },
        ];
        let prep_qc = VerifiedQuorumCert::<PhasePrepare>::verify_and_mint(
            prep_ctx,
            1,
            0,
            p1.proposed_header_hash,
            comm_root,
            params,
            &pubkeys,
            &prep_votes,
        )
        .unwrap();
        dk.record_prepare_qc(&prep_qc).unwrap();
        assert!(dk.lock_state().has_lock);

        let qc1 = sign_header_qc(
            1,
            0,
            1,
            0,
            p1.proposed_header_hash,
            comm_root,
            &signers,
            &pubkeys,
            1,
        );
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
        let latch = EpochTaintLatch::new(0, 1);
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
                        signature: signers[0]
                            .sign_qc_vote(2, &actx, 0, 2, 1, &transcript, &comm_root)
                            .unwrap(),
                    },
                    QuorumVoteInput {
                        validator_id: 1,
                        signature: signers[1]
                            .sign_qc_vote(2, &actx, 1, 2, 1, &transcript, &comm_root)
                            .unwrap(),
                    },
                    QuorumVoteInput {
                        validator_id: 2,
                        signature: signers[2]
                            .sign_qc_vote(2, &actx, 2, 2, 1, &transcript, &comm_root)
                            .unwrap(),
                    },
                ];
                let audit_qc = VerifiedQuorumCert::<PhaseTurnstileAudit>::verify_and_mint(
                    actx, 2, 1, transcript, comm_root, params, &pubkeys, &avotes,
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
        let alice_unbonds = [sign_auth(
            UnbondTx {
                account_id: AccountId(0),
                amount: 6 * VERN_PER_VRNM,
                ots_leaf: 3,
            },
            ReplayContext::new(1, 0, 0, 0, DomainTag::UnbondStakeAuth),
            DomainTag::UnbondStakeAuth,
            &alice,
            3,
        )];

        // Slash Bob's 4 VRNM bond strictly from Bob's own bonded_balances[1] and unbond 6 VRNM
        // strictly from Alice's own bonded_balances[0] (leaving Alice with 4 VRNM bonded across reboot).
        let mut p2 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 2,
            new_view: 1,
            slash_actions: &[(AccountId(1), 4 * VERN_PER_VRNM)],
            unbond_txs: &alice_unbonds,
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(1),
            open_pools: &[],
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
        p2.claimed_header_bytes = Some(cand2.to_canonical_bytes());
        let qc2 = sign_header_qc(
            1,
            0,
            2,
            1,
            p2.proposed_header_hash,
            comm_root,
            &signers,
            &pubkeys,
            3,
        );
        let h2 = *dk.commit_wave(&p2, &qc2).unwrap();
        assert_eq!(h2.height(), 2);
        assert_eq!(h2.epoch(), 1);
        assert_eq!(h2.epoch_phase(), EpochPhase::Active(1));
        assert_eq!(h2.supply().total_bonded, 4 * VERN_PER_VRNM);
        assert_eq!(dk.bonded_balance_of(AccountId(0)), 4 * VERN_PER_VRNM);
        assert_eq!(dk.bonded_balance_of(AccountId(1)), 0);
        assert_eq!(h2.shielded_total_locked(), 20 * VERN_PER_VRNM);
        assert_eq!(dk.draining_pool_count(), 1);
        assert_eq!(dk.lock_state().committed_height, 2);
        committed_h2_mst = h2.mst_root();
        committed_h2_sum = h2.express_balances_sum();
        committed_h2_draining_root = h2.draining_pools_root();
        committed_h2_hash = h2.compute_header_hash();
    }

    // Reboot from disk:
    // 1. Restore TurnstileRegistry (20 VRNM locked in draining pool 1) and pop_replay_nonces.
    // 2. Reject wrong-nonce AND wrong-shard BootStatusAck (`HIGH-05`), accept >= 2f+1 matching tip hash.
    // 3. Wave 3 AFTER reboot: withdraw 12 VRNM from restored draining pool to Bob with ots_leaf=1 + nullifier.
    // 4. Verify replaying the withdrawal nullifier OR pop_nonce_wave1 fails!
    let boot_nonce = [0xEEu8; 32];
    let wd_nullifier = [0x44u8; 32];
    {
        let mut dk_reboot =
            DurableKernel::open_or_genesis(&dir, 1, comm_root, seed, boot_nonce, &[]).unwrap();
        assert_eq!(dk_reboot.header().height(), 2);
        assert_eq!(dk_reboot.header().epoch(), 1);
        assert_eq!(dk_reboot.header().mst_root(), committed_h2_mst);
        assert_eq!(dk_reboot.header().express_balances_sum(), committed_h2_sum);
        assert_eq!(
            dk_reboot.header().shielded_total_locked(),
            20 * VERN_PER_VRNM
        );
        assert_eq!(
            dk_reboot.header().draining_pools_root(),
            committed_h2_draining_root
        );
        assert_eq!(dk_reboot.draining_pool_count(), 1);
        assert_eq!(dk_reboot.bonded_balance_of(AccountId(0)), 4 * VERN_PER_VRNM);
        assert_eq!(dk_reboot.bonded_balance_of(AccountId(1)), 0);
        assert!(dk_reboot.has_pop_nonce(&pop_nonce_wave1));
        assert!(!dk_reboot.boot_sync_gate().is_active());

        let params = compute_bft_params(4).unwrap();
        let boot_ctx = ReplayContext::new(1, 0, 1, 0, DomainTag::BootStatusAck);
        let stale_nonce = [0x01u8; 32];
        let sybil_sig = signers[0]
            .sign_boot_ack(
                4,
                &boot_ctx,
                0,
                &stale_nonce,
                2,
                &committed_h2_hash,
                &comm_root,
            )
            .unwrap();
        let sybil_ack = BootStatusAck::verify_and_mint(
            0,
            boot_ctx,
            stale_nonce,
            2,
            committed_h2_hash,
            comm_root,
            &pubkeys,
            &sybil_sig,
        )
        .unwrap();
        assert!(
            dk_reboot
                .complete_boot_sync(&[sybil_ack], params, BootQuorumMode::ActiveCommitteeCatchUp)
                .is_err()
        );

        let acks: Vec<BootStatusAck> = (0..3u64)
            .map(|vid| {
                let sig = signers[vid as usize]
                    .sign_boot_ack(
                        5,
                        &boot_ctx,
                        vid,
                        &boot_nonce,
                        2,
                        &committed_h2_hash,
                        &comm_root,
                    )
                    .unwrap();
                BootStatusAck::verify_and_mint(
                    vid,
                    boot_ctx,
                    boot_nonce,
                    2,
                    committed_h2_hash,
                    comm_root,
                    &pubkeys,
                    &sig,
                )
                .unwrap()
            })
            .collect();
        dk_reboot
            .complete_boot_sync(&acks, params, BootQuorumMode::CoordinatedTotalRestart)
            .unwrap();
        assert!(dk_reboot.boot_sync_gate().is_active());

        // Wave 3: Withdraw 12 VRNM from restored draining pool to Bob using ots_leaf = 2
        // (Bob spent ots_leaf = 0 on Wave 1 deposit and ots_leaf = 1 on Wave 1 bond!) + unique nullifier.
        let bob_before = dk_reboot.balance_of(AccountId(1)).unwrap();
        let wd_req = ShieldWithdrawTx {
            pool_id: pid,
            recipient_id: AccountId(1),
            amount: 12 * VERN_PER_VRNM,
            ots_leaf: 2,
            withdraw_nullifier: wd_nullifier,
        };
        let wd_auth = sign_auth(
            wd_req,
            ReplayContext::new(1, 0, 1, pid.0, DomainTag::ShieldWithdrawAuth),
            DomainTag::ShieldWithdrawAuth,
            &bob,
            2,
        );
        let wd_qc = sign_withdraw_qc(
            1,
            1,
            pid,
            3,
            0,
            wd_auth.payload_digest(),
            comm_root,
            &signers,
            &pubkeys,
            6,
        );
        let withdrawals = [AuthenticatedShieldWithdraw {
            auth: wd_auth,
            withdraw_qc: wd_qc,
        }];
        let mut p3 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 3,
            new_view: 0,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(1),
            open_pools: &[],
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
        p3.claimed_header_bytes = Some(cand3.to_canonical_bytes());
        let qc3 = sign_header_qc(
            1,
            1,
            3,
            0,
            p3.proposed_header_hash,
            comm_root,
            &signers,
            &pubkeys,
            7,
        );
        let h3 = dk_reboot.commit_wave(&p3, &qc3).unwrap();
        assert_eq!(h3.height(), 3);
        assert_eq!(h3.shielded_total_locked(), 8 * VERN_PER_VRNM);
        assert_eq!(h3.freeze_state(), SafetyFreezeState::Active);
        assert!(dk_reboot.has_spent_shield_nullifier(&wd_nullifier));
        assert_eq!(
            dk_reboot.balance_of(AccountId(1)),
            Some(bob_before + 12 * VERN_PER_VRNM)
        );

        // Replaying pop_nonce_wave1 across reboot MUST fail!
        let mut p4_replay = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 4,
            new_view: 0,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &[],
            create_and_fund_txs: &[],
            fee_recipient: AccountId(1),
            open_pools: &[],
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
        let mut raw_claimed4: [u8; KERNEL_HEADER_BYTES] = dk_reboot.header().to_canonical_bytes();
        raw_claimed4[10..18].copy_from_slice(&4u64.to_le_bytes());
        raw_claimed4[26..34].copy_from_slice(&0u64.to_le_bytes());
        raw_claimed4[34..42].copy_from_slice(&4u64.to_le_bytes());
        raw_claimed4[191..223].copy_from_slice(&compute_wave_ops_root(&p4_replay));
        raw_claimed4[319..351].copy_from_slice(&dk_reboot.header().compute_header_hash());
        let bad_hash4 = compute_header_hash_from_bytes(&raw_claimed4);
        p4_replay.proposed_header_hash = bad_hash4;
        p4_replay.claimed_header_bytes = Some(raw_claimed4);
        let qc4_replay = sign_header_qc(
            1,
            1,
            4,
            0,
            bad_hash4,
            comm_root,
            &signers,
            &pubkeys,
            8,
        );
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
fn test_high01_lagging_rebooted_node_catches_up_via_commit_catchup_wave_without_deadlock() {
    let dir_leader = temp_dir("high01_leader");
    let dir_lag = temp_dir("high01_lagging");
    let (signers, pubkeys, comm_root) =
        make_sorted_committee([[0x11u8; 32], [0x22u8; 32], [0x33u8; 32], [0x44u8; 32]]);
    let seed = [0x91u8; 32];
    let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
    let bob = PqSignerKey::from_seed([0xB2u8; 32], 4).unwrap();
    let genesis_accts = [(alice.signer_addr(), 100_000), (bob.signer_addr(), 50_000)];

    // Both nodes start from identical genesis and commit Wave 1.
    let mut leader =
        DurableKernel::open_or_genesis(&dir_leader, 1, comm_root, seed, [0u8; 32], &genesis_accts)
            .unwrap();
    let mut lagging =
        DurableKernel::open_or_genesis(&dir_lag, 1, comm_root, seed, [0u8; 32], &genesis_accts)
            .unwrap();

    let mk_tx = |leaf: u64, amt: u64| {
        sign_auth(
            ExpressTx {
                sender_id: AccountId(0),
                recipient_id: AccountId(1),
                amount: amt,
                fee: 10,
                ots_leaf: leaf,
            },
            ReplayContext::new(1, 0, 0, 0, DomainTag::ExpressTxAuth),
            DomainTag::ExpressTxAuth,
            &alice,
            leaf,
        )
    };

    let tx1 = [mk_tx(0, 100)];
    let mut p1 = WaveProposal {
        proposed_header_hash: [0u8; 32],
        claimed_header_bytes: None,
        new_height: 1,
        new_view: 0,
        slash_actions: &[],
        unbond_txs: &[],
        bond_txs: &[],
        mint_epoch: None,
        express_txs: &tx1,
        create_and_fund_txs: &[],
        fee_recipient: AccountId(1),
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
    p1.proposed_header_hash = leader
        .preview_candidate_header(&p1)
        .unwrap()
        .compute_header_hash();
    let qc1 = sign_header_qc(1, 0, 1, 0, p1.proposed_header_hash, comm_root, &signers, &pubkeys, 0);
    leader.commit_wave(&p1, &qc1).unwrap();
    lagging.commit_wave(&p1, &qc1).unwrap();

    // Lagging node shuts down at height 1 while the network commits Wave 2 and Wave 3!
    drop(lagging);

    let tx2 = [mk_tx(1, 200)];
    let mut p2 = WaveProposal {
        proposed_header_hash: [0u8; 32],
        claimed_header_bytes: None,
        new_height: 2,
        new_view: 0,
        slash_actions: &[],
        unbond_txs: &[],
        bond_txs: &[],
        mint_epoch: None,
        express_txs: &tx2,
        create_and_fund_txs: &[],
        fee_recipient: AccountId(1),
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
    p2.proposed_header_hash = leader
        .preview_candidate_header(&p2)
        .unwrap()
        .compute_header_hash();
    let qc2 = sign_header_qc(1, 0, 2, 0, p2.proposed_header_hash, comm_root, &signers, &pubkeys, 1);
    leader.commit_wave(&p2, &qc2).unwrap();

    let tx3 = [mk_tx(2, 300)];
    let mut p3 = WaveProposal {
        proposed_header_hash: [0u8; 32],
        claimed_header_bytes: None,
        new_height: 3,
        new_view: 0,
        slash_actions: &[],
        unbond_txs: &[],
        bond_txs: &[],
        mint_epoch: None,
        express_txs: &tx3,
        create_and_fund_txs: &[],
        fee_recipient: AccountId(1),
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
    p3.proposed_header_hash = leader
        .preview_candidate_header(&p3)
        .unwrap()
        .compute_header_hash();
    let qc3 = sign_header_qc(1, 0, 3, 0, p3.proposed_header_hash, comm_root, &signers, &pubkeys, 2);
    let h3_hash = leader.commit_wave(&p3, &qc3).unwrap().compute_header_hash();

    // Lagging node reboots at height 1 -> enters BootSyncOnly!
    let boot_nonce = [0xBCu8; 32];
    let mut rejoined = DurableKernel::open_existing(&dir_lag, 1, seed, boot_nonce).unwrap();
    assert_eq!(rejoined.header().height(), 1);
    assert!(!rejoined.boot_sync_gate().is_active());

    // HIGH-01: Even with a single (f = 1) Byzantine validator claiming unproven tip u64::MAX,
    // honest QC-backed ack anchors the true tip (3, h3_hash) and NEVER poisons BootSyncOnly!
    let params = compute_bft_params(4).unwrap();
    let boot_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BootStatusAck);
    let sig_honest0 = signers[0]
        .sign_boot_ack(3, &boot_ctx, 0, &boot_nonce, 3, &h3_hash, &comm_root)
        .unwrap();
    let ack_honest0 = BootStatusAck::verify_and_mint_with_tip_qc(
        0, boot_ctx, boot_nonce, 3, h3_hash, comm_root, &pubkeys, &sig_honest0, qc3,
    )
    .unwrap();
    let sig_honest2 = signers[2]
        .sign_boot_ack(3, &boot_ctx, 2, &boot_nonce, 3, &h3_hash, &comm_root)
        .unwrap();
    let ack_honest2 = BootStatusAck::verify_and_mint_with_tip_qc(
        2, boot_ctx, boot_nonce, 3, h3_hash, comm_root, &pubkeys, &sig_honest2, qc3,
    )
    .unwrap();
    let sig_honest3 = signers[3]
        .sign_boot_ack(3, &boot_ctx, 3, &boot_nonce, 3, &h3_hash, &comm_root)
        .unwrap();
    let ack_honest3 = BootStatusAck::verify_and_mint_with_tip_qc(
        3, boot_ctx, boot_nonce, 3, h3_hash, comm_root, &pubkeys, &sig_honest3, qc3,
    )
    .unwrap();
    let sig_byz = signers[1]
        .sign_boot_ack(3, &boot_ctx, 1, &boot_nonce, u64::MAX, &[0xFFu8; 32], &comm_root)
        .unwrap();
    let ack_byz_poison = BootStatusAck::verify_and_mint(
        1,
        boot_ctx,
        boot_nonce,
        u64::MAX,
        [0xFFu8; 32],
        comm_root,
        &pubkeys,
        &sig_byz,
    )
    .unwrap();
    assert!(matches!(
        rejoined.complete_boot_sync(
            &[ack_honest0, ack_honest2, ack_honest3, ack_byz_poison],
            params,
            BootQuorumMode::ActiveCommitteeCatchUp
        ),
        Err(PersistError::BootSyncRequired)
    ));
    assert_eq!(rejoined.boot_sync_gate().observed_peer_tip(), Some((3, h3_hash)));

    // Local proposing/voting/normal commit MUST stay blocked during BootSyncOnly!
    assert!(matches!(
        rejoined.preview_candidate_header(&p2),
        Err(PersistError::BootSyncRequired)
    ));
    assert!(matches!(
        rejoined.commit_wave(&p2, &qc2),
        Err(PersistError::BootSyncRequired)
    ));

    // Apply historical QC-verified catch-up waves 2 and 3!
    let r2 = rejoined.commit_catchup_wave(&p2, &qc2).unwrap();
    assert_eq!(r2.height(), 2);
    assert!(!rejoined.boot_sync_gate().is_active());

    let r3 = rejoined.commit_catchup_wave(&p3, &qc3).unwrap();
    assert_eq!(r3.height(), 3);
    assert_eq!(r3.compute_header_hash(), h3_hash);
    // Automatically transitioned out of BootSyncOnly -> Active once height == 3 & hash matched!
    assert!(rejoined.boot_sync_gate().is_active());
    assert_eq!(rejoined.balance_of(AccountId(1)), leader.balance_of(AccountId(1)));

    drop(rejoined);
    drop(leader);
    let _ = fs::remove_dir_all(&dir_leader);
    let _ = fs::remove_dir_all(&dir_lag);
}

#[test]
fn test_ots_wal_and_durable_kernel_locking_and_missing_file_fail_closed() {
    let dir = temp_dir("high02_locks");
    let (_, _, comm_root) =
        make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
    let seed = [0x66u8; 32];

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

    let kdir = temp_dir("high02_kernel");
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
    let (signers, pubkeys, comm_root) =
        make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
    let seed = [0x88u8; 32];

    let mut dk =
        DurableKernel::open_or_genesis(&dir, 1, comm_root, seed, [0u8; 32], &[([1u8; 32], 10_000)])
            .unwrap();

    let orig_perms = fs::metadata(&dir).unwrap().permissions();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o500)).unwrap();

    let mut prop = WaveProposal {
        proposed_header_hash: [0u8; 32],
        claimed_header_bytes: None,
        new_height: 1,
        new_view: 0,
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
        pop_submission: Some((7, 7, [0x42u8; 32])),
        circuit_ops: None,
        commit_checkpoint_mst: true,
        epoch_barrier: None,
    };
    let mut raw_claimed: [u8; KERNEL_HEADER_BYTES] = dk.header().to_canonical_bytes();
    raw_claimed[10..18].copy_from_slice(&1u64.to_le_bytes());
    raw_claimed[26..34].copy_from_slice(&0u64.to_le_bytes());
    raw_claimed[34..42].copy_from_slice(&1u64.to_le_bytes());
    raw_claimed[191..223].copy_from_slice(&compute_wave_ops_root(&prop));
    raw_claimed[319..351].copy_from_slice(&dk.header().compute_header_hash());
    let bad_digest = compute_header_hash_from_bytes(&raw_claimed);
    prop.proposed_header_hash = bad_digest;
    prop.claimed_header_bytes = Some(raw_claimed);
    let qc = sign_header_qc(1, 0, 1, 0, bad_digest, comm_root, &signers, &pubkeys, 0);
    assert!(matches!(dk.commit_wave(&prop, &qc), Err(PersistError::Io(_))));

    fs::set_permissions(&dir, orig_perms).unwrap();
    assert!(matches!(
        dk.header().freeze_state(),
        SafetyFreezeState::Frozen { .. }
    ));
    // Handle is both frozen AND io_halted after freeze-manifest I/O failure.
    assert!(matches!(
        dk.commit_wave(&prop, &qc),
        Err(PersistError::IoHaltedRequiresReload | PersistError::KernelFrozen(_))
    ));

    drop(dk);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_high03_orphan_payload_cleanup_on_pre_rename_error_and_reboot() {
    let dir = temp_dir("high03_orphan_cleanup");
    let (signers, pubkeys, comm_root) =
        make_sorted_committee([[0x10u8; 32], [0x20u8; 32], [0x30u8; 32], [0x40u8; 32]]);
    let seed = [0x99u8; 32];
    let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
    let bob = PqSignerKey::from_seed([0xB2u8; 32], 4).unwrap();

    let h1_hash: [u8; 32];
    {
        let mut dk = DurableKernel::open_or_genesis(
            &dir,
            1,
            comm_root,
            seed,
            [0u8; 32],
            &[(alice.signer_addr(), 100_000), (bob.signer_addr(), 50_000)],
        )
        .unwrap();

        // 1. Transient pre-rename I/O error mid-`write_payloads_and_fsync`:
        // Block `hwm_1.bin` with a directory so `delta_1.bin` is created and then `hwm_1.bin` fails!
        let tx1 = [sign_auth(
            ExpressTx {
                sender_id: AccountId(0),
                recipient_id: AccountId(1),
                amount: 1_000,
                fee: 10,
                ots_leaf: 0,
            },
            ReplayContext::new(1, 0, 0, 0, DomainTag::ExpressTxAuth),
            DomainTag::ExpressTxAuth,
            &alice,
            0,
        )];
        let mut p1 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 1,
            new_view: 0,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &tx1,
            create_and_fund_txs: &[],
            fee_recipient: AccountId(1),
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
        let cand1 = dk.preview_candidate_header(&p1).unwrap();
        p1.proposed_header_hash = cand1.compute_header_hash();
        p1.claimed_header_bytes = Some(cand1.to_canonical_bytes());
        let qc1 = sign_header_qc(1, 0, 1, 0, p1.proposed_header_hash, comm_root, &signers, &pubkeys, 0);

        let hwm_blocker = dir.join("hwm_1.bin");
        fs::create_dir(&hwm_blocker).unwrap();
        assert!(matches!(dk.commit_wave(&p1, &qc1), Err(PersistError::Io(_))));
        // Pre-rename cleanup MUST have unlinked `delta_1.bin` and kept handle non-halted!
        assert!(!dir.join("delta_1.bin").exists());
        assert!(!dk.is_io_halted());
        assert_eq!(dk.header().height(), 0);

        // Removing the transient blocker allows retrying Wave 1 cleanly without rebooting!
        fs::remove_dir(&hwm_blocker).unwrap();
        h1_hash = dk.commit_wave(&p1, &qc1).unwrap().compute_header_hash();
        assert_eq!(dk.header().height(), 1);
        assert!(dir.join("delta_1.bin").exists());
        assert!(dir.join("hwm_1.bin").exists());
        assert!(dir.join("state_1.bin").exists());
    }

    // 2. Simulate SIGKILL crash after write_payloads_and_fsync(seq = 2) and before MANIFEST rename:
    // Leave orphan seq=2 (and seq=3) files on disk while MANIFEST.current is still at seq=1!
    fs::write(dir.join("delta_2.bin"), b"orphan_delta_2").unwrap();
    fs::write(dir.join("hwm_2.bin"), b"orphan_hwm_2").unwrap();
    fs::write(dir.join("state_2.bin"), b"orphan_state_2").unwrap();
    fs::write(dir.join("MANIFEST.tmp.2"), b"orphan_manifest_tmp_2").unwrap();
    fs::write(dir.join("MANIFEST.anchor.tmp.2"), b"orphan_anchor_tmp_2").unwrap();
    fs::write(dir.join("delta_3.bin"), b"orphan_delta_3").unwrap();

    // Reboot: `open_existing` MUST unlink all k > 1 orphans while preserving committed k <= 1 files!
    let boot_nonce = [0xD1u8; 32];
    {
        let mut dk2 = DurableKernel::open_existing(&dir, 1, seed, boot_nonce).unwrap();
        assert_eq!(dk2.header().height(), 1);
        assert_eq!(dk2.header().manifest_seq(), 1);
        assert!(dir.join("delta_0.bin").exists());
        assert!(dir.join("delta_1.bin").exists());
        assert!(dir.join("hwm_1.bin").exists());
        assert!(dir.join("state_1.bin").exists());
        assert!(!dir.join("delta_2.bin").exists());
        assert!(!dir.join("hwm_2.bin").exists());
        assert!(!dir.join("state_2.bin").exists());
        assert!(!dir.join("MANIFEST.tmp.2").exists());
        assert!(!dir.join("MANIFEST.anchor.tmp.2").exists());
        assert!(!dir.join("delta_3.bin").exists());

        // Complete boot sync at height 1 with >= 2f+1 (3 of 4) acks and commit Wave 2 cleanly!
        let params = compute_bft_params(4).unwrap();
        let boot_ctx = ReplayContext::new(1, 0, 0, 0, DomainTag::BootStatusAck);
        let acks: Vec<BootStatusAck> = (0..3u64)
            .map(|vid| {
                let sig = signers[vid as usize]
                    .sign_boot_ack(1, &boot_ctx, vid, &boot_nonce, 1, &h1_hash, &comm_root)
                    .unwrap();
                BootStatusAck::verify_and_mint(
                    vid, boot_ctx, boot_nonce, 1, h1_hash, comm_root, &pubkeys, &sig,
                )
                .unwrap()
            })
            .collect();
        dk2.complete_boot_sync(&acks, params, BootQuorumMode::ActiveCommitteeCatchUp)
            .unwrap();
        assert!(dk2.boot_sync_gate().is_active());

        let tx2 = [sign_auth(
            ExpressTx {
                sender_id: AccountId(0),
                recipient_id: AccountId(1),
                amount: 2_000,
                fee: 20,
                ots_leaf: 1,
            },
            ReplayContext::new(1, 0, 0, 0, DomainTag::ExpressTxAuth),
            DomainTag::ExpressTxAuth,
            &alice,
            1,
        )];
        let mut p2 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 2,
            new_view: 0,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &tx2,
            create_and_fund_txs: &[],
            fee_recipient: AccountId(1),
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
        let cand2 = dk2.preview_candidate_header(&p2).unwrap();
        p2.proposed_header_hash = cand2.compute_header_hash();
        p2.claimed_header_bytes = Some(cand2.to_canonical_bytes());
        let qc2 = sign_header_qc(1, 0, 2, 0, p2.proposed_header_hash, comm_root, &signers, &pubkeys, 2);
        let h2 = dk2.commit_wave(&p2, &qc2).unwrap();
        assert_eq!(h2.height(), 2);
        assert_eq!(h2.manifest_seq(), 2);
    }

    // Second reboot confirms Wave 2 persisted cleanly after orphan recovery!
    let dk3 = DurableKernel::open_existing(&dir, 1, seed, [0xD2u8; 32]).unwrap();
    assert_eq!(dk3.header().height(), 2);
    assert_eq!(dk3.header().manifest_seq(), 2);
    assert_eq!(dk3.balance_of(AccountId(0)), Some(100_000 - 1_010 - 2_020));
    drop(dk3);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_prs01_salted_cw_mac_prevents_key_reuse_across_pre_rename_crash_and_cleans_ots_tmp() {
    // 1. DurableKernel: simulate two distinct writes at seq = 1 (pre-rename crash + reboot)
    // and assert their 16-byte mac_salt fields (bytes 40..56) are strictly distinct and non-zero!
    let dir1 = temp_dir("prs01_manifest_a");
    let dir2 = temp_dir("prs01_manifest_b");
    let (signers, pubkeys, comm_root) =
        make_sorted_committee([[0x11u8; 32], [0x22u8; 32], [0x33u8; 32], [0x44u8; 32]]);
    let seed = [0xABu8; 32];
    let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
    let bob = PqSignerKey::from_seed([0xB2u8; 32], 4).unwrap();

    let commit_wave1 = |dir: &std::path::Path, amount: u64, leaf: u64| -> Vec<u8> {
        let mut dk = DurableKernel::open_or_genesis(
            dir,
            1,
            comm_root,
            seed,
            [0u8; 32],
            &[(alice.signer_addr(), 100_000), (bob.signer_addr(), 50_000)],
        )
        .unwrap();
        let tx = [sign_auth(
            ExpressTx {
                sender_id: AccountId(0),
                recipient_id: AccountId(1),
                amount,
                fee: 10,
                ots_leaf: 0,
            },
            ReplayContext::new(1, 0, 0, 0, DomainTag::ExpressTxAuth),
            DomainTag::ExpressTxAuth,
            &alice,
            0,
        )];
        let mut p = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 1,
            new_view: 0,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &tx,
            create_and_fund_txs: &[],
            fee_recipient: AccountId(1),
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
        let cand = dk.preview_candidate_header(&p).unwrap();
        p.proposed_header_hash = cand.compute_header_hash();
        p.claimed_header_bytes = Some(cand.to_canonical_bytes());
        let qc = sign_header_qc(1, 0, 1, 0, p.proposed_header_hash, comm_root, &signers, &pubkeys, leaf);
        dk.commit_wave(&p, &qc).unwrap();
        drop(dk);
        fs::read(dir.join("MANIFEST.current")).unwrap()
    };

    let m1 = commit_wave1(&dir1, 1_000, 0);
    let m2 = commit_wave1(&dir2, 2_000, 1);
    assert_eq!(m1.len(), vernam_persist::durable_kernel::MANIFEST_TOTAL_BYTES);
    assert_eq!(m2.len(), vernam_persist::durable_kernel::MANIFEST_TOTAL_BYTES);
    let salt1 = &m1[40..56];
    let salt2 = &m2[40..56];
    assert_ne!(salt1, &[0u8; 16]);
    assert_ne!(salt2, &[0u8; 16]);
    assert_ne!(
        salt1, salt2,
        "PRS-01: two manifest attempts at the exact same seq MUST use fresh distinct CW-MAC salts"
    );

    // Tampering with mac_salt on disk MUST fail MAC verification!
    let mut tampered = m1.clone();
    tampered[40] ^= 0x01;
    fs::write(dir1.join("MANIFEST.current"), &tampered).unwrap();
    assert!(matches!(
        DurableKernel::open_existing(&dir1, 1, seed, [0x99u8; 32]),
        Err(PersistError::MacVerificationFailed)
    ));

    // 2. OtsWalStore: stale tmp files MUST be cleaned on open_existing, and two attempts at
    // next_leaf = 1 with the same seed MUST derive distinct salted CW-MAC keys!
    let odir1 = temp_dir("prs01_ots_a");
    let odir2 = temp_dir("prs01_ots_b");
    {
        let mut w1 = OtsWalStore::open(&odir1, 1, seed).unwrap();
        let _ = w1.burn_leaf_and_fsync([0x11u8; 32], 1).unwrap();
    }
    // Plant stale tmp files and verify reopen cleans them up cleanly!
    fs::write(odir1.join("nest_ots_wal.bin.tmp.2"), b"stale_wal_tmp").unwrap();
    fs::write(odir1.join("nest_ots_hwm.bin.tmp.2"), b"stale_hwm_tmp").unwrap();
    {
        let w1_reopen = OtsWalStore::open(&odir1, 1, seed).unwrap();
        assert_eq!(w1_reopen.next_leaf_index(), 1);
        assert!(!odir1.join("nest_ots_wal.bin.tmp.2").exists());
        assert!(!odir1.join("nest_ots_hwm.bin.tmp.2").exists());
    }
    {
        let mut w2 = OtsWalStore::open(&odir2, 1, seed).unwrap();
        let _ = w2.burn_leaf_and_fsync([0x22u8; 32], 1).unwrap();
    }
    let wal1 = fs::read(odir1.join(NEST_OTS_WAL_FILE)).unwrap();
    let wal2 = fs::read(odir2.join(NEST_OTS_WAL_FILE)).unwrap();
    assert_ne!(
        &wal1[49..65],
        &wal2[49..65],
        "PRS-01: two OTS WAL writes at same next_leaf MUST use fresh distinct CW-MAC salts"
    );

    let _ = fs::remove_dir_all(&dir1);
    let _ = fs::remove_dir_all(&dir2);
    let _ = fs::remove_dir_all(&odir1);
    let _ = fs::remove_dir_all(&odir2);
}

#[test]
fn test_krn04_post_rename_anchor_failure_leaves_consistent_in_memory_state_and_blocks_all_ops() {
    let dir = temp_dir("krn04_post_rename_anchor_fail");
    let (signers, pubkeys, comm_root) =
        make_sorted_committee([[0x51u8; 32], [0x52u8; 32], [0x53u8; 32], [0x54u8; 32]]);
    let seed = [0xCDu8; 32];
    let alice = PqSignerKey::from_seed([0xA1u8; 32], 4).unwrap();
    let bob = PqSignerKey::from_seed([0xB2u8; 32], 4).unwrap();

    {
        let mut dk = DurableKernel::open_or_genesis(
            &dir,
            1,
            comm_root,
            seed,
            [0u8; 32],
            &[(alice.signer_addr(), 100_000), (bob.signer_addr(), 50_000)],
        )
        .unwrap();

        let tx1 = [sign_auth(
            ExpressTx {
                sender_id: AccountId(0),
                recipient_id: AccountId(1),
                amount: 10_000,
                fee: 100,
                ots_leaf: 0,
            },
            ReplayContext::new(1, 0, 0, 0, DomainTag::ExpressTxAuth),
            DomainTag::ExpressTxAuth,
            &alice,
            0,
        )];
        let mut p1 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            claimed_header_bytes: None,
            new_height: 1,
            new_view: 0,
            slash_actions: &[],
            unbond_txs: &[],
            bond_txs: &[],
            mint_epoch: None,
            express_txs: &tx1,
            create_and_fund_txs: &[],
            fee_recipient: AccountId(1),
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
        let cand1 = dk.preview_candidate_header(&p1).unwrap();
        p1.proposed_header_hash = cand1.compute_header_hash();
        p1.claimed_header_bytes = Some(cand1.to_canonical_bytes());
        let qc1 = sign_header_qc(1, 0, 1, 0, p1.proposed_header_hash, comm_root, &signers, &pubkeys, 0);

        // Block `MANIFEST.anchor.tmp.1` with a directory so `MANIFEST.current` rename succeeds
        // (`manifest_renamed == true`), and then `write_and_verify_anchor` fails with Io!
        let anchor_blocker = dir.join("MANIFEST.anchor.tmp.1");
        fs::create_dir(&anchor_blocker).unwrap();
        assert!(matches!(dk.commit_wave(&p1, &qc1), Err(PersistError::Io(_))));

        // KRN-04: Handle MUST be io_halted AND in-memory ledger() vs header() MUST NOT be torn!
        assert!(dk.is_io_halted());
        assert_eq!(dk.header().height(), 0);
        assert_eq!(
            dk.balance_of(AccountId(0)),
            Some(100_000),
            "KRN-04: balance_of must stay consistent with header() height 0 after post-rename anchor failure"
        );
        assert_eq!(dk.balance_of(AccountId(1)), Some(50_000));

        // KRN-04: complete_boot_sync AND try_reserve_for_wave MUST check io_halted!
        let params = compute_bft_params(4).unwrap();
        assert!(matches!(
            dk.complete_boot_sync(&[], params, BootQuorumMode::ActiveCommitteeCatchUp),
            Err(PersistError::IoHaltedRequiresReload)
        ));
        assert!(matches!(
            dk.try_reserve_for_wave(1, 1),
            Err(PersistError::IoHaltedRequiresReload)
        ));
        assert!(matches!(
            dk.commit_wave(&p1, &qc1),
            Err(PersistError::IoHaltedRequiresReload)
        ));

        fs::remove_dir(&anchor_blocker).unwrap();
    }

    // Reopen monotonically recovers MANIFEST.current at seq=1 and advances MANIFEST.anchor!
    let dk2 = DurableKernel::open_existing(&dir, 1, seed, [0x77u8; 32]).unwrap();
    assert_eq!(dk2.header().height(), 1);
    assert_eq!(dk2.header().manifest_seq(), 1);
    assert_eq!(dk2.balance_of(AccountId(0)), Some(100_000 - 10_100));
    drop(dk2);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_f10_open_or_genesis_on_shard_and_sovereign_policy() {
    let dir = temp_dir("f10_shard_7");
    let (_, _, comm_root) = make_sorted_committee([[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]]);
    let seed = [0x9Au8; 32];
    let genesis = [([0x11u8; 32], 50_000u64)];

    {
        let dk = DurableKernel::open_or_genesis_on_shard(
            &dir, 1, 7, comm_root, seed, [0u8; 32], &genesis,
        )
        .unwrap();
        assert_eq!(dk.header().shard_id(), 7);
        assert_eq!(
            dk.validate_crypto_suite(1, vernam_persist::CryptoSuiteId::HybridWotsUss.as_u16()),
            Ok(vernam_persist::CryptoSuiteId::HybridWotsUss)
        );
        assert!(dk.sovereign_assets().is_empty());
        assert!(dk.sovereign_turnstiles().is_empty());
    }

    // Reopening with mismatched shard_id MUST fail closed!
    assert!(matches!(
        DurableKernel::open_or_genesis_on_shard(&dir, 1, 8, comm_root, seed, [0u8; 32], &genesis),
        Err(PersistError::CorruptManifest)
    ));

    // Reopening with matching shard_id = 7 succeeds!
    let dk_reopen =
        DurableKernel::open_or_genesis_on_shard(&dir, 1, 7, comm_root, seed, [0u8; 32], &genesis)
            .unwrap();
    assert_eq!(dk_reopen.header().shard_id(), 7);
    assert_eq!(dk_reopen.balance_of(AccountId(0)), Some(50_000));
    drop(dk_reopen);

    let _ = fs::remove_dir_all(&dir);
}
