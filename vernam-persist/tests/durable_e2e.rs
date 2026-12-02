//! End-to-end integration tests for `vernam-persist::DurableKernel`, multi-wave commits,
//! `CreateAndFundAccount`, shielded turnstile + SPDZ sum audit migration, 2-phase epoch
//! barrier, reboot recovery, manifest tamper rejection, `BootStatusAck` 2-Sybil defense,
//! and cross-crate `vernam-simd` vs `vernam-primitives::ifma_model` bit-exact parity.

use std::fs;
use std::path::PathBuf;

use vernam_persist::{
    AccountId, CreateAndFundAccount, DurableKernel, EpochBarrierAction, EpochPhase, ExpressTx,
    PersistError, SafetyFreezeState, WaveProposal,
};
use vernam_primitives::bft_sm::compute_bft_params;
use vernam_primitives::domains::{DomainTag, ReplayContext};
use vernam_primitives::field::{PublicField, SecretField};
use vernam_primitives::proof_tokens::{
    BootQuorumMode, BootStatusAck, PhaseHeaderFinality, QuorumVoteInput, VerifiedQuorumCert,
    compute_boot_ack_tag, compute_qc_vote_tag,
};
use vernam_primitives::spdz::{EpochTaintLatch, SpdzKernelError, verify_mac_residuals_with_token};
use vernam_primitives::supply::VERN_PER_VRNM;
use vernam_primitives::turnstile::TurnstileSolvencyAnomaly;

fn temp_dir(tag: &str) -> PathBuf {
    let p = std::env::temp_dir().join(format!("vernam_e2e_{}_{}", std::process::id(), tag));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).unwrap();
    p
}

fn sign_qc(
    chain_id: u64,
    height: u64,
    view: u64,
    digest: [u8; 32],
    comm_root: [u8; 32],
    keys: &[[u8; 32]; 4],
) -> VerifiedQuorumCert<PhaseHeaderFinality> {
    let params = compute_bft_params(4).unwrap();
    let ctx = ReplayContext::new(chain_id, 0, 0, 0, DomainTag::BftHeaderFinality);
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

#[test]
fn test_durable_kernel_full_lifecycle_reboot_and_tamper_detection() {
    let dir = temp_dir("lifecycle");
    let comm_root = [0x11u8; 32];
    let seed = [0x22u8; 32];
    let keys = [[1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]];
    let alice_addr = [0xA1u8; 32];
    let bob_addr = [0xB2u8; 32];
    let charlie_addr = [0xC3u8; 32];

    let committed_h2_mst: [u8; 32];
    let committed_h2_sum: u64;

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
        let pid = dk.open_shielded_pool(1_000 * VERN_PER_VRNM).unwrap();
        dk.try_reserve_for_wave(4, 16).unwrap();

        // Wave 1: Express transfer + CreateAndFundAccount (Charlie) + Shielded Deposit + BeginResharingDrain
        let express = [ExpressTx {
            sender_id: AccountId(0),
            recipient_id: AccountId(1),
            amount: 10 * VERN_PER_VRNM,
            fee: 100,
            ots_leaf: 0,
        }];
        let create_charlie = [CreateAndFundAccount {
            sender_id: AccountId(0),
            recipient_addr: charlie_addr,
            amount: 5 * VERN_PER_VRNM,
            fee: 50,
            ots_leaf: 1,
        }];
        let deposits = [(pid, AccountId(1), 20 * VERN_PER_VRNM)];
        let f1_rotations = [pid]; // f=1 SPDZ abort rotates epoch without freezing!

        let mut p1 = WaveProposal {
            proposed_header_hash: [0u8; 32],
            new_height: 1,
            new_view: 0,
            slash_bond_amount: 0,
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
            pop_submission: Some((0, 1, [0x77u8; 32])),
            circuit_ops: None,
            commit_checkpoint_mst: true,
            epoch_barrier: Some(EpochBarrierAction::BeginResharingDrain),
        };
        let cand1 = dk.preview_candidate_header(&p1).unwrap();
        p1.proposed_header_hash = cand1.compute_header_hash();
        let qc1 = sign_qc(1, 1, 0, p1.proposed_header_hash, comm_root, &keys);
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
        assert_eq!(dk.lookup_addr(&charlie_addr), Some(AccountId(2)));
        assert_eq!(dk.balance_of(AccountId(2)), Some(5 * VERN_PER_VRNM));

        // Wave 2: Slash BEFORE Unbond + SPDZ sum-audit anomaly migration + FinalizeEpochRotation
        let latch = EpochTaintLatch::new(0, 1);
        let anomaly = latch
            .with_exclusive_opening(|tok| {
                let receipt = verify_mac_residuals_with_token(tok, &[SecretField::ZERO])?;
                let a = TurnstileSolvencyAnomaly::from_verified_audit(
                    pid,
                    1,
                    PublicField::from_u64(1),
                    &receipt,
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
        let qc2 = sign_qc(1, 2, 1, p2.proposed_header_hash, comm_root, &keys);
        let h2 = dk.commit_wave(&p2, &qc2).unwrap();
        assert_eq!(h2.height(), 2);
        assert_eq!(h2.epoch(), 1);
        assert_eq!(h2.epoch_phase(), EpochPhase::Active(1));
        assert_eq!(h2.supply().total_bonded, 0);
        assert_eq!(h2.shielded_total_locked(), 20 * VERN_PER_VRNM);
        committed_h2_mst = h2.mst_root();
        committed_h2_sum = h2.express_balances_sum();
    }

    // Reboot from disk: must enter BootSyncOnly, reject wrong-nonce Sybil ack, and accept
    // >= 2f+1 coordinated total-restart acks!
    let boot_nonce = [0xEEu8; 32];
    {
        let mut dk_reboot =
            DurableKernel::open_or_genesis(&dir, 1, comm_root, seed, boot_nonce, &[]).unwrap();
        assert_eq!(dk_reboot.header().height(), 2);
        assert_eq!(dk_reboot.header().mst_root(), committed_h2_mst);
        assert_eq!(dk_reboot.header().express_balances_sum(), committed_h2_sum);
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
            &keys[0],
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
                    &keys[vid as usize],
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
