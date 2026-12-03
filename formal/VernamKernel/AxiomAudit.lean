import VernamKernel

/-!
# VernamKernel.AxiomAudit

Exhaustive kernel axiom audit printing `#print axioms` for EVERY top-level
theorem across the entire `VernamKernel` Ring 1 formal verification workspace.

Verified by `formal/scripts/verify_axioms.sh` to confirm:
- ZERO `sorryAx`
- ZERO `Lean.ofReduceBool`
- ZERO `Lean.trustCompiler`
- ZERO custom axioms (strictly subset of `{propext, Classical.choice, Quot.sound}`).
-/

-- Constants
#print axioms VernamKernel.prime_p_value
#print axioms VernamKernel.max_supply_value
#print axioms VernamKernel.smooth_decay_q60_step_value

-- Field127 + IFMA + Pure-Kernel Pratt Primality of M_127
#print axioms VernamKernel.Field127.reduce_raw_eq_bitwise
#print axioms VernamKernel.Field127.reduce_exact
#print axioms VernamKernel.Field127.add_mod_exact
#print axioms VernamKernel.Field127.sub_mod_exact
#print axioms VernamKernel.Field127.mul_mod_no_overflow_and_exact
#print axioms VernamKernel.Field127.toLimbs_val_and_bounded
#print axioms VernamKernel.Field127.ifma_fma_weak_exact
#print axioms VernamKernel.Field127.ifma_canonicalize_exact
#print axioms VernamKernel.Field127.ifma_mul_model_exact
#print axioms VernamKernel.Field127.ifma_52_52_23_mul_exact
#print axioms VernamKernel.Field127.powModAux_eq
#print axioms VernamKernel.Field127.prime_dvd_mul
#print axioms VernamKernel.Field127.prime_dvd_pow
#print axioms VernamKernel.Field127.prime_dvd_prodPow
#print axioms VernamKernel.Field127.exists_prime_factor
#print axioms VernamKernel.Field127.pratt_primality_and_fermat
#print axioms VernamKernel.Field127.checkPrattFactors_sound
#print axioms VernamKernel.Field127.pratt_from_cert
#print axioms VernamKernel.Field127.prime_2
#print axioms VernamKernel.Field127.m127_pratt_and_fermat
#print axioms VernamKernel.Field127.m127_is_prime
#print axioms VernamKernel.Field127.m127_fermat
#print axioms VernamKernel.Field127.pow_mod_exact
#print axioms VernamKernel.Field127.inv_mod_correct
#print axioms VernamKernel.Field127.mul_mod_eq_zero_iff

-- SupplyTurnstile + Ironwood Draining Map + SPDZ Sum Audit
#print axioms VernamKernel.SupplyTurnstile.q60Mul_mono_left
#print axioms VernamKernel.SupplyTurnstile.q60Mul_le_left
#print axioms VernamKernel.SupplyTurnstile.max_cumulative_supply_monotone
#print axioms VernamKernel.SupplyTurnstile.smoothDecayFactorQ60_le_scale
#print axioms VernamKernel.SupplyTurnstile.smoothDecayFactorQ60_antitone_step
#print axioms VernamKernel.SupplyTurnstile.smoothEpochReward_antitone_step
#print axioms VernamKernel.SupplyTurnstile.smooth_decay_monotone_and_floored
#print axioms VernamKernel.SupplyTurnstile.fee_burn_exact_conservation
#print axioms VernamKernel.SupplyTurnstile.genesis_valid
#print axioms VernamKernel.SupplyTurnstile.stepLedger_preserves_invariant
#print axioms VernamKernel.SupplyTurnstile.global_supply_conservation
#print axioms VernamKernel.SupplyTurnstile.drain_only_zero_escape_inflation
#print axioms VernamKernel.SupplyTurnstile.spdz_sum_audit_soundness
#print axioms VernamKernel.SupplyTurnstile.next_pool_id_nonzero_preserved
#print axioms VernamKernel.SupplyTurnstile.uniqueKeys_of_bool
#print axioms VernamKernel.SupplyTurnstile.assocGet_le_assocSum
#print axioms VernamKernel.SupplyTurnstile.assocSet_preserves_uniqueKeys
#print axioms VernamKernel.SupplyTurnstile.assocGet_assocSet_ne
#print axioms VernamKernel.SupplyTurnstile.assocSum_assocSet_exact
#print axioms VernamKernel.SupplyTurnstile.bonded_custody_conservation
#print axioms VernamKernel.SupplyTurnstile.skipped_epoch_mint_never_bricks

-- SpdzMac + C-01 RLC + AtomicU8 EpochTaintLatch
#print axioms VernamKernel.SpdzMac.it_mac_unique_alpha_solution
#print axioms VernamKernel.SpdzMac.spdz_mac_forgery_bound
#print axioms VernamKernel.SpdzMac.rlc_commit_before_challenge_degree_bound
#print axioms VernamKernel.SpdzMac.post_opening_challenge_c01
#print axioms VernamKernel.SpdzMac.taint_latch_irreversible
#print axioms VernamKernel.SpdzMac.abort_taints_epoch_permanently
#print axioms VernamKernel.SpdzMac.concurrent_taint_blocks_finish_opening
#print axioms VernamKernel.SpdzMac.exclusive_opening_single_query_bound
#print axioms VernamKernel.SpdzMac.atomic_u8_single_query_abort

-- BftBgw + LockState + BootStatusAck + Catch-Up + PSS
#print axioms VernamKernel.BftBgw.bft_quorum_intersection
#print axioms VernamKernel.BftBgw.lock_state_safety
#print axioms VernamKernel.BftBgw.boot_status_ack_honest_intersection
#print axioms VernamKernel.BftBgw.boot_ack_cross_shard_rejected
#print axioms VernamKernel.BftBgw.boot_sync_catchup_liveness
#print axioms VernamKernel.BftBgw.f1_byzantine_boot_ack_cannot_poison_tip
#print axioms VernamKernel.BftBgw.boot_quorum_prevents_stale_tip_unlock
#print axioms VernamKernel.BftBgw.complete_boot_sync_rejects_local_ahead_of_quorum
#print axioms VernamKernel.BftBgw.evalPoly_at_zero
#print axioms VernamKernel.BftBgw.pss_refresh_preserves_secret
#print axioms VernamKernel.BftBgw.bgw_unique_decoding_and_pss

-- CertifiedRandomness + Rational CHSH (Slope 360) + 1-of-M + Multi-Output Chor-Goldreich
#print axioms VernamKernel.CertifiedRandomness.chsh_classical_bound_rejected
#print axioms VernamKernel.CertifiedRandomness.chsh_tsirelson_bound_rejected
#print axioms VernamKernel.CertifiedRandomness.chsh_superclassical_positive_min_entropy
#print axioms VernamKernel.CertifiedRandomness.chsh_convex_tangent_slope_sound
#print axioms VernamKernel.CertifiedRandomness.chsh_rational_min_entropy_bound
#print axioms VernamKernel.CertifiedRandomness.multi_source_one_honest_uniform_survival
#print axioms VernamKernel.CertifiedRandomness.multisource_1_of_m_uniform_survival
#print axioms VernamKernel.CertifiedRandomness.chor_goldreich_bilinear_toeplitz_soundness
#print axioms VernamKernel.CertifiedRandomness.chor_goldreich_bilinear_toeplitz_multi_output_sound

-- CommitGate + 0-Safe OTS Sliding Window + All 10 Invariants + Anti-Replay + Sparse MST
#print axioms VernamKernel.CommitGate.ots_sliding_window_sound
#print axioms VernamKernel.CommitGate.commit_gate_preserves_all_invariants
#print axioms VernamKernel.CommitGate.commit_preserves_all_10_invariants
#print axioms VernamKernel.CommitGate.frozen_state_rejects_normal_commits
#print axioms VernamKernel.CommitGate.frozen_state_rejects_all_actions
#print axioms VernamKernel.CommitGate.freeze_monotonicity
#print axioms VernamKernel.CommitGate.unbound_qc_never_freezes
#print axioms VernamKernel.CommitGate.qc_digest_binding_before_freeze
#print axioms VernamKernel.CommitGate.f1_taint_never_freezes_l1
#print axioms VernamKernel.CommitGate.shield_withdraw_nullifier_no_replay
#print axioms VernamKernel.CommitGate.drain_withdraw_nullifier_no_replay
#print axioms VernamKernel.CommitGate.capacity_independent_mst_root
#print axioms VernamKernel.CommitGate.slashed_validator_economic_unbond_rejected
#print axioms VernamKernel.CommitGate.slash_before_unbond_sound
#print axioms VernamKernel.CommitGate.slash_strictly_precedes_unbond
#print axioms VernamKernel.CommitGate.epoch_barrier_atomicity
#print axioms VernamKernel.CommitGate.boot_encode_decode_roundtrip
#print axioms VernamKernel.CommitGate.boot_deserialization_soundness
#print axioms VernamKernel.CommitGate.wiped_turnstile_boot_rejected
#print axioms VernamKernel.CommitGate.unauthenticated_or_stale_proposal_never_freezes
#print axioms VernamKernel.CommitGate.wave_ops_root_binds_auth_context_and_withdraw_qc
#print axioms VernamKernel.CommitGate.step_commit_gate_swapped_context_never_freezes
#print axioms VernamKernel.CommitGate.claimed_header_shard_or_committee_mismatch_never_freezes

-- SovereignModular (v6.0/v6.1 Crypto-Agility, Multi-Asset Conservation, Subnet Turnstile Isolation)
#print axioms VernamKernel.SovereignModular.multi_asset_conservation
#print axioms VernamKernel.SovereignModular.subnet_turnstile_isolation
#print axioms VernamKernel.SovereignModular.subnet_freeze_isolated_from_l1
#print axioms VernamKernel.SovereignModular.maturity_window_blocks_premature_exit
#print axioms VernamKernel.SovereignModular.asset_policy_immutable_after_creation
#print axioms VernamKernel.SovereignModular.asset_policy_flags_enforced
#print axioms VernamKernel.SovereignModular.nullifier_watermark_pruning_prevents_lockout
#print axioms VernamKernel.SovereignModular.frozen_subnet_drain_only_recovery_conserved
#print axioms VernamKernel.SovereignModular.crypto_suite_domain_separation
#print axioms VernamKernel.SovereignModular.crypto_suite_cross_mode_domain_separation
