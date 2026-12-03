//! Cross-Module Protocol Bridge for Vernam (`VRNM`) v3.0.
//!
//! Unifies Vernam's three security pillars cleanly with zero external crates and zero `unsafe`:
//! 1. **Canonical FIPS 202 `SHA3-256` -> State Validity (`Sha3StateHash256`)**:
//!    Bridges `crate::keccak::Sha3_256` into `crate::state_validity::StateHash256` so all
//!    state roots, tx roots, nullifier roots, and light-client Merkle witnesses share a single
//!    standard hash implementation.
//! 2. **Three-Tier Crypto (`ItUss` / `OtsHash` / `HybridDual`) -> State Validity & Safety Finality**:
//!    - [`UnifiedTxAuthVerifier`] implements BOTH `crate::state_validity::TxAuthVerifier` and
//!      `crate::safety_finality::TxAuthVerifier`, verifying real [`SignedTx`] proofs across all
//!      three tiers (`AuthTier::ItUss` P=NP-proof split-verifier USS, `AuthTier::OtsHash`
//!      zero-setup offline WOTS+ Merkle, and `AuthTier::HybridDual`).
//!    - [`WotsConsensusAuthVerifier`] implements `crate::safety_finality::ConsensusAuthVerifier`
//!      using real RFC 8391-style WOTS+ Merkle trees (`OtsPublicKey` + `OtsKeystoreWal`) plus
//!      optional Pure-IT split-verifier tags for Hybrid-Dual BFT votes and non-repudiable
//!      equivocation proofs.
//! 3. **1-Honest-Node State Fraud Proofs <-> Finality Guard / Light Client**:
//!    - [`bridge_state_fraud_to_safety_fraud`] converts verified `state_validity::StateFraudProof`
//!      evidence into `safety_finality::FraudProof::InvalidState`, feeding directly into
//!      `FinalityGuard`, `LightClient`, and `StatelessRpcGateway` for automatic slashing and
//!      Emergency Safety Freeze.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Mutex;

use crate::agent_capability::{
    AgentCapabilityCert, CAP_DOMAIN_AGI_PROGRAM, CAP_DOMAIN_EXPRESS, CAP_DOMAIN_SHIELDED,
    CAP_DOMAIN_STREAM_CHANNEL, CapabilityBreachProof, DelegatedSpendRequest,
    SessionDelegationHeader as AgentSessionHeader,
};
use crate::epoch_ratchet::{EpochRatchetEngine, RatchetError, RatchetedSpdzEpoch};
use crate::field::{PRIME_P, ct_eq_16, zeroize_u128};
use crate::shard_fraud_proof::ShardDeltaFraudProof;
use crate::glass_break::{
    ChannelAnchorRecord, GlassBreakCoordinator, GlassBreakError, GlassBreakState,
    MAX_UNIVERSAL_FRAUD_CERT_BYTES, RecoveryCommitteePlan, RecoveryGenesisHeader,
    UniversalFraudCert, UniversalFraudKind, encode_authenticated_evidence, encode_chdq_evidence,
    encode_dcbq_evidence, encode_delegated_spend_request,
};
use crate::it_stream_channel::ChannelDisputeProof;
use crate::keccak::{Sha3_256, ct_eq_32};
use crate::ots_session::{
    DelegationCapBreachProof, SessionDelegationHeader as OtsSessionHeader, SessionLane,
};
use crate::ots_sig::{
    OtsError, OtsPublicKey, OtsSignature, SignedTx, TxAuthProof, TxDomain, verify_ots_signature,
};
use crate::ots_wal::OtsKeystoreWal;
use crate::safety_finality::{
    BlockHeader, ConsensusAuthVerifier, Digest32, FinalityError, FraudProof,
    InvalidStateFraudProof, QuorumCertificate, StateViolationKind,
    TxAuthVerifier as SafetyTxAuthVerifier, ValidatorVoteSig, VotePhase, cw_vote_tag_it,
    domain_digest_256, verify_cw_vote_tag_it,
};
use crate::spdz_mpc::{AuthValue, BlameCertificate, SpdzCommitmentScheme, SpdzProtocolEngine};
use crate::state_validity::{
    FraudProofKind, FraudProofVerifyError, NullifierKey, StateFraudProof, StateHash256,
    TxAuthError, TxAuthVerifier as StateTxAuthVerifier, TxKind, ValidatedTx,
    verify_state_fraud_proof,
};
use crate::tokenomics::ValidatorId;
use crate::uss_it::UssVerifierKeyStore;

/// Dedicated capability domain bit for cross-shard teleport sessions (disjoint from 0x01..=0x10).
pub const CAP_DOMAIN_SHARD_TELEPORT: u8 = 0x20;

/// Maximum entries cached in `WotsConsensusAuthVerifier` IT cache (DoS cap, M-14).
const MAX_WOTS_VERIFIED_IT_MSGS: usize = 65_536;

// ============================================================================
// 1. Canonical FIPS 202 SHA3-256 Adapter (`StateHash256`)
// ============================================================================

/// Canonical NIST FIPS 202 `SHA3-256` implementation of [`StateHash256`].
pub struct Sha3StateHash256;

impl StateHash256 for Sha3StateHash256 {
    #[inline]
    fn hash(domain: &[u8], data: &[u8]) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(&(domain.len() as u64).to_le_bytes());
        h.update(domain);
        h.update(&(data.len() as u64).to_le_bytes());
        h.update(data);
        h.finalize()
    }
}

// ============================================================================
// 2. Unified Three-Tier Transaction Auth Verifier (`ItUss` / `OtsHash` / `HybridDual`)
// ============================================================================

/// Compute the deterministic 32-byte spent nullifier digest for `(sender_addr, leaf_or_slot)`.
pub fn compute_tx_nullifier(sender_addr: &[u8; 32], leaf_or_slot: u64) -> Digest32 {
    let mut h = Sha3_256::new();
    h.update(b"VRNM_NULLIFIER_V1");
    h.update(sender_addr);
    h.update(&leaf_or_slot.to_be_bytes());
    h.finalize()
}

/// Extract the canonical one-time leaf/slot index from a [`SignedTx`].
pub fn signed_tx_slot_index(signed: &SignedTx) -> u64 {
    match &signed.auth {
        TxAuthProof::ItUss { sig } => sig.slot_id,
        TxAuthProof::OtsHash { sig, .. } => sig.leaf_index as u64,
        TxAuthProof::HybridDual { ots_sig, .. } => ots_sig.leaf_index as u64,
    }
}

/// Convert an offline-signed [`SignedTx`] into a [`ValidatedTx`] consumable by
/// `DeterministicStateEngine<Sha3StateHash256>`.
pub fn signed_tx_to_validated_tx(signed: &SignedTx) -> Result<ValidatedTx, OtsError> {
    let kind = match signed.tx.domain {
        TxDomain::Express | TxDomain::P2pTx => TxKind::ExpressTransfer,
        TxDomain::Shielded => {
            // Distinguish ShieldDeposit (recipient == 0) vs ShieldWithdraw (non-zero recipient, H-23).
            if signed.tx.recipient.as_bytes() == &[0u8; 32] {
                TxKind::ShieldDeposit
            } else {
                TxKind::ShieldWithdraw
            }
        }
        other => {
            return Err(OtsError::InvalidEncoding(format!(
                "TxDomain {other:?} cannot be mapped to Express/Shielded ValidatedTx"
            )));
        }
    };
    Ok(ValidatedTx {
        kind,
        sender_addr: *signed.tx.sender.as_bytes(),
        recipient_addr: *signed.tx.recipient.as_bytes(),
        amount: signed.tx.amount,
        fee_burn: signed.tx.fee,
        ots_leaf_index: signed_tx_slot_index(signed),
        auth_payload: signed.to_bytes(),
    })
}

/// Wire magic for legacy `TxKind::ShieldWithdraw` payloads (`<= 10 KiB`, C-10).
pub const SHIELD_WITHDRAW_AUTH_MAGIC: &[u8; 4] = b"VSW2";

/// Decoded Merkle-committed `VSW3` `ShieldWithdraw` payload (`R15-HIGH-02`).
pub enum DecodedVsw3Payload {
    /// Full Mode `0x00` block payload containing all `sig_count` committee signatures.
    Full {
        signed: SignedTx,
        sigs: Vec<crate::safety_finality::ValidatorVoteSig>,
    },
    /// Compact `O(log N)` Mode `0x01` single-signature fraud witness proving leaf `bad_idx` in
    /// `sigs_merkle_root` fails committee signature verification.
    SingleSigFraudWitness {
        signed: SignedTx,
        signer_ids: Vec<ValidatorId>,
        bad_idx: usize,
        bad_sig: crate::safety_finality::ValidatorVoteSig,
    },
    /// Compact Mode `0x02` header-only fraud witness proving user `SignedTx`, quorum count,
    /// duplicate signer, or non-committee signer violation without embedding committee sigs.
    HeaderOnlyFraudWitness {
        signed: SignedTx,
        signer_ids: Vec<ValidatorId>,
    },
}

/// Encode a `TxKind::ShieldWithdraw` authorization payload as a Merkle-committed `VSW3` Mode `0x00`
/// quorum certificate wrapping `signed` and `committee_sigs` bound to
/// `(chain_id, shard_id, epoch, block_height, sender, recipient, amount, fee, leaf)`
/// (`C-10`, `R15-HIGH-02`, `R15-MED-02`).
///
/// Supports arbitrary production committee sizes (`N = 4..=256`, up to
/// `MAX_SHIELD_WITHDRAW_AUTH_PAYLOAD_BYTES = 512 KiB`) while allowing 1-of-N fraud proofs to
/// shrink to `O(log N)` Mode `0x01`/`0x02` witnesses strictly under `COMPACT_FRAUD_MAX_BYTES`.
pub fn encode_shield_withdraw_auth_payload(
    signed: &SignedTx,
    committee_sigs: &[crate::safety_finality::ValidatorVoteSig],
) -> Vec<u8> {
    let signed_bytes = signed.to_bytes();
    let leaves: Vec<[u8; 32]> = committee_sigs
        .iter()
        .enumerate()
        .map(|(i, s)| {
            crate::state_validity::vsw3_sig_leaf(i as u32, s.validator_id, &s.ots_sig_bytes)
        })
        .collect();
    let sigs_merkle_root = crate::state_validity::vsw3_merkle_root(&leaves);
    let header_len = 4 + 4 + 4 + signed_bytes.len() + 4 + 32 + committee_sigs.len() * 8;
    let sigs_body_len: usize = committee_sigs
        .iter()
        .map(|s| 4 + s.ots_sig_bytes.len())
        .sum();
    let full_len = header_len + 1 + sigs_body_len;
    let mut out = Vec::with_capacity(full_len);
    out.extend_from_slice(crate::state_validity::SHIELD_WITHDRAW_MERKLE_MAGIC);
    out.extend_from_slice(&(full_len as u32).to_le_bytes());
    out.extend_from_slice(&(signed_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(&signed_bytes);
    out.extend_from_slice(&(committee_sigs.len() as u32).to_le_bytes());
    out.extend_from_slice(&sigs_merkle_root);
    for s in committee_sigs {
        out.extend_from_slice(&s.validator_id.to_le_bytes());
    }
    out.push(0u8); // Mode 0x00: Full block payload
    for s in committee_sigs {
        out.extend_from_slice(&(s.ots_sig_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&s.ots_sig_bytes);
    }
    out
}

/// Decode a `VSW3` payload in ANY mode (`0x00` Full, `0x01` Single-Sig Fraud Witness, `0x02`
/// Header-Only Fraud Witness) after authenticating its canonical header and Merkle root/path.
pub fn decode_vsw3_shield_withdraw_payload(payload: &[u8]) -> Option<DecodedVsw3Payload> {
    let (header_bytes, _full_len, mode) =
        crate::state_validity::parse_vsw3_canonical_header(payload)?;
    let stx_len = u32::from_le_bytes(header_bytes[8..12].try_into().ok()?) as usize;
    let stx_end = 12 + stx_len;
    let signed = SignedTx::from_bytes(&header_bytes[12..stx_end]).ok()?;
    let sig_count = u32::from_le_bytes(header_bytes[stx_end..stx_end + 4].try_into().ok()?) as usize;
    let ids_start = stx_end + 4 + 32;
    let mut signer_ids = Vec::with_capacity(sig_count);
    for i in 0..sig_count {
        let vid_off = ids_start + i * 8;
        signer_ids.push(u64::from_le_bytes(
            header_bytes[vid_off..vid_off + 8].try_into().ok()?,
        ));
    }
    let mut off = header_bytes.len() + 1;
    match mode {
        0 => {
            let mut sigs = Vec::with_capacity(sig_count);
            for &vid in &signer_ids {
                let sig_len = u32::from_le_bytes(payload[off..off + 4].try_into().ok()?) as usize;
                off += 4;
                let ots_sig_bytes = payload[off..off + sig_len].to_vec();
                off += sig_len;
                sigs.push(crate::safety_finality::ValidatorVoteSig {
                    validator_id: vid,
                    ots_sig_bytes,
                    uss_tag: None,
                });
            }
            Some(DecodedVsw3Payload::Full { signed, sigs })
        }
        1 => {
            let bad_idx = u32::from_le_bytes(payload[off..off + 4].try_into().ok()?) as usize;
            off += 4;
            let bad_sig_len = u32::from_le_bytes(payload[off..off + 4].try_into().ok()?) as usize;
            off += 4;
            let ots_sig_bytes = payload[off..off + bad_sig_len].to_vec();
            let validator_id = *signer_ids.get(bad_idx)?;
            Some(DecodedVsw3Payload::SingleSigFraudWitness {
                signed,
                signer_ids,
                bad_idx,
                bad_sig: crate::safety_finality::ValidatorVoteSig {
                    validator_id,
                    ots_sig_bytes,
                    uss_tag: None,
                },
            })
        }
        2 => Some(DecodedVsw3Payload::HeaderOnlyFraudWitness { signed, signer_ids }),
        _ => None,
    }
}

/// Decode a full `VSW3` Mode `0x00` (`<= MAX_SHIELD_WITHDRAW_AUTH_PAYLOAD_BYTES`) or legacy `VSW2`
/// (`<= MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES`) authenticated `ShieldWithdraw` payload into
/// `(SignedTx, Vec<ValidatorVoteSig>)` (`C-04`, `R15-HIGH-02`).
pub fn decode_shield_withdraw_auth_payload(
    payload: &[u8],
) -> Option<(SignedTx, Vec<crate::safety_finality::ValidatorVoteSig>)> {
    if payload.starts_with(crate::state_validity::SHIELD_WITHDRAW_MERKLE_MAGIC) {
        return match decode_vsw3_shield_withdraw_payload(payload)? {
            DecodedVsw3Payload::Full { signed, sigs } => Some((signed, sigs)),
            _ => None,
        };
    }
    if payload.len() < 12
        || payload.len() > crate::state_validity::MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES
        || &payload[0..4] != SHIELD_WITHDRAW_AUTH_MAGIC
    {
        return None;
    }
    let stx_len = u32::from_le_bytes(payload[4..8].try_into().ok()?) as usize;
    let stx_end = 8usize.checked_add(stx_len)?;
    if stx_end + 4 > payload.len() {
        return None;
    }
    let signed = SignedTx::from_bytes(&payload[8..stx_end]).ok()?;
    let sig_count = u32::from_le_bytes(payload[stx_end..stx_end + 4].try_into().ok()?) as usize;
    if sig_count == 0 || sig_count > 256 {
        return None;
    }
    let mut off = stx_end + 4;
    let mut sigs = Vec::with_capacity(sig_count);
    for _ in 0..sig_count {
        if off + 12 > payload.len() {
            return None;
        }
        let validator_id = u64::from_le_bytes(payload[off..off + 8].try_into().ok()?);
        let sig_len = u32::from_le_bytes(payload[off + 8..off + 12].try_into().ok()?) as usize;
        off += 12;
        if sig_len == 0
            || sig_len > crate::state_validity::MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES
            || off + sig_len > payload.len()
        {
            return None;
        }
        let ots_sig_bytes = payload[off..off + sig_len].to_vec();
        off += sig_len;
        sigs.push(crate::safety_finality::ValidatorVoteSig {
            validator_id,
            ots_sig_bytes,
            uss_tag: None,
        });
    }
    if off != payload.len() {
        return None;
    }
    Some((signed, sigs))
}

fn verify_committee_withdraw_payload(
    chain_id: u64,
    shard_id: u16,
    tx: &ValidatedTx,
    block_height: u64,
    epoch: u64,
    committee_opt: Option<(&BTreeSet<ValidatorId>, &dyn ConsensusAuthVerifier)>,
    allow_compact_fraud_witness: bool,
) -> Result<(), TxAuthError> {
    if tx
        .auth_payload
        .starts_with(crate::state_validity::SHIELD_WITHDRAW_MERKLE_MAGIC)
    {
        let Some(decoded) = decode_vsw3_shield_withdraw_payload(&tx.auth_payload) else {
            return Err(TxAuthError::InvalidSignature);
        };
        if !allow_compact_fraud_witness && !matches!(decoded, DecodedVsw3Payload::Full { .. }) {
            return Err(TxAuthError::InvalidSignature);
        }
        let Some((committee, verifier)) = committee_opt else {
            return Err(TxAuthError::UnverifiableStatelessly);
        };
        if committee.len() < 4 {
            return Err(TxAuthError::UnverifiableStatelessly);
        }
        let quorum = crate::safety_finality::bft_quorum_size(committee.len());
        let msg = crate::state_validity::shield_withdraw_auth_sign_bytes(
            chain_id,
            shard_id,
            epoch,
            block_height,
            &tx.sender_addr,
            &tx.recipient_addr,
            tx.amount,
            tx.fee_burn,
            tx.ots_leaf_index,
        );
        match decoded {
            DecodedVsw3Payload::Full { sigs, .. } => {
                if sigs.len() < quorum || sigs.len() > committee.len() {
                    return Err(TxAuthError::InvalidSignature);
                }
                let mut seen = BTreeSet::new();
                for s in &sigs {
                    if !seen.insert(s.validator_id)
                        || !committee.contains(&s.validator_id)
                        || !verifier.verify_validator_vote_non_repudiable(s.validator_id, &msg, s)
                    {
                        return Err(TxAuthError::InvalidSignature);
                    }
                }
                Ok(())
            }
            DecodedVsw3Payload::SingleSigFraudWitness {
                signer_ids,
                bad_idx,
                bad_sig,
                ..
            } => {
                if !allow_compact_fraud_witness {
                    return Err(TxAuthError::InvalidSignature);
                }
                if signer_ids.len() < quorum || signer_ids.len() > committee.len() {
                    return Err(TxAuthError::InvalidSignature);
                }
                let mut seen = BTreeSet::new();
                for &vid in &signer_ids {
                    if !seen.insert(vid) || !committee.contains(&vid) {
                        return Err(TxAuthError::InvalidSignature);
                    }
                }
                if bad_idx >= signer_ids.len()
                    || bad_sig.validator_id != signer_ids[bad_idx]
                    || !verifier.verify_validator_vote_non_repudiable(
                        bad_sig.validator_id,
                        &msg,
                        &bad_sig,
                    )
                {
                    Err(TxAuthError::InvalidSignature)
                } else {
                    Ok(())
                }
            }
            DecodedVsw3Payload::HeaderOnlyFraudWitness { signer_ids, .. } => {
                if !allow_compact_fraud_witness {
                    return Err(TxAuthError::InvalidSignature);
                }
                if signer_ids.len() < quorum || signer_ids.len() > committee.len() {
                    return Err(TxAuthError::InvalidSignature);
                }
                let mut seen = BTreeSet::new();
                for &vid in &signer_ids {
                    if !seen.insert(vid) || !committee.contains(&vid) {
                        return Err(TxAuthError::InvalidSignature);
                    }
                }
                Ok(())
            }
        }
    } else {
        // Legacy VSW2 path (`<= MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES`).
        let Some((_signed, sigs)) = decode_shield_withdraw_auth_payload(&tx.auth_payload) else {
            return Err(TxAuthError::InvalidSignature);
        };
        let Some((committee, verifier)) = committee_opt else {
            return Err(TxAuthError::UnverifiableStatelessly);
        };
        if committee.len() < 4 {
            return Err(TxAuthError::UnverifiableStatelessly);
        }
        let quorum = crate::safety_finality::bft_quorum_size(committee.len());
        if sigs.len() < quorum || sigs.len() > committee.len() {
            return Err(TxAuthError::InvalidSignature);
        }
        let msg = crate::state_validity::shield_withdraw_auth_sign_bytes(
            chain_id,
            shard_id,
            epoch,
            block_height,
            &tx.sender_addr,
            &tx.recipient_addr,
            tx.amount,
            tx.fee_burn,
            tx.ots_leaf_index,
        );
        let mut seen_signers = BTreeSet::new();
        for s in &sigs {
            if !seen_signers.insert(s.validator_id)
                || !committee.contains(&s.validator_id)
                || !verifier.verify_validator_vote_non_repudiable(s.validator_id, &msg, s)
            {
                return Err(TxAuthError::InvalidSignature);
            }
        }
        Ok(())
    }
}

fn shrink_vsw3_tx_for_fraud_proof(
    chain_id: u64,
    shard_id: u16,
    tx: &ValidatedTx,
    block_height: u64,
    epoch: u64,
    committee_opt: Option<(&BTreeSet<ValidatorId>, &dyn ConsensusAuthVerifier)>,
) -> ValidatedTx {
    if tx.kind != TxKind::ShieldWithdraw
        || !tx
            .auth_payload
            .starts_with(crate::state_validity::SHIELD_WITHDRAW_MERKLE_MAGIC)
    {
        return tx.clone();
    }
    let Some((header_bytes, _full_len, 0)) =
        crate::state_validity::parse_vsw3_canonical_header(&tx.auth_payload)
    else {
        return tx.clone();
    };
    let Some(DecodedVsw3Payload::Full { sigs, .. }) =
        decode_vsw3_shield_withdraw_payload(&tx.auth_payload)
    else {
        return tx.clone();
    };

    // Helper producing compact Mode 0x02 (header-only) payload sharing the exact same VSW3 leaf hash!
    let build_header_only = || -> ValidatedTx {
        let mut shrunk = Vec::with_capacity(header_bytes.len() + 1);
        shrunk.extend_from_slice(header_bytes);
        shrunk.push(2u8);
        let mut out = tx.clone();
        out.auth_payload = shrunk;
        out
    };

    let Some((committee, verifier)) = committee_opt else {
        return build_header_only();
    };
    if committee.len() < 4 {
        return build_header_only();
    }
    let quorum = crate::safety_finality::bft_quorum_size(committee.len());
    if sigs.len() < quorum || sigs.len() > committee.len() {
        return build_header_only();
    }
    let mut seen = BTreeSet::new();
    for s in &sigs {
        if !seen.insert(s.validator_id) || !committee.contains(&s.validator_id) {
            return build_header_only();
        }
    }
    let msg = crate::state_validity::shield_withdraw_auth_sign_bytes(
        chain_id,
        shard_id,
        epoch,
        block_height,
        &tx.sender_addr,
        &tx.recipient_addr,
        tx.amount,
        tx.fee_burn,
        tx.ots_leaf_index,
    );
    if let Some((bad_idx, bad_sig)) = sigs
        .iter()
        .enumerate()
        .find(|(_, s)| !verifier.verify_validator_vote_non_repudiable(s.validator_id, &msg, s))
    {
        let leaves: Vec<[u8; 32]> = sigs
            .iter()
            .enumerate()
            .map(|(i, s)| {
                crate::state_validity::vsw3_sig_leaf(i as u32, s.validator_id, &s.ots_sig_bytes)
            })
            .collect();
        if let Some(path) = crate::state_validity::vsw3_merkle_path(&leaves, bad_idx) {
            let mut shrunk = Vec::with_capacity(
                header_bytes.len() + 1 + 8 + bad_sig.ots_sig_bytes.len() + 1 + path.len() * 32,
            );
            shrunk.extend_from_slice(header_bytes);
            shrunk.push(1u8); // Mode 0x01: O(log N) single-signature fraud witness
            shrunk.extend_from_slice(&(bad_idx as u32).to_le_bytes());
            shrunk.extend_from_slice(&(bad_sig.ots_sig_bytes.len() as u32).to_le_bytes());
            shrunk.extend_from_slice(&bad_sig.ots_sig_bytes);
            shrunk.push(path.len() as u8);
            for sib in &path {
                shrunk.extend_from_slice(sib);
            }
            if shrunk.len() <= crate::state_validity::MAX_VSW3_COMPACT_WITNESS_BYTES {
                let mut out = tx.clone();
                out.auth_payload = shrunk;
                return out;
            }
        }
    }
    build_header_only()
}

/// Thread-safe unified transaction authorization verifier bridging `ots_sig` + `uss_it` into BOTH
/// `state_validity::TxAuthVerifier` and `safety_finality::TxAuthVerifier`.
pub struct UnifiedTxAuthVerifier {
    pub chain_id: u64,
    pub shard_id: u16,
    pub current_height: u64,
    uss_store: Option<Mutex<UssVerifierKeyStore>>,
    shield_withdraw_committee: Option<(
        BTreeSet<ValidatorId>,
        std::sync::Arc<dyn ConsensusAuthVerifier>,
    )>,
}

impl UnifiedTxAuthVerifier {
    /// Construct a stateless public verifier (verifies `OtsHash` and the public OTS half of `HybridDual`).
    pub const fn public_ots(chain_id: u64, current_height: u64) -> Self {
        Self {
            chain_id,
            shard_id: 0,
            current_height,
            uss_store: None,
            shield_withdraw_committee: None,
        }
    }

    /// Construct a full validator verifier holding this validator's independent Pure-IT
    /// [`UssVerifierKeyStore`] (verifies all 3 tiers: `ItUss`, `OtsHash`, `HybridDual`).
    pub fn with_uss_store(
        chain_id: u64,
        current_height: u64,
        uss_store: UssVerifierKeyStore,
    ) -> Self {
        Self {
            chain_id,
            shard_id: 0,
            current_height,
            uss_store: Some(Mutex::new(uss_store)),
            shield_withdraw_committee: None,
        }
    }

    /// Bind this verifier to an explicit `shard_id` for `VSW3`/`VSW2` withdrawal domain separation (`R15-MED-02`).
    pub const fn with_shard_id(mut self, shard_id: u16) -> Self {
        self.shard_id = shard_id;
        self
    }

    /// Attach the active SPDZ/MPC withdrawal committee verifier so `TxKind::ShieldWithdraw`
    /// transactions can verify quorum withdrawal certificates (C-10).
    pub fn with_shield_withdraw_committee(
        mut self,
        committee: BTreeSet<ValidatorId>,
        verifier: std::sync::Arc<dyn ConsensusAuthVerifier>,
    ) -> Self {
        self.shield_withdraw_committee = Some((committee, verifier));
        self
    }

    fn verify_signed_at_height(
        &self,
        signed: &SignedTx,
        block_height: u64,
        readonly: bool,
        public_only: bool,
    ) -> Result<u64, OtsError> {
        let slot = signed_tx_slot_index(signed);
        if public_only {
            signed.verify_public(self.chain_id, block_height)?;
            return Ok(slot);
        }
        match &self.uss_store {
            Some(mtx) if readonly => {
                // C-03: Non-mutating read-only audit verification using an ephemeral zeroized
                // snapshot of `uss_store` so read-only `audit_proposed_block` NEVER burns
                // one-time USS shares!
                let mut raw = {
                    let guard = mtx.lock().unwrap_or_else(|e| e.into_inner());
                    guard.to_bytes()
                };
                let tmp_res = UssVerifierKeyStore::from_bytes(&raw);
                crate::ct_hardening::zeroize_bytes(&mut raw);
                let mut tmp_store = tmp_res.map_err(OtsError::Uss)?;
                signed.verify_full(self.chain_id, block_height, Some(&mut tmp_store), None)?;
            }
            Some(mtx) => {
                let mut guard = mtx.lock().unwrap_or_else(|e| e.into_inner());
                signed.verify_full(self.chain_id, block_height, Some(&mut guard), None)?;
            }
            None => {
                signed.verify_public(self.chain_id, block_height)?;
            }
        }
        Ok(slot)
    }

    fn verify_signed_inner(&self, signed: &SignedTx) -> Result<u64, OtsError> {
        self.verify_signed_at_height(signed, self.current_height, false, false)
    }

    fn verify_tx_auth_mode(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
        readonly: bool,
        public_only: bool,
    ) -> Result<NullifierKey, TxAuthError> {
        if tx.auth_payload.is_empty() {
            return Err(TxAuthError::MissingPayload);
        }
        let signed = if tx.kind == TxKind::ShieldWithdraw
            && tx
                .auth_payload
                .starts_with(crate::state_validity::SHIELD_WITHDRAW_MERKLE_MAGIC)
        {
            match decode_vsw3_shield_withdraw_payload(&tx.auth_payload)
                .ok_or(TxAuthError::MalformedAuth)?
            {
                DecodedVsw3Payload::Full { signed, .. } => signed,
                DecodedVsw3Payload::SingleSigFraudWitness { signed, .. }
                | DecodedVsw3Payload::HeaderOnlyFraudWitness { signed, .. } => {
                    if !public_only {
                        return Err(TxAuthError::MalformedAuth);
                    }
                    signed
                }
            }
        } else if tx.kind == TxKind::ShieldWithdraw
            && tx.auth_payload.starts_with(SHIELD_WITHDRAW_AUTH_MAGIC)
        {
            decode_shield_withdraw_auth_payload(&tx.auth_payload)
                .ok_or(TxAuthError::MalformedAuth)?
                .0
        } else {
            SignedTx::from_bytes(&tx.auth_payload).map_err(|_| TxAuthError::MalformedAuth)?
        };

        // Strictly bind `ValidatedTx::kind` to `UnsignedTx::domain` to block cross-lane replay
        // (e.g. replaying an Express tx as ShieldWithdraw or MintSubsidy).
        let domain_ok = match tx.kind {
            TxKind::ExpressTransfer => {
                matches!(signed.tx.domain, TxDomain::Express | TxDomain::P2pTx)
            }
            TxKind::ShieldDeposit => {
                signed.tx.domain == TxDomain::Shielded && tx.recipient_addr == [0u8; 32]
            }
            TxKind::ShieldWithdraw => {
                signed.tx.domain == TxDomain::Shielded && tx.recipient_addr != [0u8; 32]
            }
            TxKind::MintSubsidy => false,
        };
        if !domain_ok {
            return Err(TxAuthError::InvalidSignature);
        }

        // Check field binding AND slot == ots_leaf_index BEFORE burning any one-time USS share (H-23)!
        if !ct_eq_32(signed.tx.sender.as_bytes(), &tx.sender_addr)
            || !ct_eq_32(signed.tx.recipient.as_bytes(), &tx.recipient_addr)
            || signed.tx.amount != tx.amount
            || signed.tx.fee != tx.fee_burn
            || signed_tx_slot_index(&signed) != tx.ots_leaf_index
        {
            return Err(TxAuthError::InvalidSignature);
        }
        let slot = self
            .verify_signed_at_height(&signed, block_height, readonly, public_only)
            .map_err(|e| match e {
                // C-03 & C-07: Separate non-slashable local/private USS state errors from
                // publicly provable signature or block-height expiry failures!
                OtsError::VerifierShareRequired => TxAuthError::UnverifiableStatelessly,
                OtsError::Uss(crate::uss_it::UssError::SlotAlreadyBurned(_)) => {
                    TxAuthError::LocalUssSlotBurned
                }
                OtsError::Uss(crate::uss_it::UssError::SlotNotFound(_)) => {
                    TxAuthError::LocalUssSlotNotFound
                }
                OtsError::AuthTierDowngrade { .. } => TxAuthError::LocalAuthTierPolicyMismatch,
                OtsError::ExpiredTransaction { .. } => TxAuthError::ExpiredAtHeight,
                _ => TxAuthError::InvalidSignature,
            })?;
        Ok((tx.sender_addr, slot))
    }
}

impl StateTxAuthVerifier for UnifiedTxAuthVerifier {
    fn verify_tx_auth(&self, tx: &ValidatedTx) -> Result<NullifierKey, TxAuthError> {
        self.verify_tx_auth_mode(tx, self.current_height, false, false)
    }

    fn verify_tx_auth_at_height(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
    ) -> Result<NullifierKey, TxAuthError> {
        self.verify_tx_auth_mode(tx, block_height, false, false)
    }

    fn verify_tx_auth_readonly(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
    ) -> Result<NullifierKey, TxAuthError> {
        self.verify_tx_auth_mode(tx, block_height, true, false)
    }

    fn verify_tx_auth_for_fraud_proof(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
    ) -> Result<NullifierKey, TxAuthError> {
        self.verify_tx_auth_mode(tx, block_height, true, true)
    }

    fn verify_shield_withdraw_auth(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
    ) -> Result<(), TxAuthError> {
        self.verify_shield_withdraw_auth_at_epoch(tx, block_height, 0)
    }

    fn verify_shield_withdraw_auth_at_epoch(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
        epoch: u64,
    ) -> Result<(), TxAuthError> {
        verify_committee_withdraw_payload(
            self.chain_id,
            self.shard_id,
            tx,
            block_height,
            epoch,
            self.shield_withdraw_committee
                .as_ref()
                .map(|(c, v)| (c, v.as_ref())),
            false,
        )
    }

    fn verify_shield_withdraw_auth_for_fraud_proof(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
        epoch: u64,
    ) -> Result<(), TxAuthError> {
        verify_committee_withdraw_payload(
            self.chain_id,
            self.shard_id,
            tx,
            block_height,
            epoch,
            self.shield_withdraw_committee
                .as_ref()
                .map(|(c, v)| (c, v.as_ref())),
            true,
        )
    }

    fn shrink_invalid_tx_for_fraud_proof(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
        epoch: u64,
    ) -> ValidatedTx {
        shrink_vsw3_tx_for_fraud_proof(
            self.chain_id,
            self.shard_id,
            tx,
            block_height,
            epoch,
            self.shield_withdraw_committee
                .as_ref()
                .map(|(c, v)| (c, v.as_ref())),
        )
    }
}

/// Borrowed stateless public OTS verifier optionally coupled with a borrowed consensus committee
/// verifier so `FinalityGuard`, `LightClient`, `GlassBreakCoordinator`, and
/// `bridge_state_fraud_to_universal_cert` can prove unauthorized `VSW3`/`VSW2` `ShieldWithdraw`
/// pool-drain fraud whenever `active_committee` is configured, while remaining fail-safe
/// (`UnverifiableStatelessly`) when unconfigured (H-08).
pub struct BorrowedPublicTxAuthVerifier<'a> {
    pub chain_id: u64,
    pub shard_id: u16,
    pub current_height: u64,
    pub shield_withdraw_committee:
        Option<(&'a BTreeSet<ValidatorId>, &'a dyn ConsensusAuthVerifier)>,
}

impl<'a> BorrowedPublicTxAuthVerifier<'a> {
    pub fn new(
        chain_id: u64,
        current_height: u64,
        shield_withdraw_committee: Option<(
            &'a BTreeSet<ValidatorId>,
            &'a dyn ConsensusAuthVerifier,
        )>,
    ) -> Self {
        Self {
            chain_id,
            shard_id: 0,
            current_height,
            shield_withdraw_committee,
        }
    }

    pub const fn with_shard_id(mut self, shard_id: u16) -> Self {
        self.shard_id = shard_id;
        self
    }
}

impl StateTxAuthVerifier for BorrowedPublicTxAuthVerifier<'_> {
    fn verify_tx_auth(&self, tx: &ValidatedTx) -> Result<NullifierKey, TxAuthError> {
        <UnifiedTxAuthVerifier as StateTxAuthVerifier>::verify_tx_auth(
            &UnifiedTxAuthVerifier::public_ots(self.chain_id, self.current_height)
                .with_shard_id(self.shard_id),
            tx,
        )
    }

    fn verify_tx_auth_at_height(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
    ) -> Result<NullifierKey, TxAuthError> {
        <UnifiedTxAuthVerifier as StateTxAuthVerifier>::verify_tx_auth_at_height(
            &UnifiedTxAuthVerifier::public_ots(self.chain_id, block_height)
                .with_shard_id(self.shard_id),
            tx,
            block_height,
        )
    }

    fn verify_tx_auth_readonly(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
    ) -> Result<NullifierKey, TxAuthError> {
        <UnifiedTxAuthVerifier as StateTxAuthVerifier>::verify_tx_auth_readonly(
            &UnifiedTxAuthVerifier::public_ots(self.chain_id, block_height)
                .with_shard_id(self.shard_id),
            tx,
            block_height,
        )
    }

    fn verify_tx_auth_for_fraud_proof(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
    ) -> Result<NullifierKey, TxAuthError> {
        <UnifiedTxAuthVerifier as StateTxAuthVerifier>::verify_tx_auth_for_fraud_proof(
            &UnifiedTxAuthVerifier::public_ots(self.chain_id, block_height)
                .with_shard_id(self.shard_id),
            tx,
            block_height,
        )
    }

    fn verify_shield_withdraw_auth(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
    ) -> Result<(), TxAuthError> {
        self.verify_shield_withdraw_auth_at_epoch(tx, block_height, 0)
    }

    fn verify_shield_withdraw_auth_at_epoch(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
        epoch: u64,
    ) -> Result<(), TxAuthError> {
        verify_committee_withdraw_payload(
            self.chain_id,
            self.shard_id,
            tx,
            block_height,
            epoch,
            self.shield_withdraw_committee,
            false,
        )
    }

    fn verify_shield_withdraw_auth_for_fraud_proof(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
        epoch: u64,
    ) -> Result<(), TxAuthError> {
        verify_committee_withdraw_payload(
            self.chain_id,
            self.shard_id,
            tx,
            block_height,
            epoch,
            self.shield_withdraw_committee,
            true,
        )
    }

    fn shrink_invalid_tx_for_fraud_proof(
        &self,
        tx: &ValidatedTx,
        block_height: u64,
        epoch: u64,
    ) -> ValidatedTx {
        shrink_vsw3_tx_for_fraud_proof(
            self.chain_id,
            self.shard_id,
            tx,
            block_height,
            epoch,
            self.shield_withdraw_committee,
        )
    }
}

impl SafetyTxAuthVerifier for UnifiedTxAuthVerifier {
    fn verify_tx_auth(
        &self,
        tx_bytes: &[u8],
        sender: &[u8],
        auth_proof: &[u8],
    ) -> Result<Digest32, String> {
        // Fail closed: caller MUST provide canonical tx_bytes and exact 32-byte sender address.
        if tx_bytes.is_empty() {
            return Err("empty tx_bytes rejected (fail-closed)".to_string());
        }
        if sender.len() != 32 {
            return Err(format!(
                "invalid sender length {} (expected 32 bytes, fail-closed)",
                sender.len()
            ));
        }
        let signed = SignedTx::from_bytes(auth_proof)
            .map_err(|e| format!("malformed SignedTx envelope: {e}"))?;
        // Reject non-transfer domains (KeyRotate / PopCommitment / ValidatorConsensus, H-23).
        if !matches!(
            signed.tx.domain,
            TxDomain::Express | TxDomain::P2pTx | TxDomain::Shielded
        ) {
            return Err(format!(
                "TxDomain {:?} is not authorized for transfer auth verification",
                signed.tx.domain
            ));
        }
        if tx_bytes != signed.tx.canonical_signing_bytes().as_slice() {
            return Err("tx_bytes mismatch against SignedTx canonical signing bytes".to_string());
        }
        let mut expected = [0u8; 32];
        expected.copy_from_slice(sender);
        if !ct_eq_32(&expected, signed.tx.sender.as_bytes()) {
            return Err("sender mismatch against SignedTx".to_string());
        }
        let slot = self
            .verify_signed_inner(&signed)
            .map_err(|e| format!("SignedTx verification failed: {e}"))?;
        Ok(compute_tx_nullifier(signed.tx.sender.as_bytes(), slot))
    }
}

// ============================================================================
// 3. Real WOTS+ Merkle + Optional Pure-IT Consensus Auth Verifier
// ============================================================================

#[derive(Debug, Default)]
struct WotsItState {
    local_it_shares: BTreeMap<ValidatorId, Vec<(u128, u128)>>,
    verified_it_msgs: BTreeMap<(ValidatorId, Digest32), [u8; 16]>,
    /// R12 M-08: FIFO insertion order for unbiased eviction at `MAX_WOTS_VERIFIED_IT_MSGS`.
    verified_it_order: VecDeque<(ValidatorId, Digest32)>,
}

impl Drop for WotsItState {
    fn drop(&mut self) {
        // R12 M-08: Volatile-zeroize every unburned Pure-IT Carter-Wegman key pair on drop.
        for shares in self.local_it_shares.values_mut() {
            for (r, s) in shares.iter_mut() {
                zeroize_u128(r);
                zeroize_u128(s);
            }
            shares.clear();
        }
        self.local_it_shares.clear();
    }
}

/// Production [`ConsensusAuthVerifier`] verifying validator BFT votes & equivocation proofs
/// with real RFC 8391-style WOTS+ Merkle public keys (`OtsPublicKey`) and optional single-use
/// Pure-IT split-verifier Carter-Wegman shares (`HybridDual` consensus).
///
/// Consolidates IT share pool + verified cache under a single mutex (eliminating TOCTOU race, H-23)
/// and implements `verify_validator_vote_non_repudiable` so Hybrid-Dual equivocators never evade
/// slashing when their second conflicting vote is checked.
#[derive(Debug)]
pub struct WotsConsensusAuthVerifier {
    pub chain_id: u64,
    pub validator_pubkeys: BTreeMap<ValidatorId, OtsPublicKey>,
    it_state: Mutex<WotsItState>,
    pub require_hybrid_dual: bool,
}

impl WotsConsensusAuthVerifier {
    pub fn new(chain_id: u64) -> Self {
        Self {
            chain_id,
            validator_pubkeys: BTreeMap::new(),
            it_state: Mutex::new(WotsItState::default()),
            require_hybrid_dual: false,
        }
    }

    pub fn register_validator(&mut self, validator_id: ValidatorId, pubkey: OtsPublicKey) {
        self.validator_pubkeys.insert(validator_id, pubkey);
    }

    /// Enroll one fresh single-use Pure-IT Carter-Wegman share `(r, s)` for `validator_id`.
    /// Permanently burned and zeroized upon verifying a message.
    pub fn register_local_it_share(
        &mut self,
        validator_id: ValidatorId,
        r: u128,
        s: u128,
    ) -> Result<(), FinalityError> {
        if r == 0 || r >= PRIME_P || s >= PRIME_P {
            return Err(FinalityError::InvalidConfig(
                "IT share must satisfy 0 < r < PRIME_P and s < PRIME_P",
            ));
        }
        self.it_state
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .local_it_shares
            .entry(validator_id)
            .or_default()
            .push((r, s));
        Ok(())
    }

    /// Number of unburned single-use IT shares remaining for `validator_id`.
    pub fn remaining_local_it_shares(&self, validator_id: ValidatorId) -> usize {
        self.it_state
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .local_it_shares
            .get(&validator_id)
            .map_or(0, Vec::len)
    }

    /// Sign a canonical consensus vote message using a crash-safe burn-before-sign [`OtsKeystoreWal`].
    pub fn sign_vote_wots(
        ks: &mut OtsKeystoreWal,
        validator_id: ValidatorId,
        chain_id: u64,
        vote_msg: &[u8],
    ) -> Result<ValidatorVoteSig, OtsError> {
        let sig = ks.sign_message_crash_safe(TxDomain::ValidatorConsensus, chain_id, vote_msg)?;
        Ok(ValidatorVoteSig {
            validator_id,
            ots_sig_bytes: sig.to_bytes(),
            uss_tag: None,
        })
    }

    /// Sign a canonical consensus vote with Hybrid-Dual (WOTS+ Merkle + single-use Pure-IT CW tag).
    pub fn sign_vote_hybrid(
        ks: &mut OtsKeystoreWal,
        validator_id: ValidatorId,
        chain_id: u64,
        vote_msg: &[u8],
        it_r: u128,
        it_s: u128,
    ) -> Result<ValidatorVoteSig, OtsError> {
        let mut vote = Self::sign_vote_wots(ks, validator_id, chain_id, vote_msg)?;
        vote.uss_tag = Some(cw_vote_tag_it(it_r, it_s, vote_msg));
        Ok(vote)
    }
}

impl ConsensusAuthVerifier for WotsConsensusAuthVerifier {
    fn validator_key_root(&self, validator_id: ValidatorId) -> Option<Digest32> {
        self.validator_pubkeys.get(&validator_id).map(|pk| pk.root)
    }

    fn verify_validator_vote_non_repudiable(
        &self,
        validator_id: ValidatorId,
        msg: &[u8],
        sig: &ValidatorVoteSig,
    ) -> bool {
        if sig.validator_id != validator_id {
            return false;
        }
        self.validator_pubkeys.get(&validator_id).is_some_and(|pk| {
            OtsSignature::from_bytes(&sig.ots_sig_bytes).is_ok_and(|ots_sig| {
                verify_ots_signature(pk, TxDomain::ValidatorConsensus, self.chain_id, msg, &ots_sig)
                    .is_ok()
            })
        })
    }

    fn verify_validator_vote(
        &self,
        validator_id: ValidatorId,
        msg: &[u8],
        sig: &ValidatorVoteSig,
    ) -> bool {
        if !self.verify_validator_vote_non_repudiable(validator_id, msg, sig) {
            return false;
        }
        if !self.require_hybrid_dual {
            return true;
        }
        let Some(tag) = sig.uss_tag.as_ref() else {
            return false;
        };
        let msg_hash = domain_digest_256(b"VRNM_IT_VOTE_MSG_V1", &[msg]);
        let mut guard = self.it_state.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(cached) = guard.verified_it_msgs.get(&(validator_id, msg_hash)) {
            return ct_eq_16(cached, tag);
        }
        let Some(shares) = guard.local_it_shares.get_mut(&validator_id) else {
            return false;
        };
        if let Some(idx) = shares
            .iter()
            .position(|&(r, s)| verify_cw_vote_tag_it(r, s, msg, tag))
        {
            let (mut burned_r, mut burned_s) = shares.swap_remove(idx);
            zeroize_u128(&mut burned_r);
            zeroize_u128(&mut burned_s);
            if guard.verified_it_msgs.len() >= MAX_WOTS_VERIFIED_IT_MSGS {
                while let Some(oldest_key) = guard.verified_it_order.pop_front() {
                    if guard.verified_it_msgs.remove(&oldest_key).is_some() {
                        break;
                    }
                }
            }
            guard.verified_it_msgs.insert((validator_id, msg_hash), *tag);
            guard.verified_it_order.push_back((validator_id, msg_hash));
            true
        } else {
            false
        }
    }
}

// ============================================================================
// 4. StateFraudProof <-> safety_finality::FraudProof Bridge
// ============================================================================

/// Map a 1-honest-node [`FraudProofKind`] to [`StateViolationKind`].
#[inline]
pub const fn map_fraud_kind(kind: FraudProofKind) -> StateViolationKind {
    match kind {
        FraudProofKind::SupplyInflation | FraudProofKind::ShieldedPoolOverdraw => {
            StateViolationKind::SupplyInflation
        }
        FraudProofKind::InvalidSignature | FraudProofKind::InsufficientBalance => {
            StateViolationKind::UnauthorizedSpend
        }
        FraudProofKind::SpentNullifierReplay => StateViolationKind::SpentNullifierReplay,
        FraudProofKind::InvalidStateRoot | FraudProofKind::SpdzMacCheaterBlame => {
            StateViolationKind::InvalidStateRoot
        }
    }
}

/// Canonical compact witness bytes representing a [`StateFraudProof`] (decodable directly by
/// `InvalidStateFraudProof::verify_with_context` without any SHA3-256 `tx_root` fixed point, H-23).
pub fn encode_state_fraud_witness(proof: &StateFraudProof) -> Vec<u8> {
    proof.to_compact_fraud_bytes()
}

/// Legacy compatibility helper returning `state_proof.bad_header.tx_root` directly (no longer
/// requires an impossible SHA3-256 fixed point, H-23).
pub fn bridged_fraud_tx_root(witness_bytes: &[u8]) -> Digest32 {
    if let Some(sfp) = StateFraudProof::from_compact_fraud_bytes(witness_bytes) {
        sfp.bad_header.tx_root
    } else {
        domain_digest_256(b"VRNM_FRAUD_WITNESS_V1", &[witness_bytes])
    }
}

/// Verify a 1-honest-node [`StateFraudProof`] under `Sha3StateHash256`, enforce exact header root
/// equality against `(parent_header, offending_header)`, and bridge it into a
/// [`FraudProof::InvalidState`] consumable by `FinalityGuard`, `LightClient`, and `StatelessRpcGateway`.
pub fn bridge_state_fraud_to_safety_fraud<V: StateTxAuthVerifier>(
    state_proof: &StateFraudProof,
    tx_verifier: &V,
    parent_header: BlockHeader,
    offending_header: BlockHeader,
    offending_qc: QuorumCertificate,
) -> Result<FraudProof, FraudProofVerifyError> {
    // C-09: SpdzMacCheaterBlame MUST NEVER pass through InvalidStateFraudProof.
    if state_proof.kind == FraudProofKind::SpdzMacCheaterBlame {
        return Err(FraudProofVerifyError::ProofDoesNotDemonstrateFraud);
    }
    // 1. Independently verify the underlying 1-honest-node state fraud proof!
    verify_state_fraud_proof::<Sha3StateHash256, V>(state_proof, tx_verifier)?;
    // 2. Enforce exact header field equality + full 7-field SupplySnapshot binding (C-02, H-23, C-09).
    let expected_bad_state_root = crate::state_validity::bind_state_and_supply_root(
        &state_proof.bad_header.state_root,
        &state_proof.bad_header.supply,
    );
    let expected_prev_state_root = crate::state_validity::bind_state_and_supply_root(
        &state_proof.prev_header.state_root,
        &state_proof.prev_header.supply,
    );
    if state_proof.offending_height != offending_header.height
        || state_proof.bad_header.height != offending_header.height
        || state_proof.bad_header.epoch != offending_header.epoch
        || !ct_eq_32(&state_proof.bad_header.tx_root, &offending_header.tx_root)
        || !ct_eq_32(&expected_bad_state_root, &offending_header.state_root)
        || !ct_eq_32(
            &state_proof.bad_header.nullifier_root,
            &offending_header.nullifier_root,
        )
        || state_proof.bad_header.supply.total_minted != offending_header.total_minted
        || state_proof.bad_header.supply.total_burned != offending_header.total_burned
        || state_proof.bad_header.supply.circulating_supply != offending_header.circulating_supply
        || state_proof.prev_header.height != parent_header.height
        || state_proof.prev_header.epoch != parent_header.epoch
        || !ct_eq_32(&expected_prev_state_root, &parent_header.state_root)
        || !ct_eq_32(
            &state_proof.prev_header.nullifier_root,
            &parent_header.nullifier_root,
        )
        || state_proof.prev_header.supply.total_minted != parent_header.total_minted
        || state_proof.prev_header.supply.total_burned != parent_header.total_burned
        || state_proof.prev_header.supply.circulating_supply != parent_header.circulating_supply
    {
        return Err(FraudProofVerifyError::HeaderHashMismatch);
    }

    // H-15: Propagate compact witness serialization errors instead of silently emitting empty bytes!
    let witness_bytes = state_proof.try_to_compact_fraud_bytes()?;
    let violation = map_fraud_kind(state_proof.kind);
    let details = format!(
        "1-honest-node StateFraudProof({:?}) at height {}",
        state_proof.kind, state_proof.offending_height
    );
    Ok(FraudProof::InvalidState(InvalidStateFraudProof {
        parent_header,
        offending_header,
        offending_qc,
        violation,
        details,
        witness_bytes,
    }))
}

// ============================================================================
// 5. v4.0 Compact Fraud Proofs -> Glass-Break UniversalFraudCert (<= 4,096 B)
// ============================================================================

/// Exhaustive, privilege-safe mapping from sequential [`SessionLane`] enum discriminants into
/// disjoint `CAP_DOMAIN_*` bitmasks (fixes C-28 cross-lane privilege escalation).
#[inline]
pub const fn map_session_lane_to_cap_domain(lane: SessionLane) -> u8 {
    match lane {
        SessionLane::Express => CAP_DOMAIN_EXPRESS,
        SessionLane::Shielded => CAP_DOMAIN_SHIELDED,
        SessionLane::ItStreamChannel => CAP_DOMAIN_STREAM_CHANNEL,
        SessionLane::AgentCapability => CAP_DOMAIN_AGI_PROGRAM,
        SessionLane::ShardTeleport => CAP_DOMAIN_SHARD_TELEPORT,
    }
}

/// Safe conversion from [`OtsSessionHeader`] (`ots_session`) to [`AgentSessionHeader`]
/// (`agent_capability`) translating sequential `SessionLane` variants into exact `CAP_DOMAIN_*` bits.
impl From<&OtsSessionHeader> for AgentSessionHeader {
    #[inline]
    fn from(h: &OtsSessionHeader) -> Self {
        Self {
            chain_id: h.chain_id,
            shard_id: h.shard_id,
            epoch_start: h.epoch_start,
            epoch_end: h.epoch_end,
            max_spend_cap: h.max_spend_cap,
            allowed_lane: map_session_lane_to_cap_domain(h.allowed_lane),
            session_key_root: h.session_key_root,
        }
    }
}

impl From<OtsSessionHeader> for AgentSessionHeader {
    #[inline]
    fn from(h: OtsSessionHeader) -> Self {
        Self::from(&h)
    }
}

/// Verify and bridge a `StateFraudProof` into a cryptographically offender-bound
/// [`UniversalFraudCert`] (`SFAQ`, H-25, C-09, H-22).
///
/// Authenticates offenders directly via their ORIGINAL BFT consensus vote signatures on
/// `offending_header.vote_sign_bytes(vote_phase)` (`Commit` or `HeaderFinality` only),
/// anchors `proof.prev_header` strictly to `parent_header` (or canonical empty genesis at
/// height 1), and verifies `ShieldWithdraw` against `historical_epoch_committee` for
/// `offending_header.epoch`.
#[allow(clippy::too_many_arguments)]
pub fn bridge_state_fraud_to_universal_cert(
    proof: &StateFraudProof,
    parent_header: Option<&BlockHeader>,
    offending_header: &BlockHeader,
    vote_phase: VotePhase,
    chain_id: u64,
    offender_vote_sigs: &[ValidatorVoteSig],
    consensus_verifier: &dyn ConsensusAuthVerifier,
    historical_epoch_committee: Option<&BTreeSet<ValidatorId>>,
) -> Result<UniversalFraudCert, GlassBreakError> {
    bridge_state_fraud_to_universal_cert_with_recovery(
        proof,
        parent_header,
        None,
        offending_header,
        vote_phase,
        chain_id,
        offender_vote_sigs,
        consensus_verifier,
        historical_epoch_committee,
    )
}

/// Bridge a [`StateFraudProof`] into a compact [`UniversalFraudCert`] (`SFAQ`), supporting
/// post-Glass-Break blocks at height `cp.height + 1` whose `offending_header.prev_header_hash`
/// links to `recovery_parent = Some((recovery_header_hash, recovery_epoch))` (HIGH-10).
///
/// When `recovery_parent` is `Some((rec_hash, rec_ep))`, enforces `offending_header.epoch >= rec_ep`,
/// binds `offending_header.prev_header_hash == rec_hash`, anchors `proof.prev_header` to
/// `parent_header` (or canonical empty genesis at height 1), and normalizes ONLY
/// `FraudProofKind::SupplyInflation` to `rec_ep` during verification so genuine inflation,
/// `ShieldedPoolOverdraw`, nullifier replays, and unauthorized spends remain 100% provable.
#[allow(clippy::too_many_arguments)]
pub fn bridge_state_fraud_to_universal_cert_with_recovery(
    proof: &StateFraudProof,
    parent_header: Option<&BlockHeader>,
    recovery_parent: Option<(&Digest32, u64)>,
    offending_header: &BlockHeader,
    vote_phase: VotePhase,
    chain_id: u64,
    offender_vote_sigs: &[ValidatorVoteSig],
    consensus_verifier: &dyn ConsensusAuthVerifier,
    historical_epoch_committee: Option<&BTreeSet<ValidatorId>>,
) -> Result<UniversalFraudCert, GlassBreakError> {
    bridge_state_fraud_to_universal_cert_inner(
        proof,
        parent_header,
        recovery_parent,
        None,
        offending_header,
        vote_phase,
        chain_id,
        offender_vote_sigs,
        consensus_verifier,
        historical_epoch_committee,
    )
}

/// Bridge a height-1 [`StateFraudProof`] anchored to a chain's canonical
/// `GenesisConfig::genesis_hash()` (`R15-HIGH-05`) into a compact [`UniversalFraudCert`] (`SFAQ`).
#[allow(clippy::too_many_arguments)]
pub fn bridge_state_fraud_to_universal_cert_with_genesis(
    proof: &StateFraudProof,
    parent_header: Option<&BlockHeader>,
    genesis_hash: Option<&Digest32>,
    offending_header: &BlockHeader,
    vote_phase: VotePhase,
    chain_id: u64,
    offender_vote_sigs: &[ValidatorVoteSig],
    consensus_verifier: &dyn ConsensusAuthVerifier,
    historical_epoch_committee: Option<&BTreeSet<ValidatorId>>,
) -> Result<UniversalFraudCert, GlassBreakError> {
    bridge_state_fraud_to_universal_cert_inner(
        proof,
        parent_header,
        None,
        genesis_hash,
        offending_header,
        vote_phase,
        chain_id,
        offender_vote_sigs,
        consensus_verifier,
        historical_epoch_committee,
    )
}

#[allow(clippy::too_many_arguments)]
fn bridge_state_fraud_to_universal_cert_inner(
    proof: &StateFraudProof,
    parent_header: Option<&BlockHeader>,
    recovery_parent: Option<(&Digest32, u64)>,
    genesis_hash: Option<&Digest32>,
    offending_header: &BlockHeader,
    vote_phase: VotePhase,
    chain_id: u64,
    offender_vote_sigs: &[ValidatorVoteSig],
    consensus_verifier: &dyn ConsensusAuthVerifier,
    historical_epoch_committee: Option<&BTreeSet<ValidatorId>>,
) -> Result<UniversalFraudCert, GlassBreakError> {
    if proof.kind == FraudProofKind::SpdzMacCheaterBlame {
        return Err(GlassBreakError::InvalidProof(
            "SpdzMacCheaterBlame must use bridge_spdz_blame_to_universal_cert".into(),
        ));
    }
    // H-22: Never slash honest BFT Prepare QCs over placeholder headers; restrict to Commit / HeaderFinality.
    if !matches!(vote_phase, VotePhase::Commit | VotePhase::HeaderFinality) {
        return Err(GlassBreakError::InvalidProof(
            "StateFraud requires VotePhase::Commit or VotePhase::HeaderFinality".into(),
        ));
    }
    let effective_proof_owned: Option<StateFraudProof> =
        if let Some((_rec_hash, rec_ep)) = recovery_parent {
            if offending_header.epoch < rec_ep {
                return Err(GlassBreakError::InvalidProof(
                    "post-recovery offending_header.epoch is below recovery_epoch".into(),
                ));
            }
            if proof.kind == FraudProofKind::SupplyInflation {
                let adj = crate::safety_finality::normalize_recovery_supply_inflation_sfp(
                    proof, rec_ep,
                )
                .ok_or_else(|| {
                    GlassBreakError::InvalidProof(
                        "failed to normalize post-recovery SupplyInflation StateFraudProof".into(),
                    )
                })?;
                Some(adj)
            } else {
                None
            }
        } else {
            None
        };
    let proof_for_verify = effective_proof_owned.as_ref().unwrap_or(proof);
    let tx_v = BorrowedPublicTxAuthVerifier::new(
        chain_id,
        proof_for_verify.offending_height,
        historical_epoch_committee.map(|c| (c, consensus_verifier)),
    )
    .with_shard_id(offending_header.shard_id);
    verify_state_fraud_proof::<Sha3StateHash256, _>(proof_for_verify, &tx_v)
        .map_err(|e| GlassBreakError::InvalidProof(format!("StateFraudProof invalid: {e:?}")))?;
    let expected_bad_state_root = crate::state_validity::bind_state_and_supply_root(
        &proof.bad_header.state_root,
        &proof.bad_header.supply,
    );
    if proof.offending_height != offending_header.height
        || proof.bad_header.height != offending_header.height
        || proof.bad_header.epoch != offending_header.epoch
        || !ct_eq_32(&proof.bad_header.tx_root, &offending_header.tx_root)
        || !ct_eq_32(&expected_bad_state_root, &offending_header.state_root)
        || !ct_eq_32(
            &proof.bad_header.nullifier_root,
            &offending_header.nullifier_root,
        )
        || proof.bad_header.supply.total_minted != offending_header.total_minted
        || proof.bad_header.supply.total_burned != offending_header.total_burned
        || proof.bad_header.supply.circulating_supply != offending_header.circulating_supply
    {
        return Err(GlassBreakError::InvalidProof(
            "StateFraudProof bad_header mismatches offending BlockHeader".into(),
        ));
    }
    // C-09, H-16 & HIGH-10: Strictly anchor proof.prev_header (including tx_root and genesis
    // prev_block_hash) against authenticated parent_header (or canonical empty genesis at height 1)
    // and verify exact offending_header.prev_header_hash linkage against either
    // `parent_hdr.header_hash()` or the post-Glass-Break `recovery_hash`!
    let check_parent_fields = |parent_hdr: &BlockHeader| -> Result<(), GlassBreakError> {
        let expected_prev_state_root = crate::state_validity::bind_state_and_supply_root(
            &proof.prev_header.state_root,
            &proof.prev_header.supply,
        );
        let prev_genesis_link_ok =
            parent_hdr.height != 0 || proof.prev_header.prev_block_hash == [0u8; 32];
        if offending_header.shard_id != parent_hdr.shard_id
            || parent_hdr.height.checked_add(1) != Some(offending_header.height)
            || proof.prev_header.height != parent_hdr.height
            || proof.prev_header.epoch != parent_hdr.epoch
            || !prev_genesis_link_ok
            || !ct_eq_32(&proof.prev_header.tx_root, &parent_hdr.tx_root)
            || !ct_eq_32(&expected_prev_state_root, &parent_hdr.state_root)
            || !ct_eq_32(&proof.prev_header.nullifier_root, &parent_hdr.nullifier_root)
            || proof.prev_header.supply.total_minted != parent_hdr.total_minted
            || proof.prev_header.supply.total_burned != parent_hdr.total_burned
            || proof.prev_header.supply.circulating_supply != parent_hdr.circulating_supply
        {
            return Err(GlassBreakError::InvalidProof(
                "StateFraudProof prev_header mismatches authenticated parent BlockHeader".into(),
            ));
        }
        Ok(())
    };
    let check_empty_genesis_fields = || -> Result<(), GlassBreakError> {
        let empty_genesis_root =
            crate::state_validity::compute_merkle_root::<Sha3StateHash256>(&[]);
        if proof.prev_header.height != 0
            || proof.prev_header.epoch != 0
            || proof.prev_header.prev_block_hash != [0u8; 32]
            || proof.prev_header.supply != crate::state_validity::SupplySnapshot::default()
            || !ct_eq_32(&proof.prev_header.tx_root, &empty_genesis_root)
            || !ct_eq_32(&proof.prev_header.state_root, &empty_genesis_root)
            || !ct_eq_32(&proof.prev_header.nullifier_root, &empty_genesis_root)
        {
            return Err(GlassBreakError::InvalidProof(
                "height-1 StateFraudProof prev_header must match canonical empty genesis".into(),
            ));
        }
        Ok(())
    };
    if let Some((rec_hash, _rec_ep)) = recovery_parent {
        if !ct_eq_32(&offending_header.prev_header_hash, rec_hash) {
            return Err(GlassBreakError::InvalidProof(
                "post-recovery offending_header.prev_header_hash mismatches recovery_header_hash"
                    .into(),
            ));
        }
        if let Some(parent_hdr) = parent_header {
            check_parent_fields(parent_hdr)?;
        } else if offending_header.height == 1 {
            check_empty_genesis_fields()?;
        } else {
            return Err(GlassBreakError::InvalidProof(
                "post-recovery StateFraudProof at height > 1 requires authenticated parent_header"
                    .into(),
            ));
        }
    } else if let Some(parent_hdr) = parent_header {
        if !ct_eq_32(&offending_header.prev_header_hash, &parent_hdr.header_hash()) {
            return Err(GlassBreakError::InvalidProof(
                "StateFraudProof offending_header.prev_header_hash mismatches parent BlockHeader"
                    .into(),
            ));
        }
        check_parent_fields(parent_hdr)?;
    } else if offending_header.height == 1
        && (ct_eq_32(
            &offending_header.prev_header_hash,
            &crate::safety_finality::GENESIS_HEADER_HASH,
        ) || genesis_hash
            .is_some_and(|gh| ct_eq_32(&offending_header.prev_header_hash, gh)))
    {
        check_empty_genesis_fields()?;
    } else {
        return Err(GlassBreakError::InvalidProof(
            "StateFraudProof requires authenticated parent_header (or canonical genesis at height 1)"
                .into(),
        ));
    }

    // C-07: Canonicalize offender signatures in strictly ascending validator_id order (reject duplicates).
    let mut canonical_sigs: Vec<ValidatorVoteSig> = offender_vote_sigs.to_vec();
    canonical_sigs.sort_by_key(|s| s.validator_id);
    let vote_msg = offending_header.vote_sign_bytes(vote_phase);
    let mut offenders = Vec::with_capacity(canonical_sigs.len());
    let mut seen_ids = BTreeSet::new();
    for s in &canonical_sigs {
        if !seen_ids.insert(s.validator_id) {
            return Err(GlassBreakError::InvalidProof(
                "StateFraud duplicate offender signature".into(),
            ));
        }
        if !consensus_verifier.verify_validator_vote_non_repudiable(s.validator_id, &vote_msg, s) {
            return Err(GlassBreakError::InvalidProof(
                "StateFraud offender BFT vote signature failed verification".into(),
            ));
        }
        offenders.push(s.validator_id);
    }
    let sfp_bytes = proof
        .try_to_compact_fraud_bytes()
        .map_err(|e| GlassBreakError::InvalidProof(format!("StateFraudProof too large: {e:?}")))?;
    let mut prefix = Vec::with_capacity(8 + 1 + crate::safety_finality::BLOCK_HEADER_BYTES);
    prefix.extend_from_slice(&chain_id.to_le_bytes());
    prefix.push(vote_phase as u8);
    prefix.extend_from_slice(&offending_header.to_bytes());
    let evidence = encode_authenticated_evidence(b"SFAQ", &prefix, &sfp_bytes, &canonical_sigs)?;
    // H-16: Bind digest_a strictly to signed `offending_header.prev_header_hash` so relayers can
    // never malleate `sfp.prev_header` fields to split `fraud_bundle_root`.
    let digest_a = offending_header.prev_header_hash;
    // C-07: Deterministically bind digest_b to offending_header.header_hash().
    let digest_b = offending_header.header_hash();
    let cert = UniversalFraudCert::new(
        UniversalFraudKind::StateFraud,
        offending_header.shard_id,
        offending_header.epoch,
        proof.offending_height,
        offenders,
        digest_a,
        digest_b,
        evidence,
    )?;
    debug_assert!(cert.to_bytes()?.len() <= MAX_UNIVERSAL_FRAUD_CERT_BYTES);
    Ok(cert)
}

/// Verify and bridge a dishonest-majority SPDZ [`BlameCertificate`] (`SBD2` or `SNOC`) into a
/// domain-scoped [`UniversalFraudCert`] (`SPB2`, H-25 & R12 H-04).
///
/// Authenticates `culprit` via its ORIGINAL domain-scoped pre-opening SPDZ broadcast signature
/// (`spdz_blame_culprit_sign_bytes_scoped`, binding `(chain_id, shard_id, epoch)` and covering
/// ONLY the culprit's broadcast share & tag, NEVER containing victim `(k, s)` secrets!).
#[allow(clippy::too_many_arguments)]
pub fn bridge_spdz_blame_to_universal_cert(
    blame: &BlameCertificate,
    chain_id: u64,
    shard_id: u16,
    epoch: u64,
    committee_map: &[ValidatorId],
    culprit_pre_opening_sig: &ValidatorVoteSig,
    consensus_verifier: &dyn ConsensusAuthVerifier,
    bdoz_key_commitments: Option<&crate::state_validity::BdozKeyCommitmentMap>,
) -> Result<UniversalFraudCert, GlassBreakError> {
    let party_idx = blame.culprit_party.ok_or_else(|| {
        GlassBreakError::InvalidProof("SPDZ blame without attributed culprit_party cannot slash".into())
    })? as usize;
    let culprit = *committee_map.get(party_idx).ok_or_else(|| {
        GlassBreakError::InvalidProof(format!(
            "SPDZ culprit_party {party_idx} out of bounds for committee_map len {}",
            committee_map.len()
        ))
    })?;
    UniversalFraudCert::from_scoped_spdz_blame(
        blame,
        chain_id,
        shard_id,
        epoch,
        culprit,
        culprit_pre_opening_sig,
        consensus_verifier,
        bdoz_key_commitments,
    )
}

/// Verify and bridge an AGI prompt-injection [`CapabilityBreachProof`] into a cryptographically
/// verified [`UniversalFraudCert`] (`DCBQ` / `CAP2`, M-02, M-20, H-25).
///
/// Verifies BOTH on-chain `(owner_vid, registered_cert)` ownership binding in `registered_cap_certs`
/// AND `breach.verify_with_cert(registered_cert, offending_request, chain_id)`.
#[allow(clippy::too_many_arguments)]
pub fn bridge_capability_breach_to_universal_cert(
    breach: &CapabilityBreachProof,
    registered_cert: &AgentCapabilityCert,
    offending_request: &DelegatedSpendRequest,
    owner_vid: ValidatorId,
    registered_cap_certs: &BTreeMap<[u8; 32], (ValidatorId, AgentCapabilityCert)>,
    chain_id: u64,
    epoch: u64,
) -> Result<UniversalFraudCert, GlassBreakError> {
    // M-20: Cryptographically verify that `owner_vid` is the anchored on-chain owner of `registered_cert`!
    let (anchored_vid, anchored_cert) = registered_cap_certs.get(&breach.cert_id).ok_or_else(|| {
        GlassBreakError::InvalidProof(
            "CapabilityBreachProof cert_id is not anchored in registered_cap_certs".into(),
        )
    })?;
    if *anchored_vid != owner_vid || anchored_cert != registered_cert {
        return Err(GlassBreakError::InvalidProof(
            "CapabilityBreachProof owner_vid or cert mismatches registered_cap_certs anchor".into(),
        ));
    }
    if !breach.verify_with_cert(registered_cert, offending_request, chain_id) {
        return Err(GlassBreakError::InvalidProof(
            "CapabilityBreachProof failed cryptographic verify_with_cert".into(),
        ));
    }
    let cap_bytes = breach.to_compact_fraud_bytes();
    let req_bytes = encode_delegated_spend_request(offending_request)?;
    let cap_len = u16::try_from(cap_bytes.len())
        .map_err(|_| GlassBreakError::InvalidProof("CAPB bytes exceed u16".into()))?;
    let req_len = u16::try_from(req_bytes.len())
        .map_err(|_| GlassBreakError::InvalidProof("DelegatedSpendRequest exceeds u16".into()))?;
    let mut inner = Vec::with_capacity(8 + cap_bytes.len() + req_bytes.len());
    inner.extend_from_slice(b"CAP2");
    inner.extend_from_slice(&cap_len.to_le_bytes());
    inner.extend_from_slice(&cap_bytes);
    inner.extend_from_slice(&req_len.to_le_bytes());
    inner.extend_from_slice(&req_bytes);
    let evidence = encode_dcbq_evidence(&inner)?;
    let digest_a = breach.cert_id;
    let digest_b = domain_digest_256(b"VRNM_CAP_BREACH_V4", &[&evidence]);
    UniversalFraudCert::new(
        UniversalFraudKind::DelegationCapBreach,
        breach.header.shard_id,
        epoch,
        breach.attempted_amount,
        vec![owner_vid],
        digest_a,
        digest_b,
        evidence,
    )
}

/// Verify and bridge a stale-state `ItStreamChannel` [`ChannelDisputeProof`] against an anchored
/// [`ChannelAnchorRecord`] into a self-authenticating [`UniversalFraudCert`] (`CHDQ`, M-07).
///
/// Relies strictly on `dispute.verify_dispute(...)`, which verifies the payer's embedded
/// `VRNM_STR_UCLOSE_V4` close-claim WOTS+ signature and newer-checkpoint WOTS+ signature against
/// `anchor.payer_hash_anchor`, requiring ZERO consensus-validator signature!
pub fn bridge_channel_dispute_self_authenticated(
    dispute: &ChannelDisputeProof,
    anchor: &ChannelAnchorRecord,
    shard_id: u16,
    epoch: u64,
) -> Result<UniversalFraudCert, GlassBreakError> {
    let is_stale_dispute = dispute.newer_cumulative > dispute.stale_cumulative
        || (dispute.newer_seq > dispute.stale_seq
            && dispute.newer_cumulative >= dispute.stale_cumulative);
    if dispute.channel_id != anchor.channel_id
        || !is_stale_dispute
        || anchor.expected_r == 0
        || anchor.payer_hash_anchor == [0u8; 32]
        || !dispute.verify_dispute(
            anchor.expected_r,
            dispute.revealed_newer_pad,
            &anchor.payer_hash_anchor,
        )
    {
        return Err(GlassBreakError::InvalidProof(
            "ChannelDisputeProof failed anchored cryptographic verification".into(),
        ));
    }
    let inner = dispute.to_compact_fraud_bytes();
    let evidence = encode_chdq_evidence(&inner)?;
    let digest_a = domain_digest_256(
        b"VRNM_CHAN_STALE_V4",
        &[&dispute.channel_id.to_le_bytes(), &dispute.stale_seq.to_le_bytes()],
    );
    let digest_b = domain_digest_256(b"VRNM_CHAN_NEWER_V4", &[&evidence]);
    UniversalFraudCert::new(
        UniversalFraudKind::ChannelDispute,
        shard_id,
        epoch,
        dispute.newer_seq,
        vec![anchor.counterparty_id],
        digest_a,
        digest_b,
        evidence,
    )
}

/// Compatibility wrapper forwarding to [`bridge_channel_dispute_self_authenticated`] (M-07: no
/// longer requires an unobtainable `VRNM_CHAN_UNILATERAL_CLOSE_V3` consensus validator signature).
#[allow(clippy::too_many_arguments)]
pub fn bridge_channel_dispute_to_universal_cert(
    dispute: &ChannelDisputeProof,
    anchor: &ChannelAnchorRecord,
    shard_id: u16,
    epoch: u64,
    _payer_close_claim_sig: &ValidatorVoteSig,
    _consensus_verifier: &dyn ConsensusAuthVerifier,
) -> Result<UniversalFraudCert, GlassBreakError> {
    bridge_channel_dispute_self_authenticated(dispute, anchor, shard_id, epoch)
}

/// Verify and bridge an offline-delegated OTS session [`DelegationCapBreachProof`] into a
/// self-authenticating [`UniversalFraudCert`] (`DCBQ`, M-20, H-25).
///
/// Verifies on-chain `owner_vid` binding in `registered_session_certs` AND embedded cold-wallet
/// delegation WOTS+ sig + hot-session offending tx WOTS+ sig via `breach.verify()`.
pub fn bridge_delegation_breach_to_universal_cert(
    breach: &DelegationCapBreachProof,
    owner_vid: ValidatorId,
    registered_session_certs: &BTreeMap<[u8; 32], ValidatorId>,
    epoch: u64,
) -> Result<UniversalFraudCert, GlassBreakError> {
    // M-20: Verify on-chain owner_vid binding before populating offenders!
    let anchored_vid = registered_session_certs.get(&breach.cert_id).ok_or_else(|| {
        GlassBreakError::InvalidProof(
            "DelegationCapBreachProof cert_id is not anchored in registered_session_certs".into(),
        )
    })?;
    if *anchored_vid != owner_vid {
        return Err(GlassBreakError::InvalidProof(
            "DelegationCapBreachProof owner_vid mismatches registered_session_certs anchor".into(),
        ));
    }
    if breach.offending_tx_bytes.is_empty() {
        return Err(GlassBreakError::InvalidProof(
            "DelegationCapBreachProof requires non-empty offending_tx_bytes".into(),
        ));
    }
    breach
        .verify()
        .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
    let inner = breach
        .to_compact_fraud_bytes()
        .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
    let evidence = encode_dcbq_evidence(&inner)?;
    let digest_a = breach.cert_id;
    let digest_b = domain_digest_256(b"VRNM_OTS_DELEG_BREACH_V4", &[&evidence]);
    UniversalFraudCert::new(
        UniversalFraudKind::DelegationCapBreach,
        breach.header.shard_id,
        epoch,
        breach.observed_value,
        vec![owner_vid],
        digest_a,
        digest_b,
        evidence,
    )
}

/// Verify and bridge a Fractal WAN Mesh [`ShardDeltaFraudProof`] into a cryptographically
/// offender-bound [`UniversalFraudCert`] (`SDFQ`, C-06, H-10).
pub fn bridge_shard_delta_fraud_to_universal_cert(
    proof: &ShardDeltaFraudProof,
    rlc_gamma: u128,
    offender_sigs: &[ValidatorVoteSig],
    consensus_verifier: &dyn ConsensusAuthVerifier,
) -> Result<UniversalFraudCert, GlassBreakError> {
    // C-05: Always bind `gamma` deterministically to the committed ShardCheckpointHeader transcript!
    let derived_gamma = crate::shard_fraud_proof::derive_shard_rlc_gamma(&proof.bad_header);
    if rlc_gamma != derived_gamma {
        return Err(GlassBreakError::InvalidProof(
            "ShardDeltaFraud rlc_gamma does not match deterministic committed header transcript"
                .into(),
        ));
    }
    proof
        .verify_fraud(derived_gamma)
        .map_err(|e| GlassBreakError::InvalidProof(e.to_string()))?;
    let hdr_bytes = proof.bad_header.to_bytes();
    // C-11: Verify offender signatures directly against `ShardCheckpointHeader::signing_bytes()`
    // (`VRNM_SHARD_CHECKPOINT_V4`) so real production shard committee signatures bridge cleanly!
    let sign_msg = proof.bad_header.signing_bytes();
    // C-07: Canonicalize offender signatures in strictly ascending validator_id order (reject duplicates).
    let mut canonical_sigs: Vec<ValidatorVoteSig> = offender_sigs.to_vec();
    canonical_sigs.sort_by_key(|s| s.validator_id);
    let mut offenders = Vec::with_capacity(canonical_sigs.len());
    let mut seen_ids = BTreeSet::new();
    for s in &canonical_sigs {
        if !seen_ids.insert(s.validator_id) {
            return Err(GlassBreakError::InvalidProof(
                "ShardDeltaFraud duplicate offender signature".into(),
            ));
        }
        if !consensus_verifier.verify_validator_vote_non_repudiable(s.validator_id, &sign_msg, s) {
            return Err(GlassBreakError::InvalidProof(
                "ShardDeltaFraud offender signature failed verification".into(),
            ));
        }
        offenders.push(s.validator_id);
    }
    let raw_sdfp = proof.to_compact_fraud_bytes();
    let evidence = encode_authenticated_evidence(
        b"SDFQ",
        &derived_gamma.to_le_bytes(),
        &raw_sdfp,
        &canonical_sigs,
    )?;
    let digest_a = domain_digest_256(b"VRNM_SHARD_HDR_V4", &[&hdr_bytes]);
    let digest_b = domain_digest_256(b"VRNM_SHARD_DELTA_FRAUD_V4", &[&evidence]);
    UniversalFraudCert::new(
        UniversalFraudKind::ShardDeltaFraud,
        proof.bad_header.shard_id,
        proof.bad_header.epoch,
        proof.bad_header.epoch,
        offenders,
        digest_a,
        digest_b,
        evidence,
    )
}

/// Bridge an ACTIVATED, fraud-anchored [`GlassBreakCoordinator`] recovery state +
/// [`RecoveryGenesisHeader`] + [`RecoveryCommitteePlan`] directly into
/// [`EpochRatchetEngine::handover_spdz_committee`] (M-10, H-17 & R12 C-03/H-02/H-03).
///
/// Requires `coordinator` to ALREADY be in `GlassBreakState::Recovered { recovery_header, new_committee }`
/// on the matching `shard_id`, binds `old_engine.num_parties()` and `> f_old` proven active
/// offenders to `coordinator.committees_by_epoch()[compromised_epoch]`, harmonizes cross-partition
/// non-zero `fraud_bundle_root` checks (H-02), and verifies `recovery_header.signatures` with
/// non-repudiable public WOTS+ (H-03) plus surviving-core endorsement parity (C-04).
#[allow(clippy::too_many_arguments)]
pub fn handover_spdz_for_glass_break_plan<C: SpdzCommitmentScheme>(
    coordinator: &GlassBreakCoordinator,
    ratchet: &mut EpochRatchetEngine,
    plan: &RecoveryCommitteePlan,
    recovery_header: &RecoveryGenesisHeader,
    verifier: &dyn ConsensusAuthVerifier,
    session_id: u64,
    old_engine: impl std::borrow::Borrow<SpdzProtocolEngine>,
    old_slots: impl AsRef<[AuthValue]>,
    commit_scheme: &C,
) -> Result<RatchetedSpdzEpoch, RatchetError> {
    // R12 C-03: Require an activated `GlassBreakCoordinator` already in `Recovered` state so
    // unauthenticated self-appointed validator subsets can NEVER hijack the SPDZ shielded pool!
    let (activated_header, activated_committee) = match coordinator.state() {
        GlassBreakState::Recovered {
            recovery_header: act_hdr,
            new_committee: act_comm,
        } => (act_hdr, act_comm),
        _ => return Err(RatchetError::EmptyCommittee),
    };

    // H-17, R12 C-03 & R16 HIGH-01: Enforce ratchet epoch alignment (`compromised_epoch ==
    // ratchet.current_epoch()` and `recovery_epoch in (cur_epoch + 1)..=(cur_epoch + 2)` matching
    // R15-CRIT-04 multi-epoch recovery jumps) and exact shard_id binding to coordinator!
    let cur_epoch = ratchet.current_epoch();
    let min_recovery_epoch = cur_epoch.checked_add(1).ok_or(RatchetError::EpochExpired {
        share_epoch: recovery_header.recovery_epoch,
        active_epoch: cur_epoch,
    })?;
    let max_recovery_epoch = cur_epoch.saturating_add(2);
    if plan.shard_id != coordinator.shard_id()
        || recovery_header.shard_id != coordinator.shard_id()
        || activated_header.shard_id != coordinator.shard_id()
        || plan.compromised_epoch != cur_epoch
        || plan.recovery_epoch < min_recovery_epoch
        || plan.recovery_epoch > max_recovery_epoch
        || recovery_header.recovery_epoch != plan.recovery_epoch
        || activated_header.recovery_epoch != plan.recovery_epoch
    {
        return Err(RatchetError::EpochExpired {
            share_epoch: recovery_header.recovery_epoch,
            active_epoch: cur_epoch,
        });
    }

    // R12 C-03 & H-02: Bind `recovery_header` identically to BOTH the activated coordinator header
    // and `plan.build_genesis_header()`, harmonizing cross-partition `fraud_bundle_root` checks on
    // non-zero roots backed by `coordinator`'s verified recovery!
    let expected = plan.build_genesis_header();
    if plan.fraud_bundle_root == [0u8; 32]
        || recovery_header.fraud_bundle_root == [0u8; 32]
        || activated_header.fraud_bundle_root == [0u8; 32]
        || recovery_header.shard_id != expected.shard_id
        || recovery_header.recovery_epoch != expected.recovery_epoch
        || recovery_header.parent_checkpoint_height != expected.parent_checkpoint_height
        || recovery_header.parent_checkpoint_hash != expected.parent_checkpoint_hash
        || recovery_header.parent_state_root != expected.parent_state_root
        || recovery_header.slashed_offenders_root != expected.slashed_offenders_root
        || recovery_header.new_validator_set_root != expected.new_validator_set_root
        || recovery_header.parent_checkpoint_height != activated_header.parent_checkpoint_height
        || recovery_header.parent_checkpoint_hash != activated_header.parent_checkpoint_hash
        || recovery_header.parent_state_root != activated_header.parent_state_root
        || recovery_header.slashed_offenders_root != activated_header.slashed_offenders_root
        || recovery_header.new_validator_set_root != activated_header.new_validator_set_root
        || recovery_header.fraud_bundle_root != activated_header.fraud_bundle_root
    {
        return Err(RatchetError::EpochExpired {
            share_epoch: recovery_header.recovery_epoch,
            active_epoch: plan.recovery_epoch,
        });
    }

    // H-17 & R12 C-03: Bind `slashed_offenders` to `coordinator.proven_offenders()`, verify
    // `> f_old` compromised committee offenders AND `old_engine.num_parties() == compromised_committee.len()`,
    // and bind `new_set` identically to `activated_committee`!
    let Some(compromised_committee) = coordinator
        .committees_by_epoch()
        .get(&plan.compromised_epoch)
    else {
        return Err(RatchetError::EmptyCommittee);
    };
    if old_engine.borrow().num_parties() != compromised_committee.len() {
        return Err(RatchetError::EmptyCommittee);
    }
    let offender_set: BTreeSet<ValidatorId> = plan.slashed_offenders.iter().copied().collect();
    let new_set: BTreeSet<ValidatorId> = plan.reconstituted_committee.iter().copied().collect();
    let activated_set: BTreeSet<ValidatorId> = activated_committee.iter().copied().collect();
    let proven_offenders = coordinator.proven_offenders();
    let compromised_active_offenders = offender_set
        .iter()
        .filter(|vid| compromised_committee.contains(vid))
        .count();
    let old_max_faults = compromised_committee.len().saturating_sub(1) / 3;
    if offender_set.is_empty()
        || !offender_set.is_subset(proven_offenders)
        || compromised_active_offenders <= old_max_faults
        || new_set.len() < 4
        || new_set.len() != plan.reconstituted_committee.len()
        || new_set != activated_set
        || !new_set.is_disjoint(&offender_set)
        || !new_set.is_disjoint(proven_offenders)
    {
        return Err(RatchetError::EmptyCommittee);
    }

    if recovery_header.signatures.len() > new_set.len() {
        return Err(RatchetError::EmptyCommittee);
    }
    let retained_surviving_core: BTreeSet<ValidatorId> = compromised_committee
        .iter()
        .copied()
        .filter(|vid| !proven_offenders.contains(vid) && new_set.contains(vid))
        .collect();
    let q_new = crate::safety_finality::bft_quorum_size(new_set.len());
    let msg = recovery_header.sign_bytes();
    let mut seen_signers = BTreeSet::new();
    let mut valid_signers = BTreeSet::new();
    let mut valid_surviving_core_signers = BTreeSet::new();
    for sig in &recovery_header.signatures {
        if !seen_signers.insert(sig.validator_id) {
            return Err(RatchetError::EmptyCommittee);
        }
        // R12 H-03: Globally broadcast RecoveryGenesisHeader uses non-repudiable public WOTS+
        // verification so Hybrid-Dual mode never deadlocks SPDZ handover!
        if new_set.contains(&sig.validator_id)
            && verifier.verify_validator_vote_non_repudiable(sig.validator_id, &msg, sig)
        {
            valid_signers.insert(sig.validator_id);
            if retained_surviving_core.contains(&sig.validator_id) {
                valid_surviving_core_signers.insert(sig.validator_id);
            }
        }
    }
    let min_core_anchors = usize::from(!retained_surviving_core.is_empty());
    if valid_signers.len() < q_new || valid_surviving_core_signers.len() < min_core_anchors {
        return Err(RatchetError::EmptyCommittee);
    }
    let target_epoch = plan.recovery_epoch;
    let old_parties = old_engine.borrow().num_parties();
    let mut staged_ratchet = EpochRatchetEngine::new(cur_epoch);
    let mut ratcheted = staged_ratchet.handover_spdz_committee(
        session_id,
        old_engine.borrow(),
        old_slots.as_ref(),
        new_set.len(),
        commit_scheme,
    )?;
    let mut step: u32 = 1;
    while staged_ratchet.current_epoch() < target_epoch {
        let step_sid = crate::spdz_mpc::derive_sub_session_id(
            session_id,
            b"GBHNDVR+",
            step,
            target_epoch as u32,
        );
        let next = staged_ratchet.handover_spdz_committee(
            step_sid,
            &ratcheted.engine,
            &ratcheted.slots,
            new_set.len(),
            commit_scheme,
        )?;
        EpochRatchetEngine::retire_old_epoch(ratcheted.engine, ratcheted.slots);
        ratcheted = next;
        step = step.saturating_add(1);
    }
    ratcheted.receipt.old_epoch = cur_epoch;
    ratcheted.receipt.old_num_parties = old_parties;
    *ratchet = staged_ratchet;
    Ok(ratcheted)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::address::{Network, VernamAddress};
    use crate::ots_sig::{OtsSecretSeed, UnsignedTx};
    use crate::safety_finality::{
        EquivocationProof, FraudAction, LightClient, VotePhase,
    };
    use crate::state_validity::DeterministicStateEngine;
    use crate::uss_it::{UssParams, UssVerifierKeyStore, UssWalBook};
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    static BRIDGE_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_dir(label: &str) -> PathBuf {
        let seq = BRIDGE_SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!(
            "vernam_bridge_{}_{}_{}",
            label,
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&p);
        p
    }

    #[test]
    fn test_sha3_state_hash_and_unified_hybrid_tx_auth_verifier() {
        let d = temp_dir("unified");
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            &d,
            OtsSecretSeed::from_master_seed(&[0x31u8; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let params = UssParams::full_dishonest_majority(4).unwrap();
        let (mut uss_book, shares) =
            UssWalBook::create_offline(d.join("uss.bin"), params, 2).unwrap();

        let mut v3_store = UssVerifierKeyStore::new(4).unwrap();
        for s in &shares[3] {
            v3_store.install_share(*ks.address().as_bytes(), s.clone()).unwrap();
        }

        let sender = ks.address();
        let recip = VernamAddress::from_bytes([0x44u8; 32]);
        let unsigned = UnsignedTx::express(Network::Mainnet, sender, recip, 1_000, 100, 0, 500);
        let signed = ks
            .sign_hybrid_tx_crash_safe(&unsigned, &mut uss_book, None)
            .unwrap();
        let vtx = signed_tx_to_validated_tx(&signed).unwrap();

        // 1. State engine execution using Sha3StateHash256 + UnifiedTxAuthVerifier (HybridDual!).
        let mut engine = DeterministicStateEngine::<Sha3StateHash256>::genesis();
        let verifier =
            UnifiedTxAuthVerifier::with_uss_store(Network::Mainnet.chain_id(), 10, v3_store);
        let mint_tx = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: *sender.as_bytes(),
            amount: 5_000,
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        let hdr1 = engine
            .apply_block_verified(&[mint_tx], &verifier)
            .expect("apply genesis mint block");
        assert_eq!(hdr1.height, 1);

        let hdr2 = engine
            .apply_block_verified(&[vtx.clone()], &verifier)
            .expect("apply HybridDual tx block");
        assert_eq!(hdr2.height, 2);
        assert_eq!(engine.balance_of(sender.as_bytes()), 3_900);
        assert_eq!(engine.balance_of(recip.as_bytes()), 1_000);

        // 2. Also verify via safety_finality::TxAuthVerifier interface (public OTS verifier).
        let pub_verifier = UnifiedTxAuthVerifier::public_ots(Network::Mainnet.chain_id(), 10);
        let nullifier = SafetyTxAuthVerifier::verify_tx_auth(
            &pub_verifier,
            &unsigned.canonical_signing_bytes(),
            sender.as_bytes(),
            &signed.to_bytes(),
        )
        .expect("safety_finality TxAuthVerifier passes");
        assert_eq!(nullifier, compute_tx_nullifier(sender.as_bytes(), 0));

        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn test_wots_consensus_verifier_equivocation_triggers_safety_freeze() {
        let d0 = temp_dir("val0");
        let d1 = temp_dir("val1");
        let d2 = temp_dir("val2");
        let chain_id = Network::Mainnet.chain_id();

        let mut ks0 = OtsKeystoreWal::create_from_seed_with_kdf(
            &d0,
            OtsSecretSeed::from_master_seed(&[0xA0u8; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let mut ks1 = OtsKeystoreWal::create_from_seed_with_kdf(
            &d1,
            OtsSecretSeed::from_master_seed(&[0xA1u8; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let ks2 = OtsKeystoreWal::create_from_seed_with_kdf(
            &d2,
            OtsSecretSeed::from_master_seed(&[0xA2u8; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();

        let mut reg = WotsConsensusAuthVerifier::new(chain_id);
        reg.register_validator(0, ks0.public_key());
        reg.register_validator(1, ks1.public_key());
        reg.register_validator(2, ks2.public_key());

        let hdr_a = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: [0u8; 32],
            tx_root: [0x11u8; 32],
            state_root: [0x22u8; 32],
            validator_set_root: [0x33u8; 32],
            nullifier_root: [0x44u8; 32],
            total_minted: 1_000,
            total_burned: 0,
            circulating_supply: 1_000,
            timestamp_secs: 1,
        };
        let mut hdr_b = hdr_a.clone();
        hdr_b.state_root = [0x99u8; 32];

        let msg_a = hdr_a.vote_sign_bytes(VotePhase::Commit);
        let msg_b = hdr_b.vote_sign_bytes(VotePhase::Commit);

        // Validators 0 and 1 (2 of 3 = 66.7% > f) equivocate with real WOTS+ Merkle signatures!
        let proof0 = EquivocationProof {
            validator_id: 0,
            height: 1,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            header_a: hdr_a.clone(),
            sig_a: WotsConsensusAuthVerifier::sign_vote_wots(&mut ks0, 0, chain_id, &msg_a).unwrap(),
            header_b: hdr_b.clone(),
            sig_b: WotsConsensusAuthVerifier::sign_vote_wots(&mut ks0, 0, chain_id, &msg_b).unwrap(),
        };
        // H-10 regression: full WOTS+ EquivocationProof (> 5 KB) now fits inside UniversalFraudCert!
        let wots_cert = UniversalFraudCert::from_verified_equivocation(0, &proof0, &reg)
            .expect("H-10: full WOTS+ equivocation cert must fit <= 16 KiB wire cap");
        assert!(wots_cert.verify(&reg).is_ok());
        let proof1 = EquivocationProof {
            validator_id: 1,
            height: 1,
            view_a: 0,
            view_b: 0,
            phase: VotePhase::Commit,
            phase_b: None,
            header_a: hdr_a,
            sig_a: WotsConsensusAuthVerifier::sign_vote_wots(&mut ks1, 1, chain_id, &msg_a).unwrap(),
            header_b: hdr_b,
            sig_b: WotsConsensusAuthVerifier::sign_vote_wots(&mut ks1, 1, chain_id, &msg_b).unwrap(),
        };

        let mut lc = LightClient::new(3).unwrap();
        let act0 = lc.apply_fraud_proof(FraudProof::Equivocation(proof0), &reg).unwrap();
        assert!(matches!(act0, FraudAction::SlashAndSafetyFreeze { .. }));
        assert!(lc.freeze_status().frozen);
        let act1 = lc.apply_fraud_proof(FraudProof::Equivocation(proof1), &reg).unwrap();
        assert!(matches!(act1, FraudAction::SlashAndSafetyFreeze { .. }));
        assert_eq!(lc.freeze_status().slashed_equivocators.len(), 2);

        let _ = fs::remove_dir_all(&d0);
        let _ = fs::remove_dir_all(&d1);
        let _ = fs::remove_dir_all(&d2);
    }

    #[test]
    fn test_c28_regression_session_lane_to_cap_domain_bitmask_exact_mapping() {
        let make_hdr = |lane: SessionLane| {
            OtsSessionHeader::new(
                1,
                0,
                1,
                10,
                1_000,
                100,
                lane,
                VernamAddress::from_bytes([0x11; 32]),
                [0x22; 32],
            )
            .unwrap()
        };
        assert_eq!(
            AgentSessionHeader::from(&make_hdr(SessionLane::Express)).allowed_lane,
            CAP_DOMAIN_EXPRESS
        );
        assert_eq!(
            AgentSessionHeader::from(&make_hdr(SessionLane::Shielded)).allowed_lane,
            CAP_DOMAIN_SHIELDED
        );
        // Must be 0x04 (STREAM_CHANNEL), NEVER 0x03 (EXPRESS | SHIELDED)!
        assert_eq!(
            AgentSessionHeader::from(&make_hdr(SessionLane::ItStreamChannel)).allowed_lane,
            CAP_DOMAIN_STREAM_CHANNEL
        );
        // Must be 0x10 (AGI_PROGRAM), NEVER 0x04 (STREAM_CHANNEL)!
        assert_eq!(
            AgentSessionHeader::from(&make_hdr(SessionLane::AgentCapability)).allowed_lane,
            CAP_DOMAIN_AGI_PROGRAM
        );
        // Must be disjoint 0x20 (SHARD_TELEPORT), NEVER 0x05 (EXPRESS | STREAM_CHANNEL)!
        let tp_lane = AgentSessionHeader::from(&make_hdr(SessionLane::ShardTeleport)).allowed_lane;
        assert_eq!(tp_lane, CAP_DOMAIN_SHARD_TELEPORT);
        assert_eq!(
            tp_lane & (CAP_DOMAIN_EXPRESS | CAP_DOMAIN_SHIELDED | CAP_DOMAIN_STREAM_CHANNEL | CAP_DOMAIN_AGI_PROGRAM),
            0
        );
    }

    #[test]
    fn test_c17_h25_m02_shield_withdraw_stateless_and_non_cooperative_fraud_slashing() {
        use crate::agent_capability::{CapabilityBreachKind, CapabilityBreachProof};
        use crate::glass_break::UniversalFraudVerifyContext;
        use crate::ots_sig::UnsignedTx;
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry};
        use crate::spdz_mpc::CheaterReason;
        use crate::state_validity::{
            BlockValidityHeader, FraudProofKind, MerkleWitness, SupplySnapshot,
            encode_verifiable_spdz_bdoz_blame_transcript, shield_withdraw_auth_sign_bytes,
        };

        // 1. C-17: Valid VSW2 ShieldWithdraw tx with unconfigured shield_withdraw_committee MUST
        //    return UnverifiableStatelessly (NEVER InvalidSignature -> NEVER false fraud!).
        let chain_id = Network::Mainnet.chain_id();
        let d_c17 = temp_dir("c17_sw");
        let mut ks_user = OtsKeystoreWal::create_from_seed_with_kdf(
            &d_c17,
            OtsSecretSeed::from_master_seed(&[0x51; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let user_addr = ks_user.address();
        let recip_addr = VernamAddress::from_bytes([0x66; 32]);
        let mut unsigned_w = UnsignedTx::shielded(
            Network::Mainnet,
            user_addr,
            *recip_addr.as_bytes(),
            10,
            0,
            500,
        );
        unsigned_w.recipient = recip_addr;
        unsigned_w.amount = 500;
        let signed_w = ks_user.sign_tx_crash_safe(&unsigned_w, None).unwrap();
        let _ = fs::remove_dir_all(&d_c17);
        let mut auth_reg = ValidatorAuthRegistry::new();
        let mut val_keys = Vec::new();
        for vid in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 1) as u8; 32], 4);
            auth_reg.register_public_key(k.public_key());
            val_keys.push(k);
        }
        let w_msg = shield_withdraw_auth_sign_bytes(
            chain_id,
            0,
            0,
            1,
            user_addr.as_bytes(),
            recip_addr.as_bytes(),
            500,
            10,
            0,
        );
        let quorum_sigs: Vec<_> = (0..3usize).map(|i| val_keys[i].sign_message(&w_msg)).collect();
        let vsw2_payload = encode_shield_withdraw_auth_payload(&signed_w, &quorum_sigs);
        let vtx_w = ValidatedTx {
            kind: TxKind::ShieldWithdraw,
            sender_addr: *user_addr.as_bytes(),
            recipient_addr: *recip_addr.as_bytes(),
            amount: 500,
            fee_burn: 10,
            ots_leaf_index: 0,
            auth_payload: vsw2_payload,
        };
        let pub_v = UnifiedTxAuthVerifier::public_ots(chain_id, 1);
        assert_eq!(
            StateTxAuthVerifier::verify_shield_withdraw_auth(&pub_v, &vtx_w, 1),
            Err(TxAuthError::UnverifiableStatelessly),
            "C-17: unconfigured shield_withdraw_committee MUST return UnverifiableStatelessly"
        );
        // Verify verify_state_fraud_proof refuses to falsely slash this honest ShieldWithdraw block!
        let prev_vhdr = BlockValidityHeader {
            height: 0,
            epoch: 0,
            prev_block_hash: [0u8; 32],
            state_root: [0x11; 32],
            tx_root: [0x22; 32],
            nullifier_root: [0x33; 32],
            supply: SupplySnapshot {
                total_minted: 1_000,
                circulating_supply: 1_000,
                total_burned: 0,
                total_bonded: 0,
                liquid_supply: 1_000,
                shielded_pool_locked: 1_000,
                express_balances_sum: 0,
                minted_in_current_epoch: 0,
            },
        };
        let tx_leaf = vtx_w.leaf_hash::<Sha3StateHash256>();
        let tx_root = crate::state_validity::compute_merkle_root::<Sha3StateHash256>(&[tx_leaf]);
        let bad_vhdr = BlockValidityHeader {
            height: 1,
            epoch: 0,
            prev_block_hash: prev_vhdr.header_hash::<Sha3StateHash256>(),
            state_root: [0x11; 32],
            tx_root,
            nullifier_root: [0x33; 32],
            supply: prev_vhdr.supply,
        };
        let false_sfp = StateFraudProof {
            offending_height: 1,
            offending_block_hash: bad_vhdr.header_hash::<Sha3StateHash256>(),
            prev_header: prev_vhdr.clone(),
            bad_header: bad_vhdr,
            kind: FraudProofKind::InvalidSignature,
            tx_index: 0,
            tx: Some(vtx_w.clone()),
            tx_witness: Some(MerkleWitness {
                leaf_index: 0,
                leaf_hash: tx_leaf,
                siblings: Vec::new(),
            }),
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        assert!(
            verify_state_fraud_proof::<Sha3StateHash256, _>(&false_sfp, &pub_v).is_err(),
            "C-17: honest ShieldWithdraw block must NEVER verify as InvalidSignature fraud statelessly"
        );

        // 2. H-25: StateFraud UniversalFraudCert verifies with ORIGINAL BFT VotePhase::Commit sigs!
        let mut inflated_sup = prev_vhdr.supply;
        inflated_sup.total_minted += 100_000_000_000;
        inflated_sup.circulating_supply += 100_000_000_000;
        inflated_sup.liquid_supply += 100_000_000_000;
        inflated_sup.express_balances_sum += 100_000_000_000;
        let bad_inf_vhdr = BlockValidityHeader {
            height: 1,
            epoch: 0,
            prev_block_hash: prev_vhdr.header_hash::<Sha3StateHash256>(),
            state_root: [0x11; 32],
            tx_root: [0x22; 32],
            nullifier_root: [0x33; 32],
            supply: inflated_sup,
        };
        let sfp_inf = StateFraudProof {
            offending_height: 1,
            offending_block_hash: bad_inf_vhdr.header_hash::<Sha3StateHash256>(),
            prev_header: prev_vhdr.clone(),
            bad_header: bad_inf_vhdr.clone(),
            kind: FraudProofKind::SupplyInflation,
            tx_index: 0,
            tx: None,
            tx_witness: None,
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        let committee: BTreeSet<ValidatorId> = (0..4u64).collect();
        let parent_bft_hdr = BlockHeader {
            shard_id: 0,
            height: 0,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: [0u8; 32],
            tx_root: prev_vhdr.tx_root,
            state_root: prev_vhdr.consensus_state_root(),
            validator_set_root: [0x44; 32],
            nullifier_root: prev_vhdr.nullifier_root,
            total_minted: prev_vhdr.supply.total_minted,
            total_burned: prev_vhdr.supply.total_burned,
            circulating_supply: prev_vhdr.supply.circulating_supply,
            timestamp_secs: 1_700_000_000,
        };
        let off_hdr = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: parent_bft_hdr.header_hash(),
            tx_root: bad_inf_vhdr.tx_root,
            state_root: bad_inf_vhdr.consensus_state_root(),
            validator_set_root: [0x44; 32],
            nullifier_root: bad_inf_vhdr.nullifier_root,
            total_minted: inflated_sup.total_minted,
            total_burned: inflated_sup.total_burned,
            circulating_supply: inflated_sup.circulating_supply,
            timestamp_secs: 1_700_000_001,
        };
        let commit_sig_0 = val_keys[0].sign_message(&off_hdr.vote_sign_bytes(VotePhase::Commit));
        let sf_cert = bridge_state_fraud_to_universal_cert(
            &sfp_inf,
            Some(&parent_bft_hdr),
            &off_hdr,
            VotePhase::Commit,
            chain_id,
            &[commit_sig_0],
            &auth_reg,
            Some(&committee),
        )
        .unwrap();
        let mut known_parents = BTreeMap::new();
        known_parents.insert(parent_bft_hdr.header_hash(), parent_bft_hdr.clone());
        let mut committees_by_epoch = BTreeMap::new();
        committees_by_epoch.insert(0u64, committee.clone());
        let ctx_sf = UniversalFraudVerifyContext {
            chain_id,
            active_committee: Some(&committee),
            committees_by_epoch: Some(&committees_by_epoch),
            known_parent_headers: Some(&known_parents),
            ..Default::default()
        };
        assert!(sf_cert.verify_with_context(&auth_reg, &ctx_sf).is_ok());

        // C-02 & C-09 regression: fabricating sfp.prev_header with inflated total_minted paired with an
        // honest finalized block MUST be rejected IMMEDIATELY inside bridge_state_fraud_to_universal_cert!
        let mut honest_sup = prev_vhdr.supply;
        honest_sup.total_minted += 100;
        honest_sup.circulating_supply += 100;
        honest_sup.liquid_supply += 100;
        honest_sup.express_balances_sum += 100;
        let honest_vhdr = BlockValidityHeader {
            height: 1,
            epoch: 0,
            prev_block_hash: prev_vhdr.header_hash::<Sha3StateHash256>(),
            state_root: [0x11; 32],
            tx_root: [0x22; 32],
            nullifier_root: [0x33; 32],
            supply: honest_sup,
        };
        let honest_bft_hdr = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: parent_bft_hdr.header_hash(),
            tx_root: honest_vhdr.tx_root,
            state_root: honest_vhdr.consensus_state_root(),
            validator_set_root: [0x44; 32],
            nullifier_root: honest_vhdr.nullifier_root,
            total_minted: honest_sup.total_minted,
            total_burned: honest_sup.total_burned,
            circulating_supply: honest_sup.circulating_supply,
            timestamp_secs: 1_700_000_002,
        };
        let honest_sig = val_keys[0].sign_message(&honest_bft_hdr.vote_sign_bytes(VotePhase::Commit));
        // Attack A: tamper unbound SupplySnapshot sub-field (total_bonded = 1) -> MUST fail!
        let mut bad_sub_vhdr = honest_vhdr.clone();
        bad_sub_vhdr.supply.total_bonded = 1;
        let forged_sub_sfp = StateFraudProof {
            offending_height: 1,
            offending_block_hash: bad_sub_vhdr.header_hash::<Sha3StateHash256>(),
            prev_header: prev_vhdr.clone(),
            bad_header: bad_sub_vhdr,
            kind: FraudProofKind::SupplyInflation,
            tx_index: 0,
            tx: None,
            tx_witness: None,
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        assert!(
            bridge_state_fraud_to_universal_cert(
                &forged_sub_sfp,
                Some(&parent_bft_hdr),
                &honest_bft_hdr,
                VotePhase::Commit,
                chain_id,
                std::slice::from_ref(&honest_sig),
                &auth_reg,
                Some(&committee),
            )
            .is_err(),
            "C-02: tampered unbound SupplySnapshot sub-field MUST be rejected"
        );
        // Attack B (C-09): fabricated prev_header with total_minted > honest_bft_hdr.total_minted -> MUST fail at bridge time!
        let mut fake_prev_vhdr = prev_vhdr.clone();
        fake_prev_vhdr.supply.total_minted = honest_sup.total_minted + 1;
        let mut fake_linked_vhdr = honest_vhdr.clone();
        fake_linked_vhdr.prev_block_hash = fake_prev_vhdr.header_hash::<Sha3StateHash256>();
        let forged_prev_sfp = StateFraudProof {
            offending_height: 1,
            offending_block_hash: fake_linked_vhdr.header_hash::<Sha3StateHash256>(),
            prev_header: fake_prev_vhdr,
            bad_header: fake_linked_vhdr,
            kind: FraudProofKind::SupplyInflation,
            tx_index: 0,
            tx: None,
            tx_witness: None,
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        assert!(
            bridge_state_fraud_to_universal_cert(
                &forged_prev_sfp,
                Some(&parent_bft_hdr),
                &honest_bft_hdr,
                VotePhase::Commit,
                chain_id,
                std::slice::from_ref(&honest_sig),
                &auth_reg,
                Some(&committee),
            )
            .is_err(),
            "C-09: fabricated prev_header MUST fail immediately inside bridge_state_fraud_to_universal_cert"
        );
        // Attack C (C-09): passing None parent_header for non-genesis prev_header_hash MUST fail!
        assert!(
            bridge_state_fraud_to_universal_cert(
                &forged_prev_sfp,
                None,
                &honest_bft_hdr,
                VotePhase::Commit,
                chain_id,
                std::slice::from_ref(&honest_sig),
                &auth_reg,
                Some(&committee),
            )
            .is_err(),
            "C-09: unanchored None parent_header MUST fail closed"
        );
        // H-22: VotePhase::Prepare MUST be rejected in bridge_state_fraud_to_universal_cert!
        let prep_sig = val_keys[0].sign_message(&off_hdr.vote_sign_bytes(VotePhase::Prepare));
        assert!(
            bridge_state_fraud_to_universal_cert(
                &sfp_inf,
                Some(&parent_bft_hdr),
                &off_hdr,
                VotePhase::Prepare,
                chain_id,
                &[prep_sig],
                &auth_reg,
                Some(&committee),
            )
            .is_err(),
            "H-22: Prepare phase MUST be rejected for StateFraud"
        );

        // H-08 regression: unauthorized VSW2 ShieldWithdraw (1 bogus committee sig) MUST be
        // provable as InvalidSignature when active_committee is configured, while remaining
        // UnverifiableStatelessly / rejected when unconfigured!
        let bad_vsw2_payload = encode_shield_withdraw_auth_payload(
            &signed_w,
            &[ValidatorVoteSig {
                validator_id: 0,
                ots_sig_bytes: vec![0xFF; 1],
                uss_tag: None,
            }],
        );
        let mut bad_vtx_w = vtx_w.clone();
        bad_vtx_w.auth_payload = bad_vsw2_payload;
        let bad_w_leaf = bad_vtx_w.leaf_hash::<Sha3StateHash256>();
        let bad_w_root = crate::state_validity::compute_merkle_root::<Sha3StateHash256>(&[bad_w_leaf]);
        let bad_w_vhdr = BlockValidityHeader {
            height: 1,
            epoch: 0,
            prev_block_hash: prev_vhdr.header_hash::<Sha3StateHash256>(),
            state_root: [0x11; 32],
            tx_root: bad_w_root,
            nullifier_root: [0x33; 32],
            supply: prev_vhdr.supply,
        };
        let bad_w_sfp = StateFraudProof {
            offending_height: 1,
            offending_block_hash: bad_w_vhdr.header_hash::<Sha3StateHash256>(),
            prev_header: prev_vhdr.clone(),
            bad_header: bad_w_vhdr.clone(),
            kind: FraudProofKind::InvalidSignature,
            tx_index: 0,
            tx: Some(bad_vtx_w),
            tx_witness: Some(MerkleWitness {
                leaf_index: 0,
                leaf_hash: bad_w_leaf,
                siblings: Vec::new(),
            }),
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        let bad_w_bft_hdr = BlockHeader {
            shard_id: 0,
            height: 1,
            epoch: 0,
            view: 0,
            proposer_id: 0,
            prev_header_hash: parent_bft_hdr.header_hash(),
            tx_root: bad_w_vhdr.tx_root,
            state_root: bad_w_vhdr.consensus_state_root(),
            validator_set_root: [0x44; 32],
            nullifier_root: bad_w_vhdr.nullifier_root,
            total_minted: bad_w_vhdr.supply.total_minted,
            total_burned: bad_w_vhdr.supply.total_burned,
            circulating_supply: bad_w_vhdr.supply.circulating_supply,
            timestamp_secs: 1_700_000_003,
        };
        let bad_w_sig = val_keys[0].sign_message(&bad_w_bft_hdr.vote_sign_bytes(VotePhase::Commit));
        // Without committee configured -> fail-safe UnverifiableStatelessly (Err).
        assert!(
            bridge_state_fraud_to_universal_cert(
                &bad_w_sfp,
                Some(&parent_bft_hdr),
                &bad_w_bft_hdr,
                VotePhase::Commit,
                chain_id,
                std::slice::from_ref(&bad_w_sig),
                &auth_reg,
                None,
            )
            .is_err(),
            "H-08: unconfigured committee must stay fail-safe UnverifiableStatelessly"
        );
        // With active_committee configured -> unauthorized VSW2 pool drain IS provable & slashable!
        let bad_w_cert = bridge_state_fraud_to_universal_cert(
            &bad_w_sfp,
            Some(&parent_bft_hdr),
            &bad_w_bft_hdr,
            VotePhase::Commit,
            chain_id,
            std::slice::from_ref(&bad_w_sig),
            &auth_reg,
            Some(&committee),
        )
        .expect("H-08: unauthorized VSW2 ShieldWithdraw MUST be provable when committee configured");
        assert!(
            bad_w_cert.verify_with_context(&auth_reg, &ctx_sf).is_ok(),
            "H-08: GlassBreak verify_with_context must accept unauthorized VSW2 ShieldWithdraw fraud"
        );

        // 3. H-25, C-03, C-08 & R12 H-04: SpdzBlame UniversalFraudCert requires domain-scoped SPB2
        // binding (chain_id, shard_id, epoch), pre-committed scoped BDOZ (k, s), AND culprit's
        // scoped pre-opening SPDZ broadcast sig!
        let ctx_hash = [0xAB; 32];
        let k = 0x12345u128;
        let s = 0x67890u128;
        let victim_vid = 0u64;
        let rho = [0x7Eu8; 16];
        let x_i = 42u128;
        let bad_tag = crate::field::add_mod(crate::field::add_mod(crate::field::mul_mod(k, x_i), s), 1);
        let tb = encode_verifiable_spdz_bdoz_blame_transcript(ctx_hash, victim_vid, rho, k, s, x_i, bad_tag);
        let blame = BlameCertificate::new(9, Some(1), Some(0), CheaterReason::PairwiseItMacMismatch, tb);
        let scoped_msg = crate::state_validity::spdz_blame_culprit_sign_bytes_scoped(
            chain_id,
            0,
            1,
            &ctx_hash,
            9,
            1,
            &blame.transcript_bytes,
        )
        .unwrap();
        let pre_open_sig = val_keys[1].sign_message(&scoped_msg);
        let mut bdoz_commits = crate::state_validity::BdozKeyCommitmentMap::new();
        bdoz_commits.insert(
            (9, victim_vid, 1),
            crate::state_validity::compute_bdoz_key_commitment_scoped(
                chain_id, 0, 1, 9, victim_vid, 1, k, s, &rho,
            ),
        );
        // Without commitment -> MUST fail closed!
        assert!(
            bridge_spdz_blame_to_universal_cert(
                &blame,
                chain_id,
                0,
                1,
                &[0, 1, 2, 3],
                &pre_open_sig,
                &auth_reg,
                None,
            )
            .is_err(),
            "C-03: uncommitted BDOZ blame MUST fail closed"
        );
        let spdz_cert = bridge_spdz_blame_to_universal_cert(
            &blame,
            chain_id,
            0,
            1,
            &[0, 1, 2, 3],
            &pre_open_sig,
            &auth_reg,
            Some(&bdoz_commits),
        )
        .unwrap();
        // Standalone verify without bdoz_key_commitments -> MUST fail closed!
        assert!(spdz_cert.verify(&auth_reg).is_err());
        let ctx_spdz = UniversalFraudVerifyContext {
            chain_id,
            bdoz_key_commitments: Some(&bdoz_commits),
            ..Default::default()
        };
        assert!(spdz_cert.verify_with_context(&auth_reg, &ctx_spdz).is_ok());

        // 4. M-02: Zero-crypto stateless CAPB fabrication MUST be rejected; genuine CAP2 with registered cert passes!
        let fake_cap = CapabilityBreachProof {
            cert_id: [0x99; 32],
            header: AgentSessionHeader {
                chain_id,
                shard_id: 0,
                epoch_start: 1,
                epoch_end: 10,
                max_spend_cap: 100,
                allowed_lane: CAP_DOMAIN_EXPRESS,
                session_key_root: [0x11; 32],
            },
            breach_kind: CapabilityBreachKind::TotalBudgetExceeded,
            attempted_epoch: 2,
            attempted_domain: CAP_DOMAIN_EXPRESS,
            attempted_recipient: [0x22; 32],
            attempted_amount: 999,
            observed_epoch_spent: 0,
            observed_total_spent: 0,
            agent_leaf_index: 0,
            request_digest: [0x33; 32],
            sig_digest: [0x44; 32],
        };
        let raw_stateless_dcbq = encode_dcbq_evidence(&fake_cap.to_compact_fraud_bytes()).unwrap();
        let fake_cap_cert = UniversalFraudCert::new(
            UniversalFraudKind::DelegationCapBreach,
            0,
            2,
            999,
            vec![0],
            fake_cap.cert_id,
            [0x55; 32],
            raw_stateless_dcbq,
        )
        .unwrap();
        assert!(
            fake_cap_cert.verify(&auth_reg).is_err(),
            "M-02: stateless CAPB proof without registered cert/request must be rejected"
        );

        // 5. M-20: Unbound / spoofed owner_vid MUST be rejected in bridge_capability_breach_to_universal_cert
        // and bridge_delegation_breach_to_universal_cert!
        let empty_cap_reg = BTreeMap::new();
        let dummy_sig = OtsSignature {
            version: 2,
            tree_height: 4,
            leaf_index: 0,
            sig_rand: [0u8; 32],
            wots_sig: [[0u8; 32]; 67],
            auth_path: Vec::new(),
        };
        let dummy_req = DelegatedSpendRequest {
            cert_id: fake_cap.cert_id,
            epoch: 2,
            domain_bit: CAP_DOMAIN_EXPRESS,
            recipient: [0x22; 32],
            amount: 999,
            memo_hash: [0u8; 32],
            agent_sig: dummy_sig.clone(),
        };
        let dummy_cert = AgentCapabilityCert {
            cert_id: fake_cap.cert_id,
            header: fake_cap.header.clone(),
            owner_pubkey: OtsPublicKey {
                version: 2,
                tree_height: 4,
                root: [0x11; 32],
                pub_seed: [0x33; 32],
            },
            agent_pubkey: OtsPublicKey {
                version: 2,
                tree_height: 4,
                root: [0x22; 32],
                pub_seed: [0x44; 32],
            },
            max_per_tx: 100,
            max_per_epoch: 100,
            allowed_recipients: Vec::new(),
            revocation_nonce: 0,
            owner_sig: dummy_sig,
        };
        assert!(
            bridge_capability_breach_to_universal_cert(
                &fake_cap,
                &dummy_cert,
                &dummy_req,
                0,
                &empty_cap_reg,
                chain_id,
                2,
            )
            .is_err(),
            "M-20: unregistered capability cert_id / owner_vid must be rejected"
        );
        let mut reg_caps = BTreeMap::new();
        reg_caps.insert(fake_cap.cert_id, (7u64, dummy_cert.clone()));
        assert!(
            bridge_capability_breach_to_universal_cert(
                &fake_cap,
                &dummy_cert,
                &dummy_req,
                0, // spoofed owner_vid != anchored 7
                &reg_caps,
                chain_id,
                2,
            )
            .is_err(),
            "M-20: spoofed owner_vid mismatching registered_cap_certs must be rejected"
        );
    }

    #[test]
    fn test_r9_c02_c03_h15_h17_readonly_uss_audit_expiry_and_spdz_replay() {
        let d = temp_dir("r9_c03_h17");
        let chain_id = Network::Mainnet.chain_id();
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            &d,
            OtsSecretSeed::from_master_seed(&[0x55u8; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let params = UssParams::full_dishonest_majority(4).unwrap();
        let (mut uss_book, shares) =
            UssWalBook::create_offline(d.join("uss.bin"), params, 2).unwrap();
        let mut v_store = UssVerifierKeyStore::new(4).unwrap();
        for s in &shares[3] {
            v_store.install_share(*ks.address().as_bytes(), s.clone()).unwrap();
        }
        let sender = ks.address();
        let alice = *sender.as_bytes();
        let bob_addr = VernamAddress::from_bytes([0x22u8; 32]);
        let mut verifier = UnifiedTxAuthVerifier::with_uss_store(chain_id, 5, v_store);

        let mut engine = DeterministicStateEngine::<Sha3StateHash256>::genesis();
        let mint = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: alice,
            amount: crate::state_validity::epoch_reward(1),
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        let hdr1 = engine
            .apply_block_verified_at_epoch(1, &[mint], &verifier)
            .unwrap();

        // Create a valid HybridDual (USS + OTS) tx expiring at height 10.
        let unsigned = UnsignedTx::express(Network::Mainnet, sender, bob_addr, 500, 0, 0, 10);
        let signed = ks
            .sign_hybrid_tx_crash_safe(&unsigned, &mut uss_book, None)
            .unwrap();
        let vtx = signed_tx_to_validated_tx(&signed).unwrap();

        // C-03 Part 1: Read-only audit_proposed_block MUST NOT burn USS slot 0!
        let mut bad_root = hdr1.state_root;
        bad_root[0] ^= 0xFF;
        let mut e2_sup = hdr1.supply;
        e2_sup.minted_in_current_epoch = 0;
        let proposed_bad_root = crate::state_validity::BlockValidityHeader {
            height: 2,
            epoch: 2,
            prev_block_hash: hdr1.header_hash::<Sha3StateHash256>(),
            state_root: bad_root,
            tx_root: crate::state_validity::compute_merkle_root::<Sha3StateHash256>(&[
                vtx.leaf_hash::<Sha3StateHash256>(),
            ]),
            nullifier_root: hdr1.nullifier_root,
            supply: e2_sup,
        };
        let audit_fp = engine
            .audit_proposed_block(&proposed_bad_root, &[vtx.clone()], &verifier)
            .unwrap_err();
        assert_eq!(audit_fp.kind, FraudProofKind::InvalidStateRoot);

        // Because audit_proposed_block was strictly read-only, committing the EXACT same USS tx now SUCCEEDS!
        let hdr2 = engine
            .apply_block_verified_at_epoch(2, &[vtx.clone()], &verifier)
            .expect("C-03: read-only audit MUST NOT burn one-time USS verifier share");

        // Now slot 0 IS burned locally, AND we advance verifier.current_height past expiry_height (100 > 10).
        // A malicious challenger claiming InvalidSignature on honest hdr2 MUST be REJECTED!
        verifier.current_height = 100;
        let tx_leaves = vec![vtx.leaf_hash::<Sha3StateHash256>()];
        let tx_w = crate::state_validity::build_merkle_witness::<Sha3StateHash256>(&tx_leaves, 0).unwrap();
        let false_uss_fp = crate::state_validity::StateFraudProof {
            offending_height: hdr2.height,
            offending_block_hash: hdr2.header_hash::<Sha3StateHash256>(),
            prev_header: hdr1.clone(),
            bad_header: hdr2.clone(),
            kind: FraudProofKind::InvalidSignature,
            tx_index: 0,
            tx: Some(vtx.clone()),
            tx_witness: Some(tx_w.clone()),
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        assert!(
            verify_state_fraud_proof::<Sha3StateHash256, _>(&false_uss_fp, &verifier).is_err(),
            "C-03: burned local USS slot + advanced current_height MUST NOT false-slash honest block"
        );

        // C-03 Part 2: Pure public OTS tx valid at height 2 (expiry=10) audited later when
        // live current_height=100 MUST NOT false-slash; genuinely expired tx at height 11 MUST verify!
        let ots_unsigned = UnsignedTx::express(Network::Mainnet, sender, bob_addr, 100, 0, 1, 10);
        let ots_signed = ks.sign_tx_crash_safe(&ots_unsigned, None).unwrap();
        let ots_vtx = signed_tx_to_validated_tx(&ots_signed).unwrap();
        let ots_leaves = vec![ots_vtx.leaf_hash::<Sha3StateHash256>()];
        let ots_w = crate::state_validity::build_merkle_witness::<Sha3StateHash256>(&ots_leaves, 0).unwrap();
        let hdr3_valid = crate::state_validity::BlockValidityHeader {
            height: 3,
            epoch: 2,
            prev_block_hash: hdr2.header_hash::<Sha3StateHash256>(),
            state_root: hdr2.state_root,
            tx_root: crate::state_validity::compute_merkle_root::<Sha3StateHash256>(&ots_leaves),
            nullifier_root: hdr2.nullifier_root,
            supply: hdr2.supply,
        };
        let false_expiry_fp = crate::state_validity::StateFraudProof {
            offending_height: 3,
            offending_block_hash: hdr3_valid.header_hash::<Sha3StateHash256>(),
            prev_header: hdr2.clone(),
            bad_header: hdr3_valid,
            kind: FraudProofKind::InvalidSignature,
            tx_index: 0,
            tx: Some(ots_vtx.clone()),
            tx_witness: Some(ots_w.clone()),
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        let late_pub = UnifiedTxAuthVerifier::public_ots(chain_id, 100);
        assert!(
            verify_state_fraud_proof::<Sha3StateHash256, _>(&false_expiry_fp, &late_pub).is_err(),
            "C-03: OTS tx valid at bad_header.height=3 (expiry=10) MUST NOT false-slash when live current_height=100"
        );

        let mut prev_h10 = hdr2.clone();
        prev_h10.height = 10;
        let hdr11_expired = crate::state_validity::BlockValidityHeader {
            height: 11,
            epoch: 2,
            prev_block_hash: prev_h10.header_hash::<Sha3StateHash256>(),
            state_root: hdr2.state_root,
            tx_root: crate::state_validity::compute_merkle_root::<Sha3StateHash256>(&ots_leaves),
            nullifier_root: hdr2.nullifier_root,
            supply: hdr2.supply,
        };
        let true_expiry_fp = crate::state_validity::StateFraudProof {
            offending_height: 11,
            offending_block_hash: hdr11_expired.header_hash::<Sha3StateHash256>(),
            prev_header: prev_h10,
            bad_header: hdr11_expired,
            kind: FraudProofKind::InvalidSignature,
            tx_index: 0,
            tx: Some(ots_vtx),
            tx_witness: Some(ots_w),
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        let early_pub = UnifiedTxAuthVerifier::public_ots(chain_id, 1);
        verify_state_fraud_proof::<Sha3StateHash256, _>(&true_expiry_fp, &early_pub)
            .expect("C-03: genuinely expired tx at bad_header.height=11 MUST verify as fraud");

        // H-17: SPDZ Glass-Break handover replay MUST be rejected!
        let mut auth_reg = crate::safety_finality::ValidatorAuthRegistry::new();
        let mut val_keys = Vec::new();
        for vid in 1..=8u64 {
            let k = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(
                vid,
                [(vid + 60) as u8; 32],
                5,
            );
            auth_reg.register_public_key(k.public_key());
            val_keys.push(k);
        }
        let mut ratchet = EpochRatchetEngine::new(5);
        let old_cfg = crate::spdz_mpc::SpdzCommitteeConfig::default_for_parties(4).unwrap();
        let old_spdz = SpdzProtocolEngine::new(old_cfg).unwrap();
        let slots = vec![
            EpochRatchetEngine::deal_epoch_bound_slot(5, &old_spdz, 42).unwrap(),
        ];
        let commit_scheme = crate::spdz_mpc::ItCwCommitmentScheme::new_random();
        let cp = crate::safety_finality::SubjectiveCheckpoint {
            height: 10,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };
        let mut tok = crate::tokenomics::TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * crate::tokenomics::VERN_PER_VRNM).unwrap();
        for vid in 1..=8u64 {
            tok.register_validator(vid, crate::tokenomics::DEFAULT_REQUIRED_BOND).unwrap();
        }
        let mut gb = GlassBreakCoordinator::new(
            0,
            5,
            vec![1, 2, 3, 4],
            cp,
            crate::dynamic_quorum::QuorumDiversityPolicy::default(),
        )
        .unwrap();
        // Prove > f = 1 equivocators (1 and 2) to freeze shard and activate real Glass-Break!
        let h_a = BlockHeader {
            shard_id: 0,
            height: 11,
            epoch: 5,
            view: 0,
            proposer_id: 1,
            prev_header_hash: [0x11; 32],
            tx_root: [0xA1; 32],
            state_root: [0xA2; 32],
            validator_set_root: [0x33; 32],
            nullifier_root: [0xA3; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 100,
        };
        let h_b = BlockHeader {
            tx_root: [0xB1; 32],
            ..h_a.clone()
        };
        for &evil in &[1u64, 2u64] {
            let eq = EquivocationProof {
                validator_id: evil,
                height: 11,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: val_keys[(evil - 1) as usize].sign_message(&h_a.vote_sign_bytes(VotePhase::Commit)),
                header_a: h_a.clone(),
                sig_b: val_keys[(evil - 1) as usize].sign_message(&h_b.vote_sign_bytes(VotePhase::Commit)),
                header_b: h_b.clone(),
            };
            let cert = UniversalFraudCert::from_verified_equivocation(0, &eq, &auth_reg).unwrap();
            gb.ingest_fraud_cert(cert, &auth_reg, &mut tok).unwrap();
        }
        assert!(gb.is_frozen());
        let candidates: Vec<_> = (3..=8u64)
            .map(|vid| crate::glass_break::RecoveryCandidate {
                validator_id: vid,
                diversity: crate::dynamic_quorum::QuorumDiversityProfile {
                    os_family: (vid % 4) as u8,
                    cpu_isa: (vid % 4) as u8,
                    compiler_lineage: (vid % 4) as u8,
                    asn: 64500 + vid as u32,
                    geo_cell_id: vid as u16,
                },
                verified_pop_epochs: 4,
                was_honest_core_survivor: vid <= 4,
            })
            .collect();
        let plan = gb.propose_reconstitution(&candidates, 4).unwrap();
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for &vid in &plan.reconstituted_committee {
            rec_hdr
                .signatures
                .push(val_keys[(vid - 1) as usize].sign_message(&rmsg));
        }
        let activated = gb.activate_recovery(rec_hdr, &auth_reg).unwrap();
        handover_spdz_for_glass_break_plan(
            &gb,
            &mut ratchet,
            &plan,
            &activated,
            &auth_reg,
            100,
            &old_spdz,
            &slots,
            &commit_scheme,
        )
        .expect("H-17 & R12 C-03: initial fraud-anchored SPDZ Glass-Break handover must succeed");
        // Replaying the exact same (plan, activated) MUST fail (ratchet is now at epoch 6 != 5)!
        assert!(
            handover_spdz_for_glass_break_plan(
                &gb,
                &mut ratchet,
                &plan,
                &activated,
                &auth_reg,
                100,
                &old_spdz,
                &slots,
                &commit_scheme,
            )
            .is_err(),
            "H-17: replaying SPDZ Glass-Break handover MUST be rejected"
        );
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn test_c11_m07_shard_delta_v4_domain_and_self_authenticated_channel_dispute() {
        // 1. C-11: Real production `ShardCheckpointHeader::signing_bytes()` (`VRNM_SHARD_CHECKPOINT_V4`)
        // signatures MUST bridge via `bridge_shard_delta_fraud_to_universal_cert` AND verify in
        // `UniversalFraudCert::verify`!
        let mut auth = crate::safety_finality::ValidatorAuthRegistry::new();
        let k0 = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(0, [0x41; 32], 4);
        let k1 = crate::safety_finality::HashOtsValidatorKey::from_seed_with_height(1, [0x42; 32], 4);
        auth.register_public_key(k0.public_key());
        auth.register_public_key(k1.public_key());

        let bad_deltas = vec![
            crate::shard_fraud_proof::AccountNetDelta {
                account_id: 1,
                net_delta: 500,
            },
            crate::shard_fraud_proof::AccountNetDelta {
                account_id: 2,
                net_delta: -400, // +100 supply inflation!
            },
        ];
        let bad_digest =
            crate::shard_fraud_proof::HomomorphicDeltaNetter::compute_deltas_digest(&bad_deltas);
        let bad_state_root =
            crate::shard_fraud_proof::HomomorphicDeltaNetter::compute_state_commit(
                &[0u8; 32],
                &bad_digest,
            );
        let bad_hdr = crate::shard_fraud_proof::ShardCheckpointHeader {
            shard_id: 3,
            flags: 1,
            tx_count: 2,
            epoch: 9,
            net_delta_count: 2,
            da_k: 8,
            da_n: 12,
            prev_root: [0u8; 32],
            new_root: bad_state_root,
            delta_cw_digest: bad_digest,
            rlc_proof_tag: [0u8; 16],
            da_root: [0u8; 32],
            supply_zero_tag: [0u8; 8],
        };
        let derived_gamma = crate::shard_fraud_proof::derive_shard_rlc_gamma(&bad_hdr);
        let prod_sign_msg = bad_hdr.signing_bytes();
        let sigs = vec![
            k0.sign_message(&prod_sign_msg),
            k1.sign_message(&prod_sign_msg),
        ];
        let sdfp = ShardDeltaFraudProof {
            bad_header: bad_hdr,
            claimed_supply_sum_mod_p: 100,
            sample_deltas: bad_deltas,
            merkle_sum_proof: None,
        };
        let cert = bridge_shard_delta_fraud_to_universal_cert(&sdfp, derived_gamma, &sigs, &auth)
            .expect("C-11: real VRNM_SHARD_CHECKPOINT_V4 shard signatures must bridge");
        cert.verify(&auth)
            .expect("C-11: bridged ShardDeltaFraud cert must verify cleanly");

        // 2. M-07: Real `ItStreamChannel` unilateral-close dispute from a non-validator payer
        // (ZERO consensus validator key!) MUST bridge and verify with `ChannelAnchorRecord`!
        let ots_hdr = OtsSessionHeader::new(
            1,
            3,
            1,
            50,
            1_000_000,
            10_000,
            SessionLane::ItStreamChannel,
            crate::address::VernamAddress::from_bytes([0x10u8; 32]),
            [0x20u8; 32],
        )
        .unwrap();
        let agent_hdr: AgentSessionHeader = (&ots_hdr).into();
        let mut ch = crate::it_stream_channel::ItStreamChannel::open(
            777,
            agent_hdr,
            5,
            [0x20u8; 32],
            [0x10u8; 32],
            500_000,
            100_000,
            64,
        )
        .unwrap();
        let t1 = ch.emit_tick(5, 1, 100).unwrap();
        ch.accept_tick(5, t1).unwrap();
        let t2 = ch.emit_tick(5, 2, 600).unwrap();
        ch.accept_tick(5, t2).unwrap();
        let stale_claim = ch.initiate_unilateral_close(5, t1, 1).unwrap();
        let (disp, _) = ch.contest_stale_close(stale_claim).unwrap();
        let anchor = ChannelAnchorRecord {
            channel_id: disp.channel_id,
            expected_r: disp.revealed_r,
            payer_hash_anchor: disp.payer_hash_anchor,
            counterparty_id: 9999, // NOT registered in consensus ValidatorAuthRegistry!
        };
        let ch_cert = bridge_channel_dispute_self_authenticated(&disp, &anchor, 0, 5)
            .expect("M-07: real ItStreamChannel dispute must bridge without validator sig");
        let mut anchors = BTreeMap::new();
        anchors.insert(anchor.channel_id, anchor);
        let ctx = crate::glass_break::UniversalFraudVerifyContext {
            chain_id: 1,
            channel_anchors: Some(&anchors),
            ..Default::default()
        };
        ch_cert
            .verify_with_context(&auth, &ctx)
            .expect("M-07: self-authenticated ChannelDispute cert must verify for non-validator payer");
    }

    #[test]
    fn test_r12_c03_h02_h03_h04_m08_spdz_handover_and_wots_it_regressions() {
        use crate::safety_finality::{HashOtsValidatorKey, SubjectiveCheckpoint, ValidatorAuthRegistry};

        let tmp = temp_dir("r12_c03_m08");
        let mut wots_auth = WotsConsensusAuthVerifier::new(1);
        wots_auth.require_hybrid_dual = true;
        let mut wals = BTreeMap::new();
        for vid in 1..=8u64 {
            let d = tmp.join(format!("v{vid}"));
            let mut seed = [0u8; 32];
            seed[0] = (vid + 70) as u8;
            let wal = OtsKeystoreWal::create_from_seed_with_kdf(
                &d,
                OtsSecretSeed::from_master_seed(&seed),
                Network::Mainnet,
                4,
                None,
                0,
            )
            .unwrap();
            wots_auth.register_validator(vid, wal.public_key().clone());
            wals.insert(vid, wal);
        }

        let cp = SubjectiveCheckpoint {
            height: 10,
            header_hash: [0x11; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
        };
        let mut tok = crate::tokenomics::TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * crate::tokenomics::VERN_PER_VRNM)
            .unwrap();
        for vid in 1..=8u64 {
            tok.register_validator(vid, crate::tokenomics::DEFAULT_REQUIRED_BOND)
                .unwrap();
        }
        let mut gb = GlassBreakCoordinator::new(
            0,
            5,
            vec![1, 2, 3, 4],
            cp.clone(),
            crate::dynamic_quorum::QuorumDiversityPolicy::default(),
        )
        .unwrap();

        let commit_scheme = crate::spdz_mpc::ItCwCommitmentScheme::new_random();
        let old_spdz = SpdzProtocolEngine::new(
            crate::spdz_mpc::SpdzCommitteeConfig::default_for_parties(4).unwrap(),
        )
        .unwrap();
        let slots = vec![EpochRatchetEngine::deal_epoch_bound_slot(5, &old_spdz, 12_345).unwrap()];

        // R12 C-03 Attack: 3-of-4 rogue registered validators fabricate a self-consistent
        // RecoveryCommitteePlan + RecoveryGenesisHeader while GlassBreakCoordinator is STILL Normal!
        let rogue_plan = RecoveryCommitteePlan {
            shard_id: 0,
            compromised_epoch: 5,
            recovery_epoch: 6,
            last_safe_checkpoint: cp.clone(),
            slashed_offenders: vec![1, 2],
            reconstituted_committee: vec![5, 6, 7, 8],
            recovery_seed: [0x99; 32],
            fraud_bundle_root: [0xAA; 32],
        };
        let mut rogue_hdr = rogue_plan.build_genesis_header();
        let rogue_msg = rogue_hdr.sign_bytes();
        for vid in 5..=7u64 {
            rogue_hdr.signatures.push(
                WotsConsensusAuthVerifier::sign_vote_wots(wals.get_mut(&vid).unwrap(), vid, 1, &rogue_msg)
                    .unwrap(),
            );
        }
        let mut rogue_ratchet = EpochRatchetEngine::new(5);
        assert!(
            handover_spdz_for_glass_break_plan(
                &gb,
                &mut rogue_ratchet,
                &rogue_plan,
                &rogue_hdr,
                &wots_auth,
                200,
                &old_spdz,
                &slots,
                &commit_scheme,
            )
            .is_err(),
            "R12 C-03: unactivated Normal GlassBreakCoordinator MUST reject fabricated SPDZ handover"
        );
        assert_eq!(rogue_ratchet.current_epoch(), 5);

        // Now perform genuine fraud-backed Glass-Break recovery on shard 0.
        let h_a = BlockHeader {
            shard_id: 0,
            height: 11,
            epoch: 5,
            view: 0,
            proposer_id: 1,
            prev_header_hash: [0x11; 32],
            tx_root: [0xA1; 32],
            state_root: [0x22; 32],
            validator_set_root: [0x33; 32],
            nullifier_root: [0x44; 32],
            total_minted: 0,
            total_burned: 0,
            circulating_supply: 0,
            timestamp_secs: 100,
        };
        let mut h_b = h_a.clone();
        h_b.tx_root = [0xB1; 32];
        for &evil in &[1u64, 2] {
            let wal = wals.get_mut(&evil).unwrap();
            let sig_a = WotsConsensusAuthVerifier::sign_vote_wots(wal, evil, 1, &h_a.vote_sign_bytes(VotePhase::Commit)).unwrap();
            let sig_b = WotsConsensusAuthVerifier::sign_vote_wots(wal, evil, 1, &h_b.vote_sign_bytes(VotePhase::Commit)).unwrap();
            let eq = EquivocationProof {
                validator_id: evil,
                height: 11,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a,
                header_a: h_a.clone(),
                sig_b,
                header_b: h_b.clone(),
            };
            let cert = UniversalFraudCert::from_verified_equivocation(0, &eq, &wots_auth).unwrap();
            gb.ingest_fraud_cert(cert, &wots_auth, &mut tok).unwrap();
        }
        let candidates: Vec<_> = (3..=8u64)
            .map(|vid| crate::glass_break::RecoveryCandidate {
                validator_id: vid,
                diversity: crate::dynamic_quorum::QuorumDiversityProfile {
                    os_family: (vid % 4) as u8,
                    cpu_isa: (vid % 4) as u8,
                    compiler_lineage: (vid % 4) as u8,
                    asn: 64_700 + vid as u32,
                    geo_cell_id: vid as u16,
                },
                verified_pop_epochs: 3,
                was_honest_core_survivor: vid <= 4,
            })
            .collect();
        let plan = gb.propose_reconstitution(&candidates, 4).unwrap();
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for &vid in &plan.reconstituted_committee {
            rec_hdr.signatures.push(
                WotsConsensusAuthVerifier::sign_vote_wots(wals.get_mut(&vid).unwrap(), vid, 1, &rmsg)
                    .unwrap(),
            );
        }
        // Still Reconstituting -> handover MUST fail!
        assert!(
            handover_spdz_for_glass_break_plan(
                &gb,
                &mut rogue_ratchet,
                &plan,
                &rec_hdr,
                &wots_auth,
                201,
                &old_spdz,
                &slots,
                &commit_scheme,
            )
            .is_err(),
            "R12 C-03: Reconstituting (not yet Recovered) coordinator MUST reject SPDZ handover"
        );
        let activated = gb.activate_recovery(rec_hdr, &wots_auth).unwrap();

        // Wrong old_engine party count MUST be rejected!
        let wrong_spdz = SpdzProtocolEngine::new(
            crate::spdz_mpc::SpdzCommitteeConfig::default_for_parties(5).unwrap(),
        )
        .unwrap();
        let wrong_slots = vec![EpochRatchetEngine::deal_epoch_bound_slot(5, &wrong_spdz, 12_345).unwrap()];
        assert!(
            handover_spdz_for_glass_break_plan(
                &gb,
                &mut rogue_ratchet,
                &plan,
                &activated,
                &wots_auth,
                202,
                &wrong_spdz,
                &wrong_slots,
                &commit_scheme,
            )
            .is_err(),
            "R12 C-03: mismatched old SPDZ committee size MUST be rejected"
        );

        // R12 H-02 + H-03: Cross-partition plan (different non-zero fraud_bundle_root) under
        // Hybrid-Dual WotsConsensusAuthVerifier (ZERO local IT shares) MUST SUCCEED!
        let mut cross_partition_plan = plan.clone();
        cross_partition_plan.fraud_bundle_root[0] ^= 0xFF;
        let handed = handover_spdz_for_glass_break_plan(
            &gb,
            &mut rogue_ratchet,
            &cross_partition_plan,
            &activated,
            &wots_auth,
            203,
            &old_spdz,
            &slots,
            &commit_scheme,
        )
        .expect("R12 C-03/H-02/H-03: fraud-anchored cross-partition Hybrid-Dual SPDZ handover must succeed");
        assert_eq!(handed.receipt.new_num_parties, 4);

        // R12 H-04: Bridge SNOC BlameCertificate via bridge_spdz_blame_to_universal_cert.
        let mut simple_auth = ValidatorAuthRegistry::new();
        let k1 = HashOtsValidatorKey::from_seed_with_height(10, [0x44; 32], 4);
        simple_auth.register_public_key(k1.public_key());
        let ctx_hash = [0x91; 32];
        let snoc_tb = crate::state_validity::encode_verifiable_spdz_noncanon_blame_transcript(
            ctx_hash,
            PRIME_P + 1,
        );
        let snoc_blame = BlameCertificate::new(
            77,
            Some(0),
            Some(1),
            crate::spdz_mpc::CheaterReason::NonCanonicalElement,
            snoc_tb,
        );
        let scoped_msg = crate::state_validity::spdz_blame_culprit_sign_bytes_scoped(
            9, 2, 5, &ctx_hash, 77, 10, &snoc_blame.transcript_bytes,
        )
        .unwrap();
        let snoc_sig = k1.sign_message(&scoped_msg);
        let snoc_cert = bridge_spdz_blame_to_universal_cert(
            &snoc_blame, 9, 2, 5, &[10, 11, 12, 13], &snoc_sig, &simple_auth, None,
        )
        .expect("R12 H-04: SNOC bridging must produce valid SPB2 cert");
        let ok_ctx = crate::glass_break::UniversalFraudVerifyContext {
            chain_id: 9,
            ..Default::default()
        };
        assert!(snoc_cert.verify_with_context(&simple_auth, &ok_ctx).is_ok());

        // R12 M-08: FIFO eviction in WotsConsensusAuthVerifier MUST evict the oldest entry
        // (even if it has a high ValidatorId) rather than starving ValidatorId 1!
        let mut fifo_auth = WotsConsensusAuthVerifier::new(1);
        fifo_auth.require_hybrid_dual = true;
        fifo_auth.register_validator(1, wals[&1].public_key().clone());
        fifo_auth.register_local_it_share(1, 111, 222).unwrap();
        let oldest_key = (999_999u64, [0xAA; 32]);
        let low_id_recent_key = (1u64, [0xBB; 32]);
        {
            let mut g = fifo_auth.it_state.lock().unwrap();
            g.verified_it_msgs.insert(oldest_key, [0x01; 16]);
            g.verified_it_order.push_back(oldest_key);
            for i in 1..(MAX_WOTS_VERIFIED_IT_MSGS - 1) {
                let mut d = [0u8; 32];
                d[..8].copy_from_slice(&(i as u64).to_le_bytes());
                let k = (500u64, d);
                g.verified_it_msgs.insert(k, [0x02; 16]);
                g.verified_it_order.push_back(k);
            }
            // Insert ValidatorId 1 LAST (most recent).
            g.verified_it_msgs.insert(low_id_recent_key, [0x03; 16]);
            g.verified_it_order.push_back(low_id_recent_key);
            assert_eq!(g.verified_it_msgs.len(), MAX_WOTS_VERIFIED_IT_MSGS);
        }
        let fresh_msg = b"r12-m08-fifo-trigger";
        let fresh_sig = WotsConsensusAuthVerifier::sign_vote_hybrid(
            wals.get_mut(&1).unwrap(),
            1,
            1,
            fresh_msg,
            111,
            222,
        )
        .unwrap();
        assert!(fifo_auth.verify_validator_vote(1, fresh_msg, &fresh_sig));
        {
            let g = fifo_auth.it_state.lock().unwrap();
            assert!(
                !g.verified_it_msgs.contains_key(&oldest_key),
                "R12 M-08: oldest cached entry MUST be evicted FIFO"
            );
            assert!(
                g.verified_it_msgs.contains_key(&low_id_recent_key),
                "R12 M-08: recent low ValidatorId entry MUST NOT be starved by BTreeMap key order"
            );
        }
        drop(fifo_auth);
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn test_r14_c04_m03_m04_vsw2_bounds_duplicate_signer_dos_and_wots_key_root() {
        use crate::ots_sig::{OtsSecretSeed, UnsignedTx};
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry};
        use crate::state_validity::{
            MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES, TxAuthVerifier as StateTxVerifier,
            shield_withdraw_auth_sign_bytes,
        };

        let chain_id = Network::Mainnet.chain_id();
        let height = 5u64;
        let tmp = temp_dir("r14_c04_m03");
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            &tmp,
            OtsSecretSeed::from_master_seed(&[0x44; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let sender = ks.address();
        let recipient = VernamAddress::from_bytes([0x77; 32]);
        let mut unsigned = UnsignedTx::shielded(
            Network::Mainnet,
            sender,
            *recipient.as_bytes(),
            10,
            0,
            500,
        );
        unsigned.recipient = recipient;
        unsigned.amount = 500;
        let signed = ks.sign_tx_crash_safe(&unsigned, None).unwrap();
        let user_pk = ks.public_key().clone();
        let _ = fs::remove_dir_all(&tmp);

        let mut auth = ValidatorAuthRegistry::new();
        let mut vkeys = Vec::new();
        let mut committee = BTreeSet::new();
        for vid in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 90) as u8; 32], 4);
            auth.register_public_key(k.public_key());
            vkeys.push(k);
            committee.insert(vid);
        }
        let msg = shield_withdraw_auth_sign_bytes(
            chain_id,
            0,
            0,
            height,
            sender.as_bytes(),
            recipient.as_bytes(),
            500,
            10,
            0,
        );
        let sig0 = vkeys[0].sign_message(&msg);
        let sig1 = vkeys[1].sign_message(&msg);
        let sig2 = vkeys[2].sign_message(&msg);

        // M-03: Duplicate validator_id in VSW2 MUST be rejected by BOTH UnifiedTxAuthVerifier and
        // BorrowedPublicTxAuthVerifier even when quorum distinct signers are also present!
        let dup_payload = encode_shield_withdraw_auth_payload(
            &signed,
            &[sig0.clone(), sig0.clone(), sig1.clone(), sig2.clone()],
        );
        let mut vtx_dup = signed_tx_to_validated_tx(&signed).unwrap();
        vtx_dup.auth_payload = dup_payload;
        let auth_arc: std::sync::Arc<dyn ConsensusAuthVerifier> = std::sync::Arc::new(auth);
        let unified = UnifiedTxAuthVerifier::public_ots(chain_id, height)
            .with_shield_withdraw_committee(committee.clone(), auth_arc.clone());
        let borrowed = BorrowedPublicTxAuthVerifier::new(
            chain_id,
            height,
            Some((&committee, auth_arc.as_ref())),
        );
        assert!(
            unified.verify_shield_withdraw_auth(&vtx_dup, height).is_err(),
            "M-03: UnifiedTxAuthVerifier MUST reject duplicate VSW2 signers"
        );
        assert!(
            borrowed.verify_shield_withdraw_auth(&vtx_dup, height).is_err(),
            "M-03: BorrowedPublicTxAuthVerifier MUST reject duplicate VSW2 signers"
        );

        // M-03: sigs.len() > committee.len() MUST be rejected upfront!
        let sig3 = vkeys[3].sign_message(&msg);
        let mut extra_sig = sig0.clone();
        extra_sig.validator_id = 999;
        let over_payload = encode_shield_withdraw_auth_payload(
            &signed,
            &[sig0.clone(), sig1.clone(), sig2.clone(), sig3, extra_sig],
        );
        let mut vtx_over = signed_tx_to_validated_tx(&signed).unwrap();
        vtx_over.auth_payload = over_payload;
        assert!(
            unified.verify_shield_withdraw_auth(&vtx_over, height).is_err(),
            "M-03: UnifiedTxAuthVerifier MUST reject sigs.len() > committee.len()"
        );
        assert!(
            borrowed.verify_shield_withdraw_auth(&vtx_over, height).is_err(),
            "M-03: BorrowedPublicTxAuthVerifier MUST reject sigs.len() > committee.len()"
        );

        // Clean 3-of-4 VSW2 payload fits well under MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES and succeeds!
        let ok_payload = encode_shield_withdraw_auth_payload(&signed, &[sig0.clone(), sig1, sig2]);
        assert!(ok_payload.len() <= MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES);
        let mut vtx_ok = signed_tx_to_validated_tx(&signed).unwrap();
        vtx_ok.auth_payload = ok_payload;
        unified.verify_shield_withdraw_auth(&vtx_ok, height).unwrap();
        borrowed.verify_shield_withdraw_auth(&vtx_ok, height).unwrap();

        // R15-HIGH-02: VSW3 supports large committees (> MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES up to
        // MAX_SHIELD_WITHDRAW_AUTH_PAYLOAD_BYTES = 512 KiB), while rejecting > 512 KiB and > 256 sigs!
        let mut many_sigs = Vec::new();
        for i in 0..20u64 {
            let mut s = sig0.clone();
            s.validator_id = i;
            many_sigs.push(s);
        }
        let medium_vsw3 = encode_shield_withdraw_auth_payload(&signed, &many_sigs);
        assert!(medium_vsw3.len() > MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES);
        assert!(
            decode_shield_withdraw_auth_payload(&medium_vsw3).is_some(),
            "R15-HIGH-02: VSW3 MUST decode N>=16 committee payloads > 10 KiB without locking shielded_pool"
        );
        let mut oversized_sigs = Vec::new();
        for i in 0..257u64 {
            let mut s = sig0.clone();
            s.validator_id = i;
            oversized_sigs.push(s);
        }
        let giant_vsw3 = encode_shield_withdraw_auth_payload(&signed, &oversized_sigs);
        assert!(
            decode_shield_withdraw_auth_payload(&giant_vsw3).is_none(),
            "C-04/R15-HIGH-02: decode_shield_withdraw_auth_payload MUST reject > 256 sigs / > 512 KiB"
        );

        // M-04: WotsConsensusAuthVerifier::validator_key_root returns exact registered OTS root!
        let mut wots_v = WotsConsensusAuthVerifier::new(chain_id);
        wots_v.register_validator(7, user_pk.clone());
        assert_eq!(wots_v.validator_key_root(7), Some(user_pk.root));
        assert_eq!(wots_v.validator_key_root(8), None);
    }

    #[test]
    fn test_r15_high02_med02_crit03_vsw3_large_committee_compact_fraud_epoch_shard_binding_and_audit() {
        use crate::ots_sig::{OtsSecretSeed, UnsignedTx};
        use crate::safety_finality::{HashOtsValidatorKey, ValidatorAuthRegistry, bft_quorum_size};
        use crate::state_validity::{
            BlockValidityHeader, COMPACT_FRAUD_MAX_BYTES, DeterministicStateEngine, FraudProofKind,
            MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES, TxAuthVerifier as StateTxVerifier, TxKind,
            ValidatedTx, compute_merkle_root, epoch_reward, shield_withdraw_auth_sign_bytes,
            verify_state_fraud_proof,
        };
        use crate::uss_it::{UssParams, UssWalBook};

        let chain_id = Network::Mainnet.chain_id();
        let shard_id = 7u16;
        let epoch = 3u64;
        let height = 3u64;
        let tmp = temp_dir("r15_high02_med02");
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            &tmp,
            OtsSecretSeed::from_master_seed(&[0x61; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let sender = ks.address();
        let recipient = VernamAddress::from_bytes([0x88; 32]);

        // Seed state engine cleanly via genesis -> MintSubsidy (h=1) -> ShieldDeposit (h=2).
        let setup_verifier = UnifiedTxAuthVerifier::public_ots(chain_id, 2).with_shard_id(shard_id);
        let mut engine = DeterministicStateEngine::<Sha3StateHash256>::genesis();
        let mint_tx = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: *sender.as_bytes(),
            amount: epoch_reward(1),
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        engine
            .apply_block_verified_at_epoch(1, &[mint_tx], &setup_verifier)
            .unwrap();
        let mut dep_utx = UnsignedTx::shielded(Network::Mainnet, sender, [0u8; 32], 0, 0, 10);
        dep_utx.recipient = VernamAddress::from_bytes([0u8; 32]);
        dep_utx.amount = 1_000;
        let dep_signed = ks.sign_tx_crash_safe(&dep_utx, None).unwrap();
        let dep_vtx = signed_tx_to_validated_tx(&dep_signed).unwrap();
        assert_eq!(dep_vtx.kind, TxKind::ShieldDeposit);
        engine
            .apply_block_verified_at_epoch(2, &[dep_vtx], &setup_verifier)
            .unwrap();
        assert_eq!(engine.supply().shielded_pool_locked, 1_000);
        let pre_withdraw_engine = engine.clone();

        // User OTS tx for ShieldWithdraw at leaf 1 (amount=500, fee_burn=10, height=3, epoch=3).
        let mut wd_utx = UnsignedTx::shielded(Network::Mainnet, sender, [0x77; 32], 10, 1, 10);
        wd_utx.recipient = recipient;
        wd_utx.amount = 500;
        let signed = ks.sign_tx_crash_safe(&wd_utx, None).unwrap();

        // 1. R15-HIGH-02 (N = 16 ValidatorAuthRegistry -> quorum = 11, payload > 10,240 B!).
        let mut reg16 = ValidatorAuthRegistry::new();
        let mut keys16 = Vec::new();
        let mut comm16 = BTreeSet::new();
        for vid in 0..16u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 10) as u8; 32], 10);
            reg16.register_public_key(k.public_key());
            keys16.push(k);
            comm16.insert(vid);
        }
        let q16 = bft_quorum_size(16);
        assert_eq!(q16, 11);
        let msg = shield_withdraw_auth_sign_bytes(
            chain_id,
            shard_id,
            epoch,
            height,
            sender.as_bytes(),
            recipient.as_bytes(),
            500,
            10,
            1,
        );
        let sigs16: Vec<_> = (0..q16).map(|i| keys16[i].sign_message(&msg)).collect();
        let vsw3_16 = encode_shield_withdraw_auth_payload(&signed, &sigs16);
        assert!(
            vsw3_16.len() > MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES,
            "N=16 VSW3 payload ({}) intentionally exceeds legacy 10,240 B cap",
            vsw3_16.len()
        );
        let mut vtx16 = signed_tx_to_validated_tx(&signed).unwrap();
        vtx16.kind = TxKind::ShieldWithdraw;
        vtx16.auth_payload = vsw3_16.clone();

        let reg16_arc: std::sync::Arc<dyn ConsensusAuthVerifier> = std::sync::Arc::new(reg16);
        let verifier16 = UnifiedTxAuthVerifier::public_ots(chain_id, height)
            .with_shard_id(shard_id)
            .with_shield_withdraw_committee(comm16.clone(), reg16_arc.clone());

        let ok_hdr = engine
            .apply_block_verified_at_epoch(epoch, &[vtx16.clone()], &verifier16)
            .expect("R15-HIGH-02: N=16 ShieldWithdraw MUST succeed without hitting 10,240 B cap!");
        assert_eq!(ok_hdr.supply.shielded_pool_locked, 490);

        // 2. R15-MED-02: Cross-shard (shard_id = 8 != 7) and cross-epoch (epoch = 4 != 3) replay MUST FAIL!
        let wrong_shard_v = UnifiedTxAuthVerifier::public_ots(chain_id, height)
            .with_shard_id(shard_id + 1)
            .with_shield_withdraw_committee(comm16.clone(), reg16_arc.clone());
        assert!(
            wrong_shard_v
                .verify_shield_withdraw_auth_at_epoch(&vtx16, height, epoch)
                .is_err(),
            "R15-MED-02: cross-shard VSW3 replay MUST be rejected!"
        );
        assert!(
            verifier16
                .verify_shield_withdraw_auth_at_epoch(&vtx16, height, epoch + 1)
                .is_err(),
            "R15-MED-02: cross-epoch VSW3 replay MUST be rejected!"
        );

        // 3. R15-HIGH-02: Corrupt 1 committee signature inside N=16 VSW3 (> 10 KB) -> audit_proposed_block
        //    shrinks it to O(log N) Mode 0x01 witness strictly <= COMPACT_FRAUD_MAX_BYTES (15,360 B)
        //    AND stateless verify_state_fraud_proof ACCEPTS it!
        let mut bad_sigs16 = sigs16.clone();
        bad_sigs16[7].ots_sig_bytes[100] ^= 0xFF;
        let bad_vsw3_16 = encode_shield_withdraw_auth_payload(&signed, &bad_sigs16);
        let mut bad_vtx16 = vtx16.clone();
        bad_vtx16.auth_payload = bad_vsw3_16;
        let bad_tx_root =
            compute_merkle_root::<Sha3StateHash256>(&[bad_vtx16.leaf_hash::<Sha3StateHash256>()]);
        let forged_hdr = BlockValidityHeader {
            height,
            epoch,
            prev_block_hash: pre_withdraw_engine.tip_header().header_hash::<Sha3StateHash256>(),
            state_root: [0xAB; 32],
            tx_root: bad_tx_root,
            nullifier_root: [0xCD; 32],
            supply: ok_hdr.supply,
        };
        let fp = pre_withdraw_engine
            .audit_proposed_block(&forged_hdr, &[bad_vtx16], &verifier16)
            .expect_err("corrupted N=16 VSW3 signature MUST produce InvalidSignature fraud proof");
        assert_eq!(fp.kind, FraudProofKind::InvalidSignature);
        let fp_bytes = fp
            .try_to_compact_fraud_bytes()
            .expect("R15-HIGH-02: shrunk VSW3 Mode 0x01 fraud proof MUST fit under COMPACT_FRAUD_MAX_BYTES");
        assert!(
            fp_bytes.len() <= COMPACT_FRAUD_MAX_BYTES,
            "shrunk N=16 VSW3 fraud proof {} B > {}",
            fp_bytes.len(),
            COMPACT_FRAUD_MAX_BYTES
        );
        verify_state_fraud_proof::<Sha3StateHash256, _>(&fp, &verifier16)
            .expect("R15-HIGH-02: shrunk VSW3 Mode 0x01 fraud proof MUST verify statelessly!");

        // 4. R15-CRIT-03: Prepending an AuthTier::ItUss tx at tx[0] MUST NOT blind audit_proposed_block
        //    from catching an InsufficientBalance overdraft at tx[1]!
        let it_tmp = temp_dir("r15_crit03_uss");
        let params = UssParams::full_dishonest_majority(4).unwrap();
        let (mut uss_book, _shares) =
            UssWalBook::create_offline(it_tmp.join("uss.bin"), params, 4).unwrap();
        let it_recip = VernamAddress::from_bytes([0x55; 32]);
        // Burn USS slot 0 so `it_sig.slot_id == 1` does not collide with `dep_vtx` leaf 0!
        let _burn0 = ks
            .sign_hybrid_tx_crash_safe(
                &UnsignedTx::express(Network::Mainnet, sender, it_recip, 1, 0, 2, 10),
                &mut uss_book,
                None,
            )
            .unwrap();
        let it_utx = UnsignedTx::express(Network::Mainnet, sender, it_recip, 50, 0, 3, 10);
        let hybrid_signed = ks
            .sign_hybrid_tx_crash_safe(&it_utx, &mut uss_book, None)
            .unwrap();
        let it_sig = match hybrid_signed.auth {
            TxAuthProof::HybridDual { uss_sig, .. } => uss_sig,
            _ => unreachable!("expected HybridDual"),
        };
        let it_signed = SignedTx {
            tx: it_utx,
            auth: TxAuthProof::ItUss { sig: it_sig },
        };
        let it_vtx = signed_tx_to_validated_tx(&it_signed).unwrap();

        let overdraft_utx =
            UnsignedTx::express(Network::Mainnet, sender, recipient, u64::MAX / 2, 0, 4, 10);
        let overdraft_signed = ks.sign_tx_crash_safe(&overdraft_utx, None).unwrap();
        let overdraft_vtx = signed_tx_to_validated_tx(&overdraft_signed).unwrap();

        let txs_blind = vec![it_vtx, overdraft_vtx];
        let blind_leaves: Vec<[u8; 32]> = txs_blind
            .iter()
            .map(ValidatedTx::leaf_hash::<Sha3StateHash256>)
            .collect();
        let blind_hdr = BlockValidityHeader {
            height: 3,
            epoch: 3,
            prev_block_hash: pre_withdraw_engine.tip_header().header_hash::<Sha3StateHash256>(),
            state_root: [0x99; 32],
            tx_root: compute_merkle_root::<Sha3StateHash256>(&blind_leaves),
            nullifier_root: [0x88; 32],
            supply: pre_withdraw_engine.supply(),
        };
        let pub_watcher = UnifiedTxAuthVerifier::public_ots(chain_id, 3);
        let blind_fp = pre_withdraw_engine
            .audit_proposed_block(&blind_hdr, &txs_blind, &pub_watcher)
            .expect_err("R15-CRIT-03: ItUss at tx[0] MUST NOT blind audit_proposed_block to tx[1] overdraft!");
        assert_eq!(blind_fp.kind, FraudProofKind::InsufficientBalance);
        assert_eq!(blind_fp.tx_index, 1);
        verify_state_fraud_proof::<Sha3StateHash256, _>(&blind_fp, &pub_watcher)
            .expect("R15-CRIT-03: emitted tx[1] InsufficientBalance proof MUST verify statelessly!");

        let _ = fs::remove_dir_all(&tmp);
        let _ = fs::remove_dir_all(&it_tmp);
    }

    #[test]
    fn test_r16_crit01_crit02_high01_non_zero_shard_vsw3_mode_binding_and_multi_epoch_spdz_handover() {
        use crate::dynamic_quorum::QuorumDiversityPolicy;
        use crate::epoch_ratchet::EpochRatchetEngine;
        use crate::glass_break::{
            GlassBreakCoordinator, RecoveryCandidate, UniversalFraudVerifyContext,
        };
        use crate::safety_finality::{
            BlockHeader, FinalityGuard, FraudProof, HashOtsValidatorKey, InvalidStateFraudProof,
            StateViolationKind, SubjectiveCheckpoint, ValidatorAuthRegistry, VotePhase,
        };
        use crate::spdz_mpc::{ItCwCommitmentScheme, SpdzCommitteeConfig, SpdzProtocolEngine};
        use crate::state_validity::{
            FraudProofKind, TxKind, ValidatedTx, compute_merkle_root, epoch_reward,
            shield_withdraw_auth_sign_bytes, verify_state_fraud_proof, vsw3_merkle_root,
        };
        use crate::tokenomics::{TokenomicsEngine, VERN_PER_VRNM};

        let tmp = temp_dir("r16_crit01_02_high01");
        let chain_id = Network::Mainnet.chain_id();
        let shard_id = 7u16; // Non-zero shard for CRIT-01!
        let epoch = 3u64;

        let mut auth = ValidatorAuthRegistry::new();
        let mut val_keys = Vec::new();
        for vid in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid as u8) + 31; 32], 6);
            auth.register_public_key(k.public_key());
            val_keys.push(k);
        }
        let comm_set: BTreeSet<ValidatorId> = [0, 1, 2, 3].into_iter().collect();

        // Prepare a deterministic state engine with a funded shielded pool.
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            &tmp,
            OtsSecretSeed::from_master_seed(&[0x77; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let sender = ks.address();
        let recipient = VernamAddress::from_bytes([0x44; 32]);
        let dep_v = UnifiedTxAuthVerifier::public_ots(chain_id, 2).with_shard_id(shard_id);
        let mut engine = DeterministicStateEngine::<Sha3StateHash256>::genesis();
        let mint_tx = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: *sender.as_bytes(),
            amount: epoch_reward(1),
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        engine
            .apply_block_verified_at_epoch(1, &[mint_tx], &dep_v)
            .unwrap();
        let mut dep_utx = UnsignedTx::shielded(Network::Mainnet, sender, [0u8; 32], 0, 0, 10);
        dep_utx.recipient = VernamAddress::from_bytes([0u8; 32]);
        dep_utx.amount = 50_000;
        let dep_signed = ks.sign_tx_crash_safe(&dep_utx, None).unwrap();
        let dep_vtx = signed_tx_to_validated_tx(&dep_signed).unwrap();
        let h2_prev_val = engine
            .apply_block_verified_at_epoch(2, &[dep_vtx], &dep_v)
            .unwrap();

        let h2_prev_l1 = BlockHeader {
            shard_id,
            height: 2,
            epoch: 2,
            view: 0,
            proposer_id: 0,
            prev_header_hash: [0x12; 32],
            tx_root: h2_prev_val.tx_root,
            state_root: crate::state_validity::bind_state_and_supply_root(
                &h2_prev_val.state_root,
                &h2_prev_val.supply,
            ),
            validator_set_root: [0x11; 32],
            nullifier_root: h2_prev_val.nullifier_root,
            total_minted: h2_prev_val.supply.total_minted,
            total_burned: h2_prev_val.supply.total_burned,
            circulating_supply: h2_prev_val.supply.circulating_supply,
            timestamp_secs: 100,
        };

        // 1. CRIT-01: Honest ShieldWithdraw on non-zero shard_id = 7 MUST NOT be falsely slashed
        //    by bridge_state_fraud_to_universal_cert, FinalityGuard, or GlassBreakCoordinator!
        let mut wd_utx = UnsignedTx::shielded(Network::Mainnet, sender, [0u8; 32], 1, 0, 10);
        wd_utx.recipient = recipient;
        wd_utx.amount = 10_000;
        let wd_signed = ks.sign_tx_crash_safe(&wd_utx, None).unwrap();
        let mut wd_vtx = signed_tx_to_validated_tx(&wd_signed).unwrap();
        let wd_msg_s7 = shield_withdraw_auth_sign_bytes(
            chain_id,
            shard_id,
            epoch,
            3,
            &wd_vtx.sender_addr,
            &wd_vtx.recipient_addr,
            wd_vtx.amount,
            wd_vtx.fee_burn,
            wd_vtx.ots_leaf_index,
        );
        let sigs_s7: Vec<_> = (0..3usize)
            .map(|i| val_keys[i].sign_message(&wd_msg_s7))
            .collect();
        wd_vtx.auth_payload = encode_shield_withdraw_auth_payload(&wd_signed, &sigs_s7);

        let mut engine_honest = engine.clone();
        let mut auth_for_arc = ValidatorAuthRegistry::new();
        for k in &val_keys {
            auth_for_arc.register_public_key(k.public_key());
        }
        let auth_arc: std::sync::Arc<dyn ConsensusAuthVerifier> = std::sync::Arc::new(auth_for_arc);
        let v_s7 = UnifiedTxAuthVerifier::public_ots(chain_id, 3)
            .with_shard_id(shard_id)
            .with_shield_withdraw_committee(comm_set.clone(), auth_arc);
        let h3_val = engine_honest
            .apply_block_verified_at_epoch(epoch, &[wd_vtx.clone()], &v_s7)
            .unwrap();
        let h3_l1 = BlockHeader {
            shard_id,
            height: 3,
            epoch,
            view: 0,
            proposer_id: 1,
            prev_header_hash: h2_prev_l1.header_hash(),
            tx_root: h3_val.tx_root,
            state_root: crate::state_validity::bind_state_and_supply_root(
                &h3_val.state_root,
                &h3_val.supply,
            ),
            validator_set_root: [0x11; 32],
            nullifier_root: h3_val.nullifier_root,
            total_minted: h3_val.supply.total_minted,
            total_burned: h3_val.supply.total_burned,
            circulating_supply: h3_val.supply.circulating_supply,
            timestamp_secs: 200,
        };
        let tx_leaves_h3 = vec![wd_vtx.leaf_hash::<Sha3StateHash256>()];
        let false_sfp = crate::state_validity::StateFraudProof {
            offending_height: 3,
            offending_block_hash: h3_val.header_hash::<Sha3StateHash256>(),
            prev_header: h2_prev_val.clone(),
            bad_header: h3_val.clone(),
            kind: FraudProofKind::InvalidSignature,
            tx_index: 0,
            tx: Some(wd_vtx.clone()),
            tx_witness: crate::state_validity::build_merkle_witness::<Sha3StateHash256>(
                &tx_leaves_h3,
                0,
            ),
            pre_state_balance: None,
            pre_state_witness: None,
            nullifier_witness: None,
            pre_state_accounts: None,
            pre_nullifiers: None,
            block_txs: None,
            blame_cert: None,
            compact_block_txs: None,
            earlier_tx_summary: None,
            earlier_tx_witness: None,
            state_update_witnesses: None,
        };
        let h3_vote_msg = h3_l1.vote_sign_bytes(VotePhase::Commit);
        let h3_commit_sigs: Vec<_> = (0..3usize)
            .map(|i| val_keys[i].sign_message(&h3_vote_msg))
            .collect();
        // (a) bridge_state_fraud_to_universal_cert MUST reject false fraud proof on shard 7!
        assert!(
            bridge_state_fraud_to_universal_cert(
                &false_sfp,
                Some(&h2_prev_l1),
                &h3_l1,
                VotePhase::Commit,
                chain_id,
                &h3_commit_sigs,
                &auth,
                Some(&comm_set),
            )
            .is_err(),
            "R16-CRIT-01: honest ShieldWithdraw on shard_id=7 MUST NOT be falsely slashed by bridge"
        );
        // (b) FinalityGuard (tx_verifier = None) MUST reject false fraud proof on shard 7!
        let mut fg = FinalityGuard::new(4, 3).unwrap();
        fg.set_chain_id(chain_id);
        fg.set_active_committee(comm_set.clone());
        fg.record_epoch_committee(2, comm_set.clone());
        fg.record_epoch_committee(epoch, comm_set.clone());
        fg.pin_checkpoint(SubjectiveCheckpoint {
            height: 2,
            header_hash: h2_prev_l1.header_hash(),
            state_root: h2_prev_l1.state_root,
            validator_set_root: h2_prev_l1.validator_set_root,
        })
        .unwrap();
        let h3_qc = crate::safety_finality::QuorumCertificate {
            height: 3,
            view: 0,
            phase: VotePhase::Commit,
            header_hash: h3_l1.header_hash(),
            signatures: h3_commit_sigs.clone(),
        };
        let false_is_fp = InvalidStateFraudProof {
            parent_header: h2_prev_l1.clone(),
            offending_header: h3_l1.clone(),
            offending_qc: h3_qc,
            violation: StateViolationKind::UnauthorizedSpend,
            details: "CRIT-01 false slash attempt".into(),
            witness_bytes: false_sfp.to_compact_fraud_bytes(),
        };
        assert!(
            fg.submit_fraud_proof(FraudProof::InvalidState(false_is_fp), &auth)
                .is_err(),
            "R16-CRIT-01: FinalityGuard MUST reject false ShieldWithdraw slash on shard_id=7"
        );
        assert!(!fg.is_safety_frozen());

        // (c) Symmetrically, replaying a shard_id=0 ShieldWithdraw on shard_id=7 MUST be caught!
        let wd_msg_s0 = shield_withdraw_auth_sign_bytes(
            chain_id,
            0, // Wrong shard!
            epoch,
            3,
            &wd_vtx.sender_addr,
            &wd_vtx.recipient_addr,
            wd_vtx.amount,
            wd_vtx.fee_burn,
            wd_vtx.ots_leaf_index,
        );
        let sigs_s0: Vec<_> = (0..3usize)
            .map(|i| val_keys[i].sign_message(&wd_msg_s0))
            .collect();
        let mut replay_vtx = wd_vtx.clone();
        replay_vtx.auth_payload = encode_shield_withdraw_auth_payload(&wd_signed, &sigs_s0);
        let replay_leaves = vec![replay_vtx.leaf_hash::<Sha3StateHash256>()];
        let mut replay_val_hdr = h3_val.clone();
        replay_val_hdr.tx_root = compute_merkle_root::<Sha3StateHash256>(&replay_leaves);
        let replay_sfp = engine
            .audit_proposed_block(&replay_val_hdr, &[replay_vtx], &v_s7)
            .expect_err("R16-CRIT-01: cross-shard 0->7 ShieldWithdraw replay MUST emit fraud proof");
        assert_eq!(replay_sfp.kind, FraudProofKind::InvalidSignature);
        let mut replay_l1 = h3_l1.clone();
        replay_l1.tx_root = replay_val_hdr.tx_root;
        let r_msg = replay_l1.vote_sign_bytes(VotePhase::Commit);
        let r_sigs: Vec<_> = (0..3usize)
            .map(|i| val_keys[i].sign_message(&r_msg))
            .collect();
        let replay_cert = bridge_state_fraud_to_universal_cert(
            &replay_sfp,
            Some(&h2_prev_l1),
            &replay_l1,
            VotePhase::Commit,
            chain_id,
            &r_sigs,
            &auth,
            Some(&comm_set),
        )
        .expect("R16-CRIT-01: cross-shard 0->7 ShieldWithdraw replay MUST bridge to slashing cert!");
        let mut committees = BTreeMap::new();
        committees.insert(epoch, comm_set.clone());
        let mut known_parents = BTreeMap::new();
        known_parents.insert(h2_prev_l1.header_hash(), h2_prev_l1.clone());
        let gb_ctx = UniversalFraudVerifyContext {
            chain_id,
            active_committee: Some(&comm_set),
            committees_by_epoch: Some(&committees),
            known_parent_headers: Some(&known_parents),
            ..Default::default()
        };
        replay_cert
            .verify_with_context(&auth, &gb_ctx)
            .expect("R16-CRIT-01: GlassBreak verify_with_context MUST prove cross-shard replay!");

        // 2. CRIT-02: Zero-signature Mode 0x02 VSW3 payload placed directly into a block MUST be
        //    rejected by execute_block/audit_proposed_block AND proven fraudulent statelessly!
        let stx_bytes = wd_signed.to_bytes();
        let dummy_root = vsw3_merkle_root(&[[0xAB; 32], [0xCD; 32], [0xEF; 32]]);
        let mut mode02_payload = Vec::new();
        mode02_payload.extend_from_slice(crate::state_validity::SHIELD_WITHDRAW_MERKLE_MAGIC);
        mode02_payload.extend_from_slice(&(12_000u32).to_le_bytes()); // fake full_payload_len
        mode02_payload.extend_from_slice(&(stx_bytes.len() as u32).to_le_bytes());
        mode02_payload.extend_from_slice(&stx_bytes);
        mode02_payload.extend_from_slice(&3u32.to_le_bytes()); // sig_count = quorum (3)
        mode02_payload.extend_from_slice(&dummy_root);
        for vid in 0..3u64 {
            mode02_payload.extend_from_slice(&vid.to_le_bytes());
        }
        mode02_payload.push(2u8); // Mode 0x02: ZERO committee signatures!
        let mode02_vtx = ValidatedTx {
            kind: TxKind::ShieldWithdraw,
            sender_addr: wd_vtx.sender_addr,
            recipient_addr: wd_vtx.recipient_addr,
            amount: wd_vtx.amount,
            fee_burn: wd_vtx.fee_burn,
            ots_leaf_index: wd_vtx.ots_leaf_index,
            auth_payload: mode02_payload,
        };
        assert_ne!(
            mode02_vtx.leaf_hash::<Sha3StateHash256>(),
            mode02_vtx
                .vsw3_compact_witness_leaf_hash::<Sha3StateHash256>()
                .unwrap(),
            "R16-CRIT-02: Mode 0x02 block payload MUST NOT share leaf_hash with Mode 0x00 VSW3!"
        );
        let m02_leaves = vec![mode02_vtx.leaf_hash::<Sha3StateHash256>()];
        let mut m02_hdr = h3_val.clone();
        m02_hdr.tx_root = compute_merkle_root::<Sha3StateHash256>(&m02_leaves);
        let m02_fp = engine
            .audit_proposed_block(&m02_hdr, &[mode02_vtx], &v_s7)
            .expect_err("R16-CRIT-02: Mode 0x02 zero-sig block tx MUST produce InvalidSignature fraud proof!");
        assert_eq!(m02_fp.kind, FraudProofKind::InvalidSignature);
        let bv_s7 = BorrowedPublicTxAuthVerifier::new(chain_id, 3, Some((&comm_set, &auth)))
            .with_shard_id(shard_id);
        verify_state_fraud_proof::<Sha3StateHash256, _>(&m02_fp, &bv_s7)
            .expect("R16-CRIT-02: stateless verifier MUST prove Mode 0x02 zero-sig block tx fraudulent!");
        // Even WITHOUT a committee configured, a raw Mode 0x02 block tx is unconditionally malformed!
        let bv_no_comm =
            BorrowedPublicTxAuthVerifier::new(chain_id, 3, None).with_shard_id(shard_id);
        verify_state_fraud_proof::<Sha3StateHash256, _>(&m02_fp, &bv_no_comm)
            .expect("R16-CRIT-02: raw Mode 0x02 block tx MUST prove fraudulent even without committee!");

        // 3. HIGH-01: Multi-epoch R15-CRIT-04 Glass-Break jump (cur_epoch=10 -> recovery_epoch=12)
        //    MUST succeed in handover_spdz_for_glass_break_plan!
        let mut gb_auth = ValidatorAuthRegistry::new();
        let mut gb_keys = BTreeMap::new();
        for vid in 0..8u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid as u8) + 91; 32], 6);
            gb_auth.register_public_key(k.public_key());
            gb_keys.insert(vid, k);
        }
        let cp0 = SubjectiveCheckpoint {
            height: 0,
            header_hash: crate::safety_finality::GENESIS_HEADER_HASH,
            state_root: [0x10; 32],
            validator_set_root: [0x20; 32],
        };
        let mut coord = GlassBreakCoordinator::new(
            0,
            10,
            vec![0, 1, 2, 3],
            cp0,
            QuorumDiversityPolicy::default(),
        )
        .unwrap();
        let mut tok = TokenomicsEngine::with_defaults();
        tok.mint_genesis_supply(500_000 * VERN_PER_VRNM).unwrap();
        for vid in 0..8u64 {
            tok.register_genesis_validator(vid).unwrap();
        }
        // Two active offenders equivocate at epoch 11 (= current_epoch + 1), forcing recovery_epoch = 12!
        for offender in [2u64, 3u64] {
            let mut ha = BlockHeader {
                shard_id: 0,
                height: 1,
                epoch: 11,
                view: 0,
                proposer_id: offender,
                prev_header_hash: crate::safety_finality::GENESIS_HEADER_HASH,
                tx_root: [0xA1; 32],
                state_root: [0xA2; 32],
                validator_set_root: [0x20; 32],
                nullifier_root: [0xA3; 32],
                total_minted: 0,
                total_burned: 0,
                circulating_supply: 0,
                timestamp_secs: 1_100,
            };
            let mut hb = ha.clone();
            hb.tx_root = [0xB1; 32];
            ha.state_root = [0xA4; 32];
            let eq = EquivocationProof {
                validator_id: offender,
                height: 1,
                view_a: 0,
                view_b: 0,
                phase: VotePhase::Commit,
                phase_b: None,
                sig_a: gb_keys[&offender].sign_message(&ha.vote_sign_bytes(VotePhase::Commit)),
                header_a: ha,
                sig_b: gb_keys[&offender].sign_message(&hb.vote_sign_bytes(VotePhase::Commit)),
                header_b: hb,
            };
            let cert =
                crate::glass_break::UniversalFraudCert::from_verified_equivocation(0, &eq, &gb_auth)
                    .unwrap();
            coord.ingest_fraud_cert(cert, &gb_auth, &mut tok).unwrap();
        }
        let prof = |i: usize| crate::dynamic_quorum::QuorumDiversityProfile {
            os_family: (i % 4) as u8,
            cpu_isa: (i % 4) as u8,
            compiler_lineage: (i % 4) as u8,
            asn: 65_100 + i as u32,
            geo_cell_id: (200 + i) as u16,
        };
        let cands: Vec<RecoveryCandidate> = [0u64, 1, 4, 5, 6, 7]
            .into_iter()
            .map(|vid| RecoveryCandidate {
                validator_id: vid,
                was_honest_core_survivor: vid < 4,
                verified_pop_epochs: 10,
                diversity: prof(vid as usize),
            })
            .collect();
        let plan = coord.propose_reconstitution(&cands, 4).unwrap();
        assert_eq!(plan.compromised_epoch, 10);
        assert_eq!(plan.recovery_epoch, 12);
        let mut rec_hdr = plan.build_genesis_header();
        let rmsg = rec_hdr.sign_bytes();
        for &vid in &plan.reconstituted_committee {
            rec_hdr.signatures.push(gb_keys[&vid].sign_message(&rmsg));
        }
        coord.activate_recovery(rec_hdr.clone(), &gb_auth).unwrap();

        let mut ratchet = EpochRatchetEngine::new(10);
        let old_engine = SpdzProtocolEngine::new(SpdzCommitteeConfig::new(4, 32).unwrap()).unwrap();
        let slot_bal = 42_000u128;
        let old_slot = EpochRatchetEngine::deal_epoch_bound_slot(10, &old_engine, slot_bal).unwrap();
        let commit_scheme = ItCwCommitmentScheme::new_random();
        let ratcheted = handover_spdz_for_glass_break_plan(
            &coord,
            &mut ratchet,
            &plan,
            &rec_hdr,
            &gb_auth,
            999,
            &old_engine,
            &[old_slot],
            &commit_scheme,
        )
        .expect("R16-HIGH-01: multi-epoch Glass-Break jump (10 -> 12) MUST succeed in SPDZ handover!");
        assert_eq!(ratchet.current_epoch(), 12);
        assert_eq!(ratcheted.receipt.old_epoch, 10);
        assert_eq!(ratcheted.receipt.new_epoch, 12);
        assert_eq!(ratcheted.receipt.old_num_parties, 4);
        let recovered_bal = EpochRatchetEngine::verify_epoch_bound_slot(
            1001,
            12,
            &ratcheted.engine,
            &ratcheted.slots[0],
            &commit_scheme,
        )
        .unwrap();
        assert_eq!(recovered_bal, slot_bal);

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn test_r17_crit02_forged_vsw3_shield_withdraw_never_falls_back_to_mode02() {
        use crate::ots_sig::{OtsSecretSeed, UnsignedTx};
        use crate::safety_finality::{
            HashOtsValidatorKey, ValidatorAuthRegistry, ValidatorVoteSig, bft_quorum_size,
        };
        use crate::state_validity::{
            BlockValidityHeader, COMPACT_FRAUD_MAX_BYTES, DeterministicStateEngine, FraudProofKind,
            MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES, MAX_VSW3_COMMITTEE_SIG_BYTES,
            MAX_VSW3_COMPACT_WITNESS_BYTES, StateFraudProof, TxKind, ValidatedTx,
            compute_merkle_root, epoch_reward, parse_vsw3_canonical_header,
            verify_state_fraud_proof,
        };

        let chain_id = Network::Mainnet.chain_id();
        let shard_id = 3u16;
        let epoch = 2u64;
        let height = 3u64;
        let tmp = temp_dir("r17_crit02_vsw3");
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            &tmp,
            OtsSecretSeed::from_master_seed(&[0x73; 32]),
            Network::Mainnet,
            4,
            None,
            0,
        )
        .unwrap();
        let sender = ks.address();
        let recipient = VernamAddress::from_bytes([0x99; 32]);

        let setup_verifier = UnifiedTxAuthVerifier::public_ots(chain_id, 2).with_shard_id(shard_id);
        let mut engine = DeterministicStateEngine::<Sha3StateHash256>::genesis();
        let mint_tx = ValidatedTx {
            kind: TxKind::MintSubsidy,
            sender_addr: [0u8; 32],
            recipient_addr: *sender.as_bytes(),
            amount: epoch_reward(1),
            fee_burn: 0,
            ots_leaf_index: 0,
            auth_payload: Vec::new(),
        };
        engine
            .apply_block_verified_at_epoch(1, &[mint_tx], &setup_verifier)
            .unwrap();
        let mut dep_utx = UnsignedTx::shielded(Network::Mainnet, sender, [0u8; 32], 0, 0, 10);
        dep_utx.recipient = VernamAddress::from_bytes([0u8; 32]);
        dep_utx.amount = 5_000;
        let dep_signed = ks.sign_tx_crash_safe(&dep_utx, None).unwrap();
        let dep_vtx = signed_tx_to_validated_tx(&dep_signed).unwrap();
        engine
            .apply_block_verified_at_epoch(2, &[dep_vtx], &setup_verifier)
            .unwrap();
        assert_eq!(engine.supply().shielded_pool_locked, 5_000);

        // User OTS tx attempting ShieldWithdraw draining shielded_pool_locked.
        let mut wd_utx = UnsignedTx::shielded(Network::Mainnet, sender, [0x44; 32], 10, 1, 10);
        wd_utx.recipient = recipient;
        wd_utx.amount = 5_000;
        let signed = ks.sign_tx_crash_safe(&wd_utx, None).unwrap();

        // Trace 1 (Exact Audit CRIT-02): N = 4 committee, malicious proposer builds Mode 0x00 VSW3
        // with 3 distinct valid committee ValidatorIds each carrying 9,000 B of forged sig bytes
        // (~29.4 KiB <= 524,288 B). Must produce a verifiable compact fraud proof (NEVER immunized!).
        let mut reg4 = ValidatorAuthRegistry::new();
        let mut comm4 = BTreeSet::new();
        for vid in 0..4u64 {
            let k = HashOtsValidatorKey::from_seed_with_height(vid, [(vid + 1) as u8; 32], 4);
            reg4.register_public_key(k.public_key());
            comm4.insert(vid);
        }
        let verifier4 = UnifiedTxAuthVerifier::public_ots(chain_id, height)
            .with_shard_id(shard_id)
            .with_shield_withdraw_committee(comm4, std::sync::Arc::new(reg4));

        let padded_forged_sigs: Vec<ValidatorVoteSig> = (0..3u64)
            .map(|vid| ValidatorVoteSig {
                validator_id: vid,
                ots_sig_bytes: vec![0xDE; 9_000],
                uss_tag: None,
            })
            .collect();
        let padded_vsw3 = encode_shield_withdraw_auth_payload(&signed, &padded_forged_sigs);
        let mut padded_vtx = signed_tx_to_validated_tx(&signed).unwrap();
        padded_vtx.kind = TxKind::ShieldWithdraw;
        padded_vtx.auth_payload = padded_vsw3;
        let padded_hdr = BlockValidityHeader {
            height,
            epoch,
            prev_block_hash: engine.tip_header().header_hash::<Sha3StateHash256>(),
            state_root: [0x11; 32],
            tx_root: compute_merkle_root::<Sha3StateHash256>(&[
                padded_vtx.leaf_hash::<Sha3StateHash256>(),
            ]),
            nullifier_root: [0x22; 32],
            supply: engine.supply(),
        };
        let fp_padded = engine
            .audit_proposed_block(&padded_hdr, &[padded_vtx], &verifier4)
            .expect_err("CRIT-02: 9,000 B padded forged VSW3 MUST emit fraud proof!");
        assert_eq!(fp_padded.kind, FraudProofKind::InvalidStateRoot);
        let wire_padded = fp_padded
            .try_to_compact_fraud_bytes()
            .expect("CRIT-02: padded VSW3 fraud proof MUST fit under COMPACT_FRAUD_MAX_BYTES");
        assert!(wire_padded.len() <= COMPACT_FRAUD_MAX_BYTES);
        verify_state_fraud_proof::<Sha3StateHash256, _>(
            &StateFraudProof::from_compact_fraud_bytes(&wire_padded).unwrap(),
            &verifier4,
        )
        .expect("CRIT-02: padded forged VSW3 fraud proof MUST verify statelessly!");

        // Trace 2 (Large committee + max-valid sig size): N = 256 committee (quorum = 171),
        // forged sigs at exact MAX_VSW3_COMMITTEE_SIG_BYTES (3,072 B) so Mode 0x01 witness would
        // exceed the old 10,240 B cap if combined with large SignedTx/signer_ids.
        // Verify shrink_vsw3_tx_for_fraud_proof ALWAYS emits Mode 0x01 (NEVER falls back to Mode 0x02)
        // and the resulting InvalidSignature fraud proof fits strictly inside COMPACT_FRAUD_MAX_BYTES!
        let mut reg256 = ValidatorAuthRegistry::new();
        let mut comm256 = BTreeSet::new();
        for vid in 0..256u64 {
            let mut seed = [0u8; 32];
            seed[0..8].copy_from_slice(&vid.to_le_bytes());
            seed[8] = 0x5A;
            let k = HashOtsValidatorKey::from_seed_with_height(vid, seed, 2);
            reg256.register_public_key(k.public_key());
            comm256.insert(vid);
        }
        let q256 = bft_quorum_size(256);
        assert_eq!(q256, 171);
        let verifier256 = UnifiedTxAuthVerifier::public_ots(chain_id, height)
            .with_shard_id(shard_id)
            .with_shield_withdraw_committee(comm256, std::sync::Arc::new(reg256));

        // 171 forged signatures: slot 0 is 3,072 B (MAX_VSW3_COMMITTEE_SIG_BYTES), slots 1..171
        // are 2,500 B so total Mode 0x00 fits inside MAX_SHIELD_WITHDRAW_AUTH_PAYLOAD_BYTES (512 KiB).
        let mut forged_sigs_256 = Vec::with_capacity(q256);
        for vid in 0..q256 as u64 {
            let len = if vid == 0 {
                MAX_VSW3_COMMITTEE_SIG_BYTES
            } else {
                2_500
            };
            forged_sigs_256.push(ValidatorVoteSig {
                validator_id: vid,
                ots_sig_bytes: vec![0xEE; len],
                uss_tag: None,
            });
        }
        let vsw3_256 = encode_shield_withdraw_auth_payload(&signed, &forged_sigs_256);
        assert!(parse_vsw3_canonical_header(&vsw3_256).is_some());
        let mut vtx256 = signed_tx_to_validated_tx(&signed).unwrap();
        vtx256.kind = TxKind::ShieldWithdraw;
        vtx256.auth_payload = vsw3_256;
        let hdr256 = BlockValidityHeader {
            height,
            epoch,
            prev_block_hash: engine.tip_header().header_hash::<Sha3StateHash256>(),
            state_root: [0x33; 32],
            tx_root: compute_merkle_root::<Sha3StateHash256>(&[
                vtx256.leaf_hash::<Sha3StateHash256>(),
            ]),
            nullifier_root: [0x44; 32],
            supply: engine.supply(),
        };
        let fp256 = engine
            .audit_proposed_block(&hdr256, &[vtx256], &verifier256)
            .expect_err("CRIT-02: N=256 forged VSW3 MUST produce InvalidSignature fraud proof!");
        assert_eq!(fp256.kind, FraudProofKind::InvalidSignature);
        let shrunk_payload = &fp256.tx.as_ref().unwrap().auth_payload;
        let (_, _, shrunk_mode) = parse_vsw3_canonical_header(shrunk_payload)
            .expect("CRIT-02: shrunk Mode 0x01 witness MUST parse cleanly");
        assert_eq!(
            shrunk_mode, 1,
            "CRIT-02: forged committee sig MUST shrink to Mode 0x01, NEVER sig-skipping Mode 0x02!"
        );
        assert!(shrunk_payload.len() <= MAX_VSW3_COMPACT_WITNESS_BYTES);
        let wire256 = fp256
            .try_to_compact_fraud_bytes()
            .expect("CRIT-02: N=256 Mode 0x01 fraud proof MUST fit inside COMPACT_FRAUD_MAX_BYTES");
        assert!(wire256.len() <= COMPACT_FRAUD_MAX_BYTES);
        verify_state_fraud_proof::<Sha3StateHash256, _>(
            &StateFraudProof::from_compact_fraud_bytes(&wire256).unwrap(),
            &verifier256,
        )
        .expect("CRIT-02: N=256 Mode 0x01 fraud proof MUST verify statelessly!");
        // Also ensure shrunk payload exceeding old 10,240 B cap is verified via Mode 0x01 when header
        // is large (assert MAX_VSW3_COMPACT_WITNESS_BYTES > MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES).
        assert!(MAX_VSW3_COMPACT_WITNESS_BYTES > MAX_VALIDATED_TX_AUTH_PAYLOAD_BYTES);

        let _ = fs::remove_dir_all(&tmp);
    }
}
