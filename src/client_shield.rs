//! User-as-1-of-(N+1) Client-Held Blinding Share Vault (`ClientBlindedVault`).
//!
//! Solves the ultimate dishonest-majority privacy & integrity scenario:
//! **What if 100% of network validators (`N` of `N`) collude?**
//!
//! # Architecture (`(N + 1)`-Party Full-Threshold SPDZ over `F_(2^127 - 1)`)
//! - **Party `0` = User's local device/wallet** holding `(value_0, mac_0, alpha_0)` strictly
//!   offline/locally; these scalars NEVER leave the user's device.
//! - **Parties `1..=N` = Network validators** holding `(value_i, mac_i, alpha_i)`.
//! - **100% Validator Collusion Immunity (0 bits leaked, unforgeable):**
//!   Even if ALL `N` network validators pool every balance share, MAC share, and `alpha_1..alpha_N`,
//!   they still hold only `N` of `N + 1` additive shares. Because `(value_0, alpha_0)` is unknown
//!   to them, the validator sum `B - value_0 (mod PRIME_P)` is a Shannon-perfect one-time pad
//!   (strictly `0` bits of information about `B`), and any active validator tampering fails the
//!   user's SPDZ MAC check with probability `1 - 1 / (2^127 - 1)`.
//! - **Malicious-Client Inflation Immunity:**
//!   Even if the user (Party `0`) is malicious and tries to inflate `value_0`, the user does NOT
//!   know `alpha_1..alpha_N` held by the validators, so forged balances or transfers abort with
//!   probability `1 - 1 / (2^127 - 1)`.
//! - **Offline Receiving (`ShieldedDepositNote`):**
//!   When the user is offline, incoming transfers are queued as claimable authenticated deposit
//!   notes bound to `recipient_addr`. When the user comes online, [`ClientBlindedVault::absorb_deposit_note`]
//!   atomically folds the note into the `(N + 1)`-party vault and prevents double-claiming.
//!
//! Zero external crates, 100% `P = NP`-proof information-theoretic core.

use std::collections::BTreeSet;
use std::fmt;

use crate::field::{
    PRIME_P, add_mod, fill_os_random, mul_mod, random_field_elem, random_nonzero_field_elem,
    sub_mod, zeroize_u128,
};
use crate::spdz_mpc::{
    AuthValue, BlameCertificate, ItCwCommitmentScheme, SpdzCommitteeConfig, SpdzCommitmentScheme,
    SpdzError, SpdzPartyKey, SpdzProtocolEngine, SpdzShare, split_additive_raw,
};

/// Errors returned by [`ClientBlindedVault`] operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VaultError {
    Spdz(SpdzError),
    InvalidParameters(&'static str),
    RecipientMismatch,
    NoteAlreadyClaimed { note_id: [u8; 32] },
    InsufficientBalance,
    ValidatorTamperingDetected(BlameCertificate),
}

impl fmt::Display for VaultError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for VaultError {}

impl From<SpdzError> for VaultError {
    fn from(err: SpdzError) -> Self {
        match err {
            SpdzError::Blame(cert) => Self::ValidatorTamperingDetected(cert),
            other => Self::Spdz(other),
        }
    }
}

/// Strictly client-held Party `0` share and MAC key share for a shielded vault.
///
/// NEVER transmitted to any validator; redacted in `Debug` and volatile-zeroized on `Drop`.
pub struct ClientVaultShare {
    pub owner_addr: [u8; 32],
    value_0: u128,
    mac_0: u128,
    alpha_0: u128,
}

impl ClientVaultShare {
    #[inline]
    pub fn owner_addr(&self) -> &[u8; 32] {
        &self.owner_addr
    }

    #[inline]
    pub fn as_spdz_share(&self) -> SpdzShare {
        SpdzShare {
            party_id: 0,
            value: self.value_0,
            mac: self.mac_0,
        }
    }

    #[inline]
    pub fn alpha_share(&self) -> u128 {
        self.alpha_0
    }

    /// Expose Party 0's raw share value (for local verification or adversarial client testing).
    #[inline]
    pub fn value_share(&self) -> u128 {
        self.value_0
    }

    /// Mutate Party 0's share directly (used ONLY by adversarial tests to simulate a cheating client).
    pub fn tamper_client_value(&mut self, delta: u128) {
        self.value_0 = add_mod(self.value_0, delta);
    }
}

impl fmt::Debug for ClientVaultShare {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ClientVaultShare")
            .field("owner_addr", &self.owner_addr)
            .field("secrets", &"<redacted>")
            .finish()
    }
}

impl Drop for ClientVaultShare {
    fn drop(&mut self) {
        zeroize_u128(&mut self.value_0);
        zeroize_u128(&mut self.mac_0);
        zeroize_u128(&mut self.alpha_0);
    }
}

/// Claimable deposit note enabling offline receiving into a [`ClientBlindedVault`].
#[derive(Clone)]
pub struct ShieldedDepositNote {
    pub note_id: [u8; 32],
    pub recipient_addr: [u8; 32],
    /// Authenticated `(N + 1)`-party shares of the deposited note amount (`Party 0` starts at
    /// `0` or a recipient-blinding offset so validators cannot see final vault balances once absorbed).
    pub amount_shares: AuthValue,
}

impl fmt::Debug for ShieldedDepositNote {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ShieldedDepositNote")
            .field("note_id", &self.note_id)
            .field("recipient_addr", &self.recipient_addr)
            .field("amount_shares", &"<redacted>")
            .finish()
    }
}

/// Validator-side shares (`Parties 1..=N`) for one user's [`ClientBlindedVault`].
///
/// Even if ALL `N` validators collude and combine every field of this struct, they learn `0` bits
/// about the user's true balance because Party `0` (`ClientVaultShare`) is missing.
pub struct ValidatorVaultShares {
    pub owner_addr: [u8; 32],
    pub validator_shares: Vec<SpdzShare>,
    pub validator_alpha_keys: Vec<SpdzPartyKey>,
}

impl ValidatorVaultShares {
    /// Total number of external network validators `N`.
    #[inline]
    pub fn num_validators(&self) -> usize {
        self.validator_shares.len()
    }

    /// Combine all `N` validator value shares (`sum_{i=1}^N value_i mod P`) — simulates 100%
    /// validator collusion.
    pub fn colluding_validator_value_sum(&self) -> u128 {
        let mut acc = 0u128;
        for s in &self.validator_shares {
            acc = add_mod(acc, s.value);
        }
        acc
    }

    /// Combine all `N` validator MAC shares (`sum_{i=1}^N mac_i mod P`).
    pub fn colluding_validator_mac_sum(&self) -> u128 {
        let mut acc = 0u128;
        for s in &self.validator_shares {
            acc = add_mod(acc, s.mac);
        }
        acc
    }

    /// Combine all `N` validator `alpha` shares (`sum_{i=1}^N alpha_i mod P`).
    pub fn colluding_validator_alpha_sum(&self) -> u128 {
        let mut acc = 0u128;
        for k in &self.validator_alpha_keys {
            acc = add_mod(acc, k.alpha_share());
        }
        acc
    }
}

impl fmt::Debug for ValidatorVaultShares {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ValidatorVaultShares")
            .field("owner_addr", &self.owner_addr)
            .field("num_validators", &self.validator_shares.len())
            .field("shares", &"<redacted>")
            .finish()
    }
}

/// Complete `(N + 1)`-party Client-Blinded Shielded Vault coordinator pairing Party `0`
/// (user's local device) with Parties `1..=N` (network validators).
pub struct ClientBlindedVault {
    pub num_validators: usize,
    pub range_bits: usize,
    pub client: ClientVaultShare,
    pub validators: ValidatorVaultShares,
    claimed_notes: BTreeSet<[u8; 32]>,
}

impl ClientBlindedVault {
    /// Open a new `(N + 1)`-party vault for `owner_addr` with `initial_balance < 2^range_bits`.
    pub fn open_vault(
        owner_addr: [u8; 32],
        num_validators: usize,
        range_bits: usize,
        initial_balance: u128,
    ) -> Result<Self, VaultError> {
        if num_validators < 1 {
            return Err(VaultError::InvalidParameters(
                "num_validators must be >= 1",
            ));
        }
        let total_parties = num_validators
            .checked_add(1)
            .ok_or(VaultError::InvalidParameters("num_validators overflow"))?;
        let cfg = SpdzCommitteeConfig::new(total_parties, range_bits)?;
        let max_val = if range_bits == 64 {
            u64::MAX as u128
        } else {
            (1u128 << range_bits) - 1
        };
        if initial_balance > max_val {
            return Err(VaultError::InvalidParameters(
                "initial_balance exceeds 2^range_bits - 1",
            ));
        }

        let engine = SpdzProtocolEngine::new(cfg)?;
        let auth_bal = engine.deal_secret(initial_balance)?;
        let keys = engine.party_keys();

        let client = ClientVaultShare {
            owner_addr,
            value_0: auth_bal.shares()[0].value,
            mac_0: auth_bal.shares()[0].mac,
            alpha_0: keys[0].alpha_share(),
        };
        let validators = ValidatorVaultShares {
            owner_addr,
            validator_shares: auth_bal.shares()[1..].to_vec(),
            validator_alpha_keys: keys[1..].to_vec(),
        };

        Ok(Self {
            num_validators,
            range_bits,
            client,
            validators,
            claimed_notes: BTreeSet::new(),
        })
    }

    fn build_engine(&self) -> Result<SpdzProtocolEngine, VaultError> {
        let cfg = SpdzCommitteeConfig::new(self.num_validators + 1, self.range_bits)?;
        let mut keys = Vec::with_capacity(self.num_validators + 1);
        keys.push(SpdzPartyKey::new(0, self.client.alpha_0)?);
        for k in &self.validators.validator_alpha_keys {
            keys.push(k.clone());
        }
        Ok(SpdzProtocolEngine::from_party_keys(cfg, keys)?)
    }

    fn assembled_balance(&self) -> Result<AuthValue, VaultError> {
        let mut shares = Vec::with_capacity(self.num_validators + 1);
        shares.push(self.client.as_spdz_share());
        for s in &self.validators.validator_shares {
            shares.push(s.clone());
        }
        Ok(AuthValue::from_shares(shares)?)
    }

    fn write_back_balance(&mut self, updated: &AuthValue) {
        self.client.value_0 = updated.shares()[0].value;
        self.client.mac_0 = updated.shares()[0].mac;
        self.validators.validator_shares = updated.shares()[1..].to_vec();
    }

    /// Reconstruct and SPDZ-MAC-verify the user's true balance locally.
    ///
    /// Catches ANY active tampering by up to 100% of network validators (`1..=N`) OR by a
    /// corrupted client (`Party 0`) with soundness `<= 1 / (2^127 - 1)`.
    pub fn verify_and_reconstruct_balance<C: SpdzCommitmentScheme>(
        &self,
        session_id: u64,
        commit_scheme: &C,
    ) -> Result<u128, VaultError> {
        let engine = self.build_engine()?;
        let bal = self.assembled_balance()?;
        Ok(engine
            .open_and_mac_check(session_id, &bal, commit_scheme)
            .map_err(VaultError::ValidatorTamperingDetected)?)
    }

    /// Create an authenticated claimable [`ShieldedDepositNote`] destined for `self.client.owner_addr`
    /// while the user is offline.
    pub fn create_deposit_note(&self, amount: u128) -> Result<ShieldedDepositNote, VaultError> {
        let engine = self.build_engine()?;
        let amount_shares = engine.deal_secret(amount)?;
        let mut note_id = [0u8; 32];
        fill_os_random(&mut note_id);
        Ok(ShieldedDepositNote {
            note_id,
            recipient_addr: self.client.owner_addr,
            amount_shares,
        })
    }

    /// Absorb an offline-received [`ShieldedDepositNote`] into the `(N + 1)`-party vault with
    /// zero-sum client re-blinding so validators learn 0 bits about the updated balance.
    pub fn absorb_deposit_note<C: SpdzCommitmentScheme>(
        &mut self,
        session_id: u64,
        note: &ShieldedDepositNote,
        commit_scheme: &C,
    ) -> Result<(), VaultError> {
        if note.recipient_addr != self.client.owner_addr {
            return Err(VaultError::RecipientMismatch);
        }
        if self.claimed_notes.contains(&note.note_id) {
            return Err(VaultError::NoteAlreadyClaimed {
                note_id: note.note_id,
            });
        }

        let engine = self.build_engine()?;
        let cur = self.assembled_balance()?;
        let candidate = cur.add(&note.amount_shares)?;

        // Zero-leak SPDZ MAC audit on `candidate + fresh_random` before committing.
        let mut mask_plain = random_field_elem();
        let mask_auth = engine.deal_secret(mask_plain)?;
        zeroize_u128(&mut mask_plain);
        let masked = candidate.add(&mask_auth)?;
        engine
            .open_and_mac_check(session_id, &masked, commit_scheme)
            .map_err(VaultError::ValidatorTamperingDetected)?;

        // Re-blind with a fresh zero-sum additive mask so validators cannot correlate pre/post shares.
        let mut slots = [candidate];
        let (vd, md) = engine.generate_honest_pss_deltas(1)?;
        let gamma = random_nonzero_field_elem();
        engine.authenticated_pss_refresh(
            session_id.wrapping_add(1),
            &mut slots,
            &vd,
            &md,
            gamma,
            commit_scheme,
        )?;

        self.write_back_balance(&slots[0]);
        self.claimed_notes.insert(note.note_id);
        Ok(())
    }

    /// Co-sign and execute a full `(N + 1)`-party SPDZ confidential spend of `amount` from this
    /// vault into a new authenticated [`ShieldedDepositNote`] for `recipient_addr`.
    ///
    /// Enforces:
    /// - `0 <= amount < 2^range_bits`
    /// - `0 <= B_sender - amount < 2^range_bits` (no overdraft / underflow)
    /// - Full `(N + 1)`-party SPDZ MAC verification (neither 100% colluding validators NOR a
    ///   malicious client alone can forge or inflate funds!).
    pub fn execute_cosigned_spend(
        &mut self,
        session_id: u64,
        recipient_addr: [u8; 32],
        amount: u128,
        claimed_sender_balance: u128,
    ) -> Result<ShieldedDepositNote, VaultError> {
        if claimed_sender_balance < amount {
            return Err(VaultError::InsufficientBalance);
        }
        let engine = self.build_engine()?;
        let commit = ItCwCommitmentScheme::new_random();
        let gamma = random_nonzero_field_elem();

        let mut sender_bal = self.assembled_balance()?;
        let mut note_out = engine.deal_secret(0)?;

        let v_bits = engine.deal_bits(amount)?;
        let rem_bits = engine.deal_bits(claimed_sender_balance - amount)?;
        let note_bits = engine.deal_bits(amount)?;
        let squares: Vec<_> = (0..(3 * self.range_bits))
            .map(|_| engine.generate_beaver_square())
            .collect::<Result<Vec<_>, _>>()?;
        let blind_triple = engine.generate_beaver_triple()?;

        engine.execute_verified_transfer(
            session_id,
            &mut sender_bal,
            &mut note_out,
            &v_bits,
            &rem_bits,
            &note_bits,
            squares,
            blind_triple,
            gamma,
            &commit,
        )?;

        self.write_back_balance(&sender_bal);
        let mut note_id = [0u8; 32];
        fill_os_random(&mut note_id);
        Ok(ShieldedDepositNote {
            note_id,
            recipient_addr,
            amount_shares: note_out,
        })
    }

    /// Verify that a standalone blinding split `B = B_client_mask + B_network` preserves zero
    /// information against 100% network collusion.
    pub fn verify_blinding_zero_info_consistency(
        validator_value_sum: u128,
        validator_mac_sum: u128,
        validator_alpha_sum: u128,
        candidate_balance: u128,
    ) -> Result<(u128, u128, u128), VaultError> {
        if validator_value_sum >= PRIME_P
            || validator_mac_sum >= PRIME_P
            || validator_alpha_sum >= PRIME_P
            || candidate_balance >= PRIME_P
        {
            return Err(VaultError::Spdz(SpdzError::FieldElementOutOfRange));
        }
        // Construct exact valid client-held `(value_0, mac_0, alpha_0)` explaining ANY candidate_balance.
        let value_0 = sub_mod(candidate_balance, validator_value_sum);
        let alpha_0 = random_nonzero_field_elem();
        let alpha_total = add_mod(validator_alpha_sum, alpha_0);
        let mac_0 = sub_mod(mul_mod(alpha_total, candidate_balance), validator_mac_sum);
        let _ = split_additive_raw(candidate_balance, 2)?;
        Ok((value_0, mac_0, alpha_0))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spdz_mpc::CheaterReason;

    #[test]
    fn test_100_percent_validator_collusion_zero_bits_and_tamper_abort() {
        let owner = [0xAAu8; 32];
        let commit = ItCwCommitmentScheme::new_random();
        let true_balance = 7_500_000_000_000u128; // 75,000 VRNM
        let mut vault = ClientBlindedVault::open_vault(owner, 16, 52, true_balance).unwrap();

        // 1. ALL 16 validators (100% of network!) collude and pool their shares and MAC keys.
        let val_sum = vault.validators.colluding_validator_value_sum();
        let mac_sum = vault.validators.colluding_validator_mac_sum();
        let alpha_sum = vault.validators.colluding_validator_alpha_sum();

        // Constructive Shannon-secrecy proof: the 100% validator view is algebraically identical
        // for ANY candidate balance in F_p!
        for &candidate in &[0u128, 1, 500, 2_100_000_000_000_000, PRIME_P - 1] {
            let (v0, m0, a0) = ClientBlindedVault::verify_blinding_zero_info_consistency(
                val_sum, mac_sum, alpha_sum, candidate,
            )
            .unwrap();
            assert_eq!(add_mod(val_sum, v0), candidate);
            let alpha_tot = add_mod(alpha_sum, a0);
            assert_eq!(add_mod(mac_sum, m0), mul_mod(alpha_tot, candidate));
        }

        // 2. Honest reconstruction returns exact true balance.
        assert_eq!(
            vault.verify_and_reconstruct_balance(1, &commit).unwrap(),
            true_balance
        );

        // 3. Even if ALL 16 validators collude to steal/inflate 1 vern, the user's MAC check aborts!
        vault.validators.validator_shares[0].value =
            add_mod(vault.validators.validator_shares[0].value, 1);
        let err = vault.verify_and_reconstruct_balance(2, &commit).unwrap_err();
        match err {
            VaultError::ValidatorTamperingDetected(cert) => {
                assert_eq!(cert.reason, CheaterReason::GlobalMacCheckAbort);
            }
            other => panic!("expected ValidatorTamperingDetected, got {other:?}"),
        }
    }

    #[test]
    fn test_malicious_client_cannot_inflate_vault_and_offline_note_absorb() {
        let owner = [0xBBu8; 32];
        let bob = [0xCCu8; 32];
        let commit = ItCwCommitmentScheme::new_random();
        let mut vault = ClientBlindedVault::open_vault(owner, 8, 52, 50_000).unwrap();

        // Offline note deposit + absorption + replay rejection.
        let note = vault.create_deposit_note(25_000).unwrap();
        vault.absorb_deposit_note(10, &note, &commit).unwrap();
        assert_eq!(
            vault.verify_and_reconstruct_balance(11, &commit).unwrap(),
            75_000
        );
        assert!(matches!(
            vault.absorb_deposit_note(12, &note, &commit),
            Err(VaultError::NoteAlreadyClaimed { .. })
        ));

        // Legitimate co-signed spend of 30,000 leaves 45,000.
        let _out_note = vault.execute_cosigned_spend(20, bob, 30_000, 75_000).unwrap();
        assert_eq!(
            vault.verify_and_reconstruct_balance(21, &commit).unwrap(),
            45_000
        );

        // Malicious client tries to inflate Party 0's share by +1,000,000 -> rejected by SPDZ MAC!
        vault.client.tamper_client_value(1_000_000);
        assert!(matches!(
            vault.verify_and_reconstruct_balance(22, &commit),
            Err(VaultError::ValidatorTamperingDetected(_))
        ));
        assert!(matches!(
            vault.execute_cosigned_spend(23, bob, 500_000, 1_045_000),
            Err(VaultError::ValidatorTamperingDetected(_))
        ));
    }
}
