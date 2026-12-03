#![forbid(unsafe_code)]
//! Air-Gapped External / Hardware Signer Boundary (Defeating Host-OS ASI Zero-Days).
//!
//! Isolates WOTS+ Merkle private seeds (`OtsSecretSeed`) and monotonic leaf burn state
//! (`vernam_persist::OtsWalStore`) completely outside the host node or hot-wallet process across
//! a strict, zero-dependency, canonical JSON + hex wire protocol (`<= 16 KiB`).
//!
//! # Security Properties
//! 1. **Zero Blind Signing:** Every [`AirGappedSignRequest`] carries mandatory human/hardware
//!    clear-signing display fields (`chain_id`, `network_label`, `tx_kind`, `recipient_bech32`,
//!    `amount_vern`, `fee_vern`, `expected_leaf_index`, `digest_hex`). The hardware signer
//!    reconstructs the canonical [`UnsignedTx`], recomputes the domain-separated signing digest
//!    from the structured fields, and verifies constant-time equality against `digest_hex` BEFORE
//!    burning any OTS leaf. Opaque hashes or `"blind"` requests are unconditionally rejected.
//! 2. **Hardware-Enforced Policy Guardrails ([`HardwareSignerPolicy`]):** Enforces
//!    `allowed_chain_id`, `max_single_tx_vern`, cumulative `max_epoch_spend_vern`, and
//!    `allow_blind_sign == false` inside the isolated signer boundary.
//! 3. **Monotonic Ring-2 Fsync-Gated Leaf Tracking:** [`IsolatedSoftwareHsmSigner`] tracks
//!    `last_burned_leaf` backed by Ring-2 [`vernam_persist::OtsWalStore`], ensuring every burned
//!    WOTS+ leaf index is durably `fsync`ed + atomically renamed + HWM-anchored BEFORE any
//!    signature preimage is computed, and strictly rejecting leaf regression / replay attacks.
//! 4. **Strict Bounded Wire Protocol (`<= 16 KiB`):** Canonical JSON parser rejects oversized
//!    payloads, duplicate keys, unknown keys, missing keys, trailing bytes, non-canonical hex,
//!    and terminal/OLED-spoofing control or BiDi Unicode characters.

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt;
use std::path::Path;

use vernam_persist::OtsWalStore;

use crate::address::{Network, VernamAddress};
use crate::field::zeroize_slice;
use crate::keccak::{Sha3_256, ct_eq_32};
use crate::ots_sig::{
    AuthTier, OTS_FORMAT_VERSION, OTS_PUBKEY_BYTES, OtsMerkleTree, OtsPublicKey, OtsSecretSeed,
    OtsSignature, TxDomain, UnsignedTx, verify_ots_signature,
};

/// Strict maximum wire JSON payload size (`16 KiB`) for both requests and responses.
pub const MAX_SIGNER_WIRE_JSON_BYTES: usize = 16 * 1024;

/// Canonical wire protocol version for air-gapped hardware signer messages.
pub const HARDWARE_SIGNER_PROTOCOL_VERSION: u8 = 1;

const HW_DIGEST_DOMAIN_V1: &[u8] = b"VRNM-HW-SIGNER-DIGEST-V1";
const HW_RESPONSE_MAC_DOMAIN_V1: &[u8] = b"VRNM-HW-SIGNER-RESP-V1";
const HW_WAL_SEED_DOMAIN_V1: &[u8] = b"VRNM-HW-SIGNER-WAL-SEED-V1";

// ============================================================================
// Errors & Policy Guardrails
// ============================================================================

/// Errors returned across the air-gapped external / hardware signer boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExternalSignerError {
    /// Wire JSON payload exceeds `MAX_SIGNER_WIRE_JSON_BYTES` (16 KiB).
    PayloadTooLarge { size: usize, max: usize },
    /// Wire JSON syntax, key set, or encoding is malformed.
    InvalidWireJson(String),
    /// A specific structured request or response field failed validation.
    InvalidField { field: &'static str, detail: String },
    /// Blind signing of opaque hashes or missing display fields is strictly forbidden.
    BlindSignForbidden,
    /// Recomputed structured signing digest does not match supplied `digest_hex`.
    DigestMismatch {
        expected_hex: String,
        computed_hex: String,
    },
    /// Request `chain_id` does not match `policy.allowed_chain_id`.
    ChainIdMismatch { allowed: u64, requested: u64 },
    /// Request `network_label` does not match `chain_id` or Bech32m HRP.
    NetworkLabelMismatch { expected: String, got: String },
    /// Single transaction spend (`amount_vern + fee_vern`) exceeds `policy.max_single_tx_vern`.
    SingleTxCapExceeded { total_vern: u64, cap_vern: u64 },
    /// Cumulative epoch spend exceeds `policy.max_epoch_spend_vern`.
    EpochSpendCapExceeded { projected_vern: u64, cap_vern: u64 },
    /// Requested `expected_leaf_index` does not match the signer's next unused leaf.
    LeafIndexMismatch { expected_next: u64, requested: u32 },
    /// Requested `expected_leaf_index` attempts leaf regression or replay (`<= last_burned_leaf`).
    LeafRegressionOrReplay { last_burned: u64, requested: u32 },
    /// WOTS+ Merkle tree has no remaining unused one-time leaves.
    TreeExhausted { max_leaves: u32 },
    /// Request `sender_bech32` does not match the hardware signer's public address.
    AddressMismatch,
    /// Ring-2 `vernam_persist::OtsWalStore` persistence error.
    WalPersistenceError(String),
    /// Underlying WOTS+ Merkle cryptographic error.
    CryptoError(String),
    /// Response integrity MAC or signature verification failed (wire tamper).
    ResponseTampered(String),
}

impl fmt::Display for ExternalSignerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PayloadTooLarge { size, max } => {
                write!(f, "wire JSON payload too large: {size} bytes (max {max})")
            }
            Self::InvalidWireJson(msg) => write!(f, "invalid wire JSON: {msg}"),
            Self::InvalidField { field, detail } => {
                write!(f, "invalid field '{field}': {detail}")
            }
            Self::BlindSignForbidden => {
                write!(f, "blind signing of opaque hashes is strictly forbidden")
            }
            Self::DigestMismatch {
                expected_hex,
                computed_hex,
            } => write!(
                f,
                "structured signing digest mismatch: supplied {expected_hex}, computed {computed_hex}"
            ),
            Self::ChainIdMismatch { allowed, requested } => {
                write!(f, "chain_id mismatch: policy allows {allowed}, request asked for {requested}")
            }
            Self::NetworkLabelMismatch { expected, got } => {
                write!(f, "network_label mismatch: expected '{expected}', got '{got}'")
            }
            Self::SingleTxCapExceeded {
                total_vern,
                cap_vern,
            } => write!(
                f,
                "single-tx spend {total_vern} vern exceeds policy cap {cap_vern} vern"
            ),
            Self::EpochSpendCapExceeded {
                projected_vern,
                cap_vern,
            } => write!(
                f,
                "projected epoch spend {projected_vern} vern exceeds policy cap {cap_vern} vern"
            ),
            Self::LeafIndexMismatch {
                expected_next,
                requested,
            } => write!(
                f,
                "leaf index mismatch: signer expects next leaf {expected_next}, request asked for {requested}"
            ),
            Self::LeafRegressionOrReplay {
                last_burned,
                requested,
            } => write!(
                f,
                "leaf regression/replay rejected: last burned leaf is {last_burned}, request asked for {requested}"
            ),
            Self::TreeExhausted { max_leaves } => {
                write!(f, "WOTS+ Merkle tree exhausted (max {max_leaves} leaves)")
            }
            Self::AddressMismatch => {
                write!(f, "request sender_bech32 does not match hardware signer address")
            }
            Self::WalPersistenceError(msg) => write!(f, "OTS WAL persistence error: {msg}"),
            Self::CryptoError(msg) => write!(f, "hardware signer crypto error: {msg}"),
            Self::ResponseTampered(msg) => write!(f, "air-gapped response verification failed: {msg}"),
        }
    }
}

impl Error for ExternalSignerError {}

/// Hardware-enforced signing policy guardrails evaluated inside the isolated signer boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HardwareSignerPolicy {
    pub allowed_chain_id: u64,
    pub max_single_tx_vern: u64,
    pub max_epoch_spend_vern: u64,
    pub allow_blind_sign: bool,
}

impl HardwareSignerPolicy {
    /// Construct a strict policy with `allow_blind_sign: false`.
    pub fn new(
        allowed_chain_id: u64,
        max_single_tx_vern: u64,
        max_epoch_spend_vern: u64,
    ) -> Result<Self, ExternalSignerError> {
        let policy = Self {
            allowed_chain_id,
            max_single_tx_vern,
            max_epoch_spend_vern,
            allow_blind_sign: false,
        };
        policy.validate()?;
        Ok(policy)
    }

    /// Validate policy invariants (supported network `chain_id`, consistent caps, and
    /// `allow_blind_sign == false`).
    pub fn validate(&self) -> Result<Network, ExternalSignerError> {
        if self.allow_blind_sign {
            return Err(ExternalSignerError::BlindSignForbidden);
        }
        let network = network_from_chain_id(self.allowed_chain_id).ok_or_else(|| {
            ExternalSignerError::InvalidField {
                field: "allowed_chain_id",
                detail: format!("unsupported chain_id {}", self.allowed_chain_id),
            }
        })?;
        if self.max_single_tx_vern == 0 || self.max_epoch_spend_vern == 0 {
            return Err(ExternalSignerError::InvalidField {
                field: "max_single_tx_vern",
                detail: "spend caps must be > 0".into(),
            });
        }
        if self.max_single_tx_vern > self.max_epoch_spend_vern {
            return Err(ExternalSignerError::InvalidField {
                field: "max_single_tx_vern",
                detail: "max_single_tx_vern cannot exceed max_epoch_spend_vern".into(),
            });
        }
        Ok(network)
    }
}

// ============================================================================
// Wire Protocol Messages (`AirGappedSignRequest`, `AirGappedSignResponse`)
// ============================================================================

/// Structured air-gapped signing request with mandatory clear-signing display fields.
///
/// The hardware signer NEVER blind-signs `digest_hex`: it validates every structured field,
/// builds the canonical [`UnsignedTx`], recomputes the structured signing digest, and requires
/// constant-time equality with `digest_hex`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AirGappedSignRequest {
    pub protocol_version: u8,
    pub chain_id: u64,
    pub network_label: String,
    pub tx_kind: String,
    pub sender_bech32: String,
    pub recipient_bech32: String,
    pub amount_vern: u64,
    pub fee_vern: u64,
    pub nonce: u64,
    pub expiry_height: u64,
    pub expected_leaf_index: u32,
    pub payload_hash_hex: String,
    pub digest_hex: String,
}

impl AirGappedSignRequest {
    /// Construct a fully structured, clear-signable request from a canonical [`UnsignedTx`] and
    /// `expected_leaf_index`, automatically populating all mandatory display fields and `digest_hex`.
    pub fn from_unsigned_tx(
        tx: &UnsignedTx,
        expected_leaf_index: u32,
    ) -> Result<Self, ExternalSignerError> {
        let network = network_from_chain_id(tx.chain_id).ok_or_else(|| {
            ExternalSignerError::InvalidField {
                field: "chain_id",
                detail: format!("unsupported chain_id {}", tx.chain_id),
            }
        })?;
        let tx_kind = tx_kind_from_domain(tx.domain)?.to_string();
        let sender_bech32 = tx.sender.to_bech32m(network);
        let recipient_bech32 = tx.recipient.to_bech32m(network);
        let payload_hash_hex = encode_hex(&tx.payload_hash);
        let digest = compute_structured_signing_digest(
            HARDWARE_SIGNER_PROTOCOL_VERSION,
            expected_leaf_index,
            tx,
        );
        Ok(Self {
            protocol_version: HARDWARE_SIGNER_PROTOCOL_VERSION,
            chain_id: tx.chain_id,
            network_label: network.to_string(),
            tx_kind,
            sender_bech32,
            recipient_bech32,
            amount_vern: tx.amount,
            fee_vern: tx.fee,
            nonce: tx.nonce,
            expiry_height: tx.expiry_height,
            expected_leaf_index,
            payload_hash_hex,
            digest_hex: encode_hex(&digest),
        })
    }

    /// Validate all mandatory clear-signing fields, reconstruct the canonical [`UnsignedTx`],
    /// recompute the structured digest, and verify it matches `digest_hex` in constant time.
    pub fn validate_and_build_tx(&self) -> Result<(UnsignedTx, [u8; 32]), ExternalSignerError> {
        if self.protocol_version != HARDWARE_SIGNER_PROTOCOL_VERSION {
            return Err(ExternalSignerError::InvalidField {
                field: "protocol_version",
                detail: format!("unsupported protocol_version {}", self.protocol_version),
            });
        }

        // Guard every displayable string against control and BiDi spoofing characters.
        for (field, val) in [
            ("network_label", self.network_label.as_str()),
            ("tx_kind", self.tx_kind.as_str()),
            ("sender_bech32", self.sender_bech32.as_str()),
            ("recipient_bech32", self.recipient_bech32.as_str()),
            ("payload_hash_hex", self.payload_hash_hex.as_str()),
            ("digest_hex", self.digest_hex.as_str()),
        ] {
            if val.chars().any(is_forbidden_control_or_bidi) {
                return Err(ExternalSignerError::InvalidField {
                    field,
                    detail: "contains forbidden control or BiDi characters".into(),
                });
            }
        }

        // Reject any explicit blind-signing request or omitted mandatory display fields.
        let kind_lower = self.tx_kind.to_ascii_lowercase();
        if kind_lower.is_empty()
            || kind_lower == "blind"
            || kind_lower == "raw_hash"
            || kind_lower == "opaque_hash"
            || self.recipient_bech32.is_empty()
            || self.sender_bech32.is_empty()
            || self.network_label.is_empty()
        {
            return Err(ExternalSignerError::BlindSignForbidden);
        }

        let domain = domain_from_tx_kind(&self.tx_kind)?;
        let network = network_from_chain_id(self.chain_id).ok_or_else(|| {
            ExternalSignerError::InvalidField {
                field: "chain_id",
                detail: format!("unsupported chain_id {}", self.chain_id),
            }
        })?;
        let expected_label = network.to_string();
        if self.network_label != expected_label {
            return Err(ExternalSignerError::NetworkLabelMismatch {
                expected: expected_label,
                got: self.network_label.clone(),
            });
        }

        let sender = VernamAddress::from_bech32m_for_network(&self.sender_bech32, network)
            .map_err(|e| ExternalSignerError::InvalidField {
                field: "sender_bech32",
                detail: e.to_string(),
            })?;
        let recipient = VernamAddress::from_bech32m_for_network(&self.recipient_bech32, network)
            .map_err(|e| ExternalSignerError::InvalidField {
                field: "recipient_bech32",
                detail: e.to_string(),
            })?;
        let payload_hash = decode_hex_32(&self.payload_hash_hex, "payload_hash_hex")?;
        let supplied_digest = decode_hex_32(&self.digest_hex, "digest_hex")?;

        let tx = UnsignedTx {
            version: OTS_FORMAT_VERSION,
            chain_id: self.chain_id,
            domain,
            sender,
            recipient,
            amount: self.amount_vern,
            fee: self.fee_vern,
            nonce: self.nonce,
            expiry_height: self.expiry_height,
            payload_hash,
        };

        let computed_digest =
            compute_structured_signing_digest(self.protocol_version, self.expected_leaf_index, &tx);
        if !ct_eq_32(&supplied_digest, &computed_digest) {
            return Err(ExternalSignerError::DigestMismatch {
                expected_hex: self.digest_hex.clone(),
                computed_hex: encode_hex(&computed_digest),
            });
        }

        Ok((tx, computed_digest))
    }

    /// Serialize to canonical deterministic JSON with strict `<= 16 KiB` size enforcement.
    pub fn to_wire_json(&self) -> Result<String, ExternalSignerError> {
        // Validate string safety before emitting canonical JSON.
        for (field, val) in [
            ("network_label", self.network_label.as_str()),
            ("tx_kind", self.tx_kind.as_str()),
            ("sender_bech32", self.sender_bech32.as_str()),
            ("recipient_bech32", self.recipient_bech32.as_str()),
            ("payload_hash_hex", self.payload_hash_hex.as_str()),
            ("digest_hex", self.digest_hex.as_str()),
        ] {
            if val.chars().any(is_forbidden_control_or_bidi) {
                return Err(ExternalSignerError::InvalidField {
                    field,
                    detail: "contains forbidden control or BiDi characters".into(),
                });
            }
        }

        let mut out = String::with_capacity(512);
        out.push('{');
        push_json_u64_field(&mut out, "protocol_version", u64::from(self.protocol_version), true);
        push_json_u64_field(&mut out, "chain_id", self.chain_id, false);
        push_json_str_field(&mut out, "network_label", &self.network_label, false);
        push_json_str_field(&mut out, "tx_kind", &self.tx_kind, false);
        push_json_str_field(&mut out, "sender_bech32", &self.sender_bech32, false);
        push_json_str_field(&mut out, "recipient_bech32", &self.recipient_bech32, false);
        push_json_u64_field(&mut out, "amount_vern", self.amount_vern, false);
        push_json_u64_field(&mut out, "fee_vern", self.fee_vern, false);
        push_json_u64_field(&mut out, "nonce", self.nonce, false);
        push_json_u64_field(&mut out, "expiry_height", self.expiry_height, false);
        push_json_u64_field(
            &mut out,
            "expected_leaf_index",
            u64::from(self.expected_leaf_index),
            false,
        );
        push_json_str_field(&mut out, "payload_hash_hex", &self.payload_hash_hex, false);
        push_json_str_field(&mut out, "digest_hex", &self.digest_hex, false);
        out.push('}');

        if out.len() > MAX_SIGNER_WIRE_JSON_BYTES {
            return Err(ExternalSignerError::PayloadTooLarge {
                size: out.len(),
                max: MAX_SIGNER_WIRE_JSON_BYTES,
            });
        }
        Ok(out)
    }

    /// Parse canonical wire JSON enforcing `<= 16 KiB`, exact key schema (no missing, duplicate,
    /// or unknown keys), and strict integer/string bounds.
    pub fn from_wire_json(json: &str) -> Result<Self, ExternalSignerError> {
        if json.len() > MAX_SIGNER_WIRE_JSON_BYTES {
            return Err(ExternalSignerError::PayloadTooLarge {
                size: json.len(),
                max: MAX_SIGNER_WIRE_JSON_BYTES,
            });
        }
        let obj = parse_strict_flat_json_object(json)?;
        const EXPECTED_KEYS: &[&str] = &[
            "protocol_version",
            "chain_id",
            "network_label",
            "tx_kind",
            "sender_bech32",
            "recipient_bech32",
            "amount_vern",
            "fee_vern",
            "nonce",
            "expiry_height",
            "expected_leaf_index",
            "payload_hash_hex",
            "digest_hex",
        ];
        ensure_exact_key_set(&obj, EXPECTED_KEYS)?;

        let protocol_version_u64 = take_u64(&obj, "protocol_version")?;
        let protocol_version = u8::try_from(protocol_version_u64).map_err(|_| {
            ExternalSignerError::InvalidField {
                field: "protocol_version",
                detail: "out of u8 range".into(),
            }
        })?;
        let leaf_u64 = take_u64(&obj, "expected_leaf_index")?;
        let expected_leaf_index = u32::try_from(leaf_u64).map_err(|_| {
            ExternalSignerError::InvalidField {
                field: "expected_leaf_index",
                detail: "out of u32 range".into(),
            }
        })?;

        Ok(Self {
            protocol_version,
            chain_id: take_u64(&obj, "chain_id")?,
            network_label: take_str(&obj, "network_label")?,
            tx_kind: take_str(&obj, "tx_kind")?,
            sender_bech32: take_str(&obj, "sender_bech32")?,
            recipient_bech32: take_str(&obj, "recipient_bech32")?,
            amount_vern: take_u64(&obj, "amount_vern")?,
            fee_vern: take_u64(&obj, "fee_vern")?,
            nonce: take_u64(&obj, "nonce")?,
            expiry_height: take_u64(&obj, "expiry_height")?,
            expected_leaf_index,
            payload_hash_hex: take_str(&obj, "payload_hash_hex")?,
            digest_hex: take_str(&obj, "digest_hex")?,
        })
    }
}

/// Canonical air-gapped signing response emitted by a hardware signer boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AirGappedSignResponse {
    pub protocol_version: u8,
    pub chain_id: u64,
    pub signer_address_bech32: String,
    pub signer_pubkey_hex: String,
    pub burned_leaf_index: u32,
    pub digest_hex: String,
    pub signature_hex: String,
    pub response_mac_hex: String,
}

impl AirGappedSignResponse {
    /// Serialize to canonical deterministic JSON with strict `<= 16 KiB` size enforcement.
    pub fn to_wire_json(&self) -> Result<String, ExternalSignerError> {
        let mut out = String::with_capacity(self.signature_hex.len() + 512);
        out.push('{');
        push_json_u64_field(&mut out, "protocol_version", u64::from(self.protocol_version), true);
        push_json_u64_field(&mut out, "chain_id", self.chain_id, false);
        push_json_str_field(
            &mut out,
            "signer_address_bech32",
            &self.signer_address_bech32,
            false,
        );
        push_json_str_field(&mut out, "signer_pubkey_hex", &self.signer_pubkey_hex, false);
        push_json_u64_field(
            &mut out,
            "burned_leaf_index",
            u64::from(self.burned_leaf_index),
            false,
        );
        push_json_str_field(&mut out, "digest_hex", &self.digest_hex, false);
        push_json_str_field(&mut out, "signature_hex", &self.signature_hex, false);
        push_json_str_field(&mut out, "response_mac_hex", &self.response_mac_hex, false);
        out.push('}');

        if out.len() > MAX_SIGNER_WIRE_JSON_BYTES {
            return Err(ExternalSignerError::PayloadTooLarge {
                size: out.len(),
                max: MAX_SIGNER_WIRE_JSON_BYTES,
            });
        }
        Ok(out)
    }

    /// Parse canonical wire JSON enforcing `<= 16 KiB` and exact response key schema.
    pub fn from_wire_json(json: &str) -> Result<Self, ExternalSignerError> {
        if json.len() > MAX_SIGNER_WIRE_JSON_BYTES {
            return Err(ExternalSignerError::PayloadTooLarge {
                size: json.len(),
                max: MAX_SIGNER_WIRE_JSON_BYTES,
            });
        }
        let obj = parse_strict_flat_json_object(json)?;
        const EXPECTED_KEYS: &[&str] = &[
            "protocol_version",
            "chain_id",
            "signer_address_bech32",
            "signer_pubkey_hex",
            "burned_leaf_index",
            "digest_hex",
            "signature_hex",
            "response_mac_hex",
        ];
        ensure_exact_key_set(&obj, EXPECTED_KEYS)?;

        let protocol_version = u8::try_from(take_u64(&obj, "protocol_version")?).map_err(|_| {
            ExternalSignerError::InvalidField {
                field: "protocol_version",
                detail: "out of u8 range".into(),
            }
        })?;
        let burned_leaf_index =
            u32::try_from(take_u64(&obj, "burned_leaf_index")?).map_err(|_| {
                ExternalSignerError::InvalidField {
                    field: "burned_leaf_index",
                    detail: "out of u32 range".into(),
                }
            })?;

        Ok(Self {
            protocol_version,
            chain_id: take_u64(&obj, "chain_id")?,
            signer_address_bech32: take_str(&obj, "signer_address_bech32")?,
            signer_pubkey_hex: take_str(&obj, "signer_pubkey_hex")?,
            burned_leaf_index,
            digest_hex: take_str(&obj, "digest_hex")?,
            signature_hex: take_str(&obj, "signature_hex")?,
            response_mac_hex: take_str(&obj, "response_mac_hex")?,
        })
    }

    /// Verify wire integrity (`response_mac_hex`), request binding (`chain_id`, `digest_hex`,
    /// `burned_leaf_index`, `signer_address_bech32`), and full WOTS+ Merkle signature validity
    /// against `request` on the untrusted host side (using ZERO secret material).
    pub fn verify_against_request(
        &self,
        request: &AirGappedSignRequest,
    ) -> Result<OtsSignature, ExternalSignerError> {
        let (tx, expected_digest) = request.validate_and_build_tx()?;
        if self.protocol_version != HARDWARE_SIGNER_PROTOCOL_VERSION {
            return Err(ExternalSignerError::ResponseTampered(format!(
                "unexpected response protocol_version {}",
                self.protocol_version
            )));
        }
        if self.chain_id != request.chain_id {
            return Err(ExternalSignerError::ResponseTampered(format!(
                "response chain_id {} != request chain_id {}",
                self.chain_id, request.chain_id
            )));
        }
        if self.burned_leaf_index != request.expected_leaf_index {
            return Err(ExternalSignerError::ResponseTampered(format!(
                "response leaf {} != requested leaf {}",
                self.burned_leaf_index, request.expected_leaf_index
            )));
        }

        let resp_digest = decode_hex_32(&self.digest_hex, "digest_hex")?;
        if !ct_eq_32(&resp_digest, &expected_digest) {
            return Err(ExternalSignerError::ResponseTampered(
                "response digest_hex does not match request digest".into(),
            ));
        }

        let pk_bytes = decode_hex_vec(&self.signer_pubkey_hex, "signer_pubkey_hex")?;
        if pk_bytes.len() != OTS_PUBKEY_BYTES {
            return Err(ExternalSignerError::ResponseTampered(format!(
                "signer_pubkey_hex decoded to {} bytes (expected {OTS_PUBKEY_BYTES})",
                pk_bytes.len()
            )));
        }
        let pubkey = OtsPublicKey::from_bytes(&pk_bytes)
            .map_err(|e| ExternalSignerError::ResponseTampered(e.to_string()))?;

        let network = network_from_chain_id(self.chain_id).ok_or_else(|| {
            ExternalSignerError::ResponseTampered(format!("unsupported chain_id {}", self.chain_id))
        })?;
        let derived_addr = pubkey.address().to_bech32m(network);
        if self.signer_address_bech32 != derived_addr
            || self.signer_address_bech32 != request.sender_bech32
        {
            return Err(ExternalSignerError::ResponseTampered(
                "signer address mismatch".into(),
            ));
        }

        let sig_bytes = decode_hex_vec(&self.signature_hex, "signature_hex")?;
        let supplied_mac = decode_hex_32(&self.response_mac_hex, "response_mac_hex")?;
        let expected_mac = compute_response_integrity_mac(
            self.protocol_version,
            self.chain_id,
            self.burned_leaf_index,
            &pk_bytes,
            &resp_digest,
            &sig_bytes,
        );
        if !ct_eq_32(&supplied_mac, &expected_mac) {
            return Err(ExternalSignerError::ResponseTampered(
                "response_mac_hex integrity check failed".into(),
            ));
        }

        let sig = OtsSignature::from_bytes(&sig_bytes)
            .map_err(|e| ExternalSignerError::ResponseTampered(e.to_string()))?;
        if sig.leaf_index != self.burned_leaf_index {
            return Err(ExternalSignerError::ResponseTampered(
                "OtsSignature internal leaf_index != burned_leaf_index".into(),
            ));
        }

        let canonical_tx_bytes = tx.canonical_signing_bytes();
        verify_ots_signature(&pubkey, tx.domain, tx.chain_id, &canonical_tx_bytes, &sig)
            .map_err(|e| ExternalSignerError::ResponseTampered(e.to_string()))?;

        Ok(sig)
    }
}

// ============================================================================
// Hardware Signer Boundary Trait & Isolated Software HSM Reference Backend
// ============================================================================

/// Strict isolation boundary for external / air-gapped hardware signers (USB HID, QR, UART,
/// HSM enclave, or offline cold-signing binary).
///
/// Private WOTS+ Merkle seeds MUST NEVER cross this trait boundary.
pub trait HardwareSignerBackend {
    /// Return the signer's 66-byte public key (contains ZERO secret material).
    fn public_key(&self) -> OtsPublicKey;

    /// Return the signer's Bech32m address for its allowed network.
    fn address_bech32(&self) -> String;

    /// Inspect the active hardware-enforced signer policy.
    fn policy(&self) -> &HardwareSignerPolicy;

    /// Last durably burned WOTS+ leaf index (`None` if no leaf has ever been burned).
    fn last_burned_leaf(&self) -> Option<u64>;

    /// Next unused monotonic WOTS+ leaf index tracked by the durable Ring-2 WAL.
    fn next_leaf_index(&self) -> u64;

    /// Cumulative spend (`amount_vern + fee_vern`) signed in the current policy epoch.
    fn epoch_spent_vern(&self) -> u64;

    /// Validate structured request fields, enforce policy + monotonic WAL leaf tracking,
    /// burn the leaf durably, and emit an authenticated [`AirGappedSignResponse`].
    fn sign_request(
        &mut self,
        request: &AirGappedSignRequest,
    ) -> Result<AirGappedSignResponse, ExternalSignerError>;

    /// Execute the full bounded wire-JSON boundary (`<= 16 KiB` request -> response JSON).
    fn handle_wire_json(&mut self, request_json: &str) -> Result<String, ExternalSignerError> {
        let req = AirGappedSignRequest::from_wire_json(request_json)?;
        let resp = self.sign_request(&req)?;
        resp.to_wire_json()
    }
}

/// Reference air-gapped software HSM signer for offline cold signing and regression testing.
///
/// Owns its private `OtsSecretSeed` internally (never exposing it via getters or `Debug`),
/// enforces [`HardwareSignerPolicy`] guardrails, and backs strict monotonic `last_burned_leaf`
/// tracking with Ring-2 [`vernam_persist::OtsWalStore`] (`tmp -> sync_all -> rename -> dir sync_all
/// -> HWM anchor -> read-back CW-MAC verify`).
pub struct IsolatedSoftwareHsmSigner {
    seed: OtsSecretSeed,
    tree: OtsMerkleTree,
    wal: OtsWalStore,
    policy: HardwareSignerPolicy,
    network: Network,
    last_burned_leaf: Option<u64>,
    epoch_spent_vern: u64,
}

impl fmt::Debug for IsolatedSoftwareHsmSigner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("IsolatedSoftwareHsmSigner")
            .field("address", &self.address_bech32())
            .field("policy", &self.policy)
            .field("last_burned_leaf", &self.last_burned_leaf)
            .field("next_leaf_index", &self.wal.next_leaf_index())
            .field("epoch_spent_vern", &self.epoch_spent_vern)
            .field("seed", &"[REDACTED]")
            .finish()
    }
}

impl IsolatedSoftwareHsmSigner {
    /// Initialize or reopen an isolated HSM signer over `wal_dir` using `seed`, `tree_height`,
    /// and a validated [`HardwareSignerPolicy`].
    pub fn open(
        seed: OtsSecretSeed,
        tree_height: u8,
        wal_dir: impl AsRef<Path>,
        policy: HardwareSignerPolicy,
    ) -> Result<Self, ExternalSignerError> {
        let network = policy.validate()?;
        let pub_seed = seed.derive_pub_seed();
        let tree = OtsMerkleTree::from_seed(&seed, pub_seed, tree_height)
            .map_err(|e| ExternalSignerError::CryptoError(e.to_string()))?;

        // Derive a dedicated 32-byte Ring-2 WAL CW-MAC seed from `seed.sk_seed()` and immediately
        // volatile-scrub the stack copy after transferring ownership to `OtsWalStore`.
        let mut wal_key_seed = derive_wal_key_seed(&seed, policy.allowed_chain_id);
        let wal_res = OtsWalStore::open(wal_dir, policy.allowed_chain_id, wal_key_seed);
        zeroize_slice(&mut wal_key_seed);
        let wal = wal_res.map_err(|e| ExternalSignerError::WalPersistenceError(format!("{e:?}")))?;

        let next_leaf = wal.next_leaf_index();
        let last_burned_leaf = next_leaf.checked_sub(1);

        Ok(Self {
            seed,
            tree,
            wal,
            policy,
            network,
            last_burned_leaf,
            epoch_spent_vern: 0,
        })
    }

    /// Generate a brand-new offline keypair and isolated HSM signer backed by `wal_dir`.
    pub fn generate_offline(
        tree_height: u8,
        wal_dir: impl AsRef<Path>,
        policy: HardwareSignerPolicy,
    ) -> Result<Self, ExternalSignerError> {
        let seed = OtsSecretSeed::generate_offline();
        Self::open(seed, tree_height, wal_dir, policy)
    }

    /// Reset the in-memory epoch spend accumulator when rotating to a new consensus epoch.
    pub fn reset_epoch_spend(&mut self) {
        self.epoch_spent_vern = 0;
    }
}

impl HardwareSignerBackend for IsolatedSoftwareHsmSigner {
    fn public_key(&self) -> OtsPublicKey {
        self.tree.public_key()
    }

    fn address_bech32(&self) -> String {
        self.tree.address().to_bech32m(self.network)
    }

    fn policy(&self) -> &HardwareSignerPolicy {
        &self.policy
    }

    fn last_burned_leaf(&self) -> Option<u64> {
        self.last_burned_leaf
    }

    fn next_leaf_index(&self) -> u64 {
        self.wal.next_leaf_index()
    }

    fn epoch_spent_vern(&self) -> u64 {
        self.epoch_spent_vern
    }

    fn sign_request(
        &mut self,
        request: &AirGappedSignRequest,
    ) -> Result<AirGappedSignResponse, ExternalSignerError> {
        // 1. Enforce policy invariants (never blind-sign).
        if self.policy.allow_blind_sign {
            return Err(ExternalSignerError::BlindSignForbidden);
        }

        // 2. Validate structured clear-signing fields and recompute/verify digest_hex.
        let (tx, computed_digest) = request.validate_and_build_tx()?;

        // 3. Enforce policy chain_id before touching spend caps or WAL.
        if tx.chain_id != self.policy.allowed_chain_id {
            return Err(ExternalSignerError::ChainIdMismatch {
                allowed: self.policy.allowed_chain_id,
                requested: tx.chain_id,
            });
        }

        // 4. Verify request sender matches this hardware signer's address.
        if tx.sender != self.tree.address() {
            return Err(ExternalSignerError::AddressMismatch);
        }

        // 5. Enforce single-tx and cumulative epoch spend caps (overflow-safe).
        let total_vern = tx
            .amount
            .checked_add(tx.fee)
            .ok_or(ExternalSignerError::SingleTxCapExceeded {
                total_vern: u64::MAX,
                cap_vern: self.policy.max_single_tx_vern,
            })?;
        if total_vern > self.policy.max_single_tx_vern {
            return Err(ExternalSignerError::SingleTxCapExceeded {
                total_vern,
                cap_vern: self.policy.max_single_tx_vern,
            });
        }
        let projected_epoch = self
            .epoch_spent_vern
            .checked_add(total_vern)
            .ok_or(ExternalSignerError::EpochSpendCapExceeded {
                projected_vern: u64::MAX,
                cap_vern: self.policy.max_epoch_spend_vern,
            })?;
        if projected_epoch > self.policy.max_epoch_spend_vern {
            return Err(ExternalSignerError::EpochSpendCapExceeded {
                projected_vern: projected_epoch,
                cap_vern: self.policy.max_epoch_spend_vern,
            });
        }

        // 6. Enforce strict monotonic leaf tracking BEFORE burning.
        let requested_leaf_u64 = u64::from(request.expected_leaf_index);
        if let Some(last) = self.last_burned_leaf
            && requested_leaf_u64 <= last
        {
            return Err(ExternalSignerError::LeafRegressionOrReplay {
                last_burned: last,
                requested: request.expected_leaf_index,
            });
        }
        let next_leaf = self.wal.next_leaf_index();
        if requested_leaf_u64 < next_leaf {
            return Err(ExternalSignerError::LeafRegressionOrReplay {
                last_burned: next_leaf.saturating_sub(1),
                requested: request.expected_leaf_index,
            });
        }
        if requested_leaf_u64 != next_leaf {
            return Err(ExternalSignerError::LeafIndexMismatch {
                expected_next: next_leaf,
                requested: request.expected_leaf_index,
            });
        }
        let max_leaves = self.tree.public_key().max_signatures();
        if next_leaf >= u64::from(max_leaves) {
            return Err(ExternalSignerError::TreeExhausted { max_leaves });
        }

        // 7. Durably burn the one-time leaf in Ring-2 OtsWalStore BEFORE computing any WOTS+ chain!
        let one_time_leaf = self
            .wal
            .burn_leaf_and_fsync(computed_digest, AuthTier::OtsHash.to_u8())
            .map_err(|e| ExternalSignerError::WalPersistenceError(format!("{e:?}")))?;
        let burned_idx_u64 = one_time_leaf.leaf_index();
        let burned_leaf_index = u32::try_from(burned_idx_u64)
            .map_err(|_| ExternalSignerError::TreeExhausted { max_leaves })?;

        // Update monotonic tracker immediately after durable WAL burn.
        self.last_burned_leaf = Some(burned_idx_u64);

        // 8. Sign canonical UnsignedTx bytes by consuming the linear `OneTimeOtsLeaf`.
        let canonical_tx_bytes = tx.canonical_signing_bytes();
        let sig = self
            .tree
            .sign_with_verified_leaf(
                &self.seed,
                one_time_leaf,
                tx.domain,
                tx.chain_id,
                &canonical_tx_bytes,
            )
            .map_err(|e| ExternalSignerError::CryptoError(e.to_string()))?;

        self.epoch_spent_vern = projected_epoch;

        let pk_bytes = self.tree.public_key().to_bytes();
        let sig_bytes = sig.to_bytes();
        let resp_mac = compute_response_integrity_mac(
            HARDWARE_SIGNER_PROTOCOL_VERSION,
            tx.chain_id,
            burned_leaf_index,
            &pk_bytes,
            &computed_digest,
            &sig_bytes,
        );

        Ok(AirGappedSignResponse {
            protocol_version: HARDWARE_SIGNER_PROTOCOL_VERSION,
            chain_id: tx.chain_id,
            signer_address_bech32: self.address_bech32(),
            signer_pubkey_hex: encode_hex(&pk_bytes),
            burned_leaf_index,
            digest_hex: encode_hex(&computed_digest),
            signature_hex: encode_hex(&sig_bytes),
            response_mac_hex: encode_hex(&resp_mac),
        })
    }
}

// ============================================================================
// Digest, Domain Mapping, Hex & Strict Zero-Dependency Canonical JSON Helpers
// ============================================================================

/// Compute the deterministic structured signing digest bound to `protocol_version`,
/// `expected_leaf_index`, and the canonical 138-byte [`UnsignedTx`].
pub fn compute_structured_signing_digest(
    protocol_version: u8,
    expected_leaf_index: u32,
    tx: &UnsignedTx,
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(HW_DIGEST_DOMAIN_V1);
    h.update(&[protocol_version]);
    h.update(&expected_leaf_index.to_be_bytes());
    h.update(&tx.canonical_signing_bytes());
    h.finalize()
}

fn compute_response_integrity_mac(
    protocol_version: u8,
    chain_id: u64,
    burned_leaf_index: u32,
    pubkey_bytes: &[u8],
    digest: &[u8; 32],
    sig_bytes: &[u8],
) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(HW_RESPONSE_MAC_DOMAIN_V1);
    h.update(&[protocol_version]);
    h.update(&chain_id.to_be_bytes());
    h.update(&burned_leaf_index.to_be_bytes());
    h.update(&(pubkey_bytes.len() as u64).to_be_bytes());
    h.update(pubkey_bytes);
    h.update(digest);
    h.update(&(sig_bytes.len() as u64).to_be_bytes());
    h.update(sig_bytes);
    h.finalize()
}

fn derive_wal_key_seed(seed: &OtsSecretSeed, chain_id: u64) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(HW_WAL_SEED_DOMAIN_V1);
    h.update(&chain_id.to_be_bytes());
    h.update(seed.sk_seed());
    h.finalize()
}

fn network_from_chain_id(chain_id: u64) -> Option<Network> {
    if chain_id == Network::Mainnet.chain_id() {
        Some(Network::Mainnet)
    } else if chain_id == Network::Testnet.chain_id() {
        Some(Network::Testnet)
    } else {
        None
    }
}

fn tx_kind_from_domain(domain: TxDomain) -> Result<&'static str, ExternalSignerError> {
    match domain {
        TxDomain::Express => Ok("express"),
        TxDomain::Shielded => Ok("shielded"),
        TxDomain::KeyRotate => Ok("key_rotate"),
        TxDomain::ValidatorConsensus => Ok("validator_consensus"),
        TxDomain::PopCommitment => Ok("pop_commitment"),
        other => Err(ExternalSignerError::InvalidField {
            field: "tx_kind",
            detail: format!("tx domain {other:?} is not supported over air-gapped signer wire"),
        }),
    }
}

fn domain_from_tx_kind(kind: &str) -> Result<TxDomain, ExternalSignerError> {
    match kind {
        "express" => Ok(TxDomain::Express),
        "shielded" => Ok(TxDomain::Shielded),
        "key_rotate" => Ok(TxDomain::KeyRotate),
        "validator_consensus" => Ok(TxDomain::ValidatorConsensus),
        "pop_commitment" => Ok(TxDomain::PopCommitment),
        other => Err(ExternalSignerError::InvalidField {
            field: "tx_kind",
            detail: format!("unrecognized tx_kind '{other}'"),
        }),
    }
}

fn is_forbidden_control_or_bidi(ch: char) -> bool {
    ch.is_control()
        || matches!(
            ch,
            '\u{061C}'
                | '\u{200E}'
                | '\u{200F}'
                | '\u{202A}'..='\u{202E}'
                | '\u{2066}'..='\u{2069}'
        )
}

fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn decode_hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None, // Strict lowercase canonical hex only
    }
}

fn decode_hex_vec(s: &str, field: &'static str) -> Result<Vec<u8>, ExternalSignerError> {
    let bytes = s.as_bytes();
    if bytes.is_empty() || bytes.len() % 2 != 0 {
        return Err(ExternalSignerError::InvalidField {
            field,
            detail: "hex string must be non-empty with even length".into(),
        });
    }
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks_exact(2) {
        let hi = decode_hex_nibble(pair[0]).ok_or_else(|| ExternalSignerError::InvalidField {
            field,
            detail: "non-canonical or invalid hex character (lowercase hex required)".into(),
        })?;
        let lo = decode_hex_nibble(pair[1]).ok_or_else(|| ExternalSignerError::InvalidField {
            field,
            detail: "non-canonical or invalid hex character (lowercase hex required)".into(),
        })?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn decode_hex_32(s: &str, field: &'static str) -> Result<[u8; 32], ExternalSignerError> {
    if s.len() != 64 {
        return Err(ExternalSignerError::InvalidField {
            field,
            detail: format!("expected 64 lowercase hex chars, got {}", s.len()),
        });
    }
    let vec = decode_hex_vec(s, field)?;
    let mut out = [0u8; 32];
    out.copy_from_slice(&vec);
    Ok(out)
}

fn push_json_escaped_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn push_json_str_field(out: &mut String, key: &str, val: &str, first: bool) {
    if !first {
        out.push(',');
    }
    push_json_escaped_str(out, key);
    out.push(':');
    push_json_escaped_str(out, val);
}

fn push_json_u64_field(out: &mut String, key: &str, val: u64, first: bool) {
    if !first {
        out.push(',');
    }
    push_json_escaped_str(out, key);
    out.push(':');
    out.push_str(&val.to_string());
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum FlatJsonValue {
    Str(String),
    U64(u64),
}

struct StrictFlatJsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> StrictFlatJsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn expect(&mut self, expected: u8) -> Result<(), ExternalSignerError> {
        match self.peek() {
            Some(b) if b == expected => {
                self.pos += 1;
                Ok(())
            }
            other => Err(ExternalSignerError::InvalidWireJson(format!(
                "expected '{}' at byte {}, got {:?}",
                expected as char, self.pos, other
            ))),
        }
    }

    fn parse_string(&mut self) -> Result<String, ExternalSignerError> {
        self.expect(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self
                    .peek()
                    .ok_or_else(|| ExternalSignerError::InvalidWireJson("unterminated escape".into()))?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    other => {
                        return Err(ExternalSignerError::InvalidWireJson(format!(
                            "forbidden escape sequence '\\{}' in wire JSON",
                            other as char
                        )));
                    }
                }
            } else if b < 0x20 || b == 0x7F {
                return Err(ExternalSignerError::InvalidWireJson(format!(
                    "control byte 0x{b:02x} forbidden in wire JSON string"
                )));
            } else if b < 0x80 {
                out.push(b as char);
                self.pos += 1;
            } else {
                let tail = std::str::from_utf8(&self.bytes[self.pos..]).map_err(|_| {
                    ExternalSignerError::InvalidWireJson("invalid UTF-8 in wire JSON".into())
                })?;
                let ch = tail.chars().next().ok_or_else(|| {
                    ExternalSignerError::InvalidWireJson("unexpected UTF-8 EOF".into())
                })?;
                if is_forbidden_control_or_bidi(ch) {
                    return Err(ExternalSignerError::InvalidWireJson(
                        "forbidden control/BiDi character in wire JSON".into(),
                    ));
                }
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err(ExternalSignerError::InvalidWireJson(
            "unterminated JSON string".into(),
        ))
    }

    fn parse_u64(&mut self) -> Result<u64, ExternalSignerError> {
        let start = self.pos;
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(ExternalSignerError::InvalidWireJson(
                        "leading zero forbidden in canonical JSON integer".into(),
                    ));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => {
                return Err(ExternalSignerError::InvalidWireJson(format!(
                    "expected unsigned integer at byte {}",
                    self.pos
                )));
            }
        }
        let slice = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| {
            ExternalSignerError::InvalidWireJson("invalid UTF-8 in integer".into())
        })?;
        slice.parse::<u64>().map_err(|_| {
            ExternalSignerError::InvalidWireJson(format!("u64 overflow for '{slice}'"))
        })
    }

    fn parse_object(mut self) -> Result<BTreeMap<String, FlatJsonValue>, ExternalSignerError> {
        self.skip_ws();
        self.expect(b'{')?;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.skip_ws();
            if self.pos != self.bytes.len() {
                return Err(ExternalSignerError::InvalidWireJson(
                    "trailing bytes after JSON object".into(),
                ));
            }
            return Ok(map);
        }

        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect(b':')?;
            self.skip_ws();
            let val = match self.peek() {
                Some(b'"') => FlatJsonValue::Str(self.parse_string()?),
                Some(b'0'..=b'9') => FlatJsonValue::U64(self.parse_u64()?),
                other => {
                    return Err(ExternalSignerError::InvalidWireJson(format!(
                        "unsupported JSON value starting with {:?} at byte {}",
                        other, self.pos
                    )));
                }
            };
            if map.insert(key.clone(), val).is_some() {
                return Err(ExternalSignerError::InvalidWireJson(format!(
                    "duplicate JSON key '{key}'"
                )));
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                other => {
                    return Err(ExternalSignerError::InvalidWireJson(format!(
                        "expected ',' or '}}' at byte {}, got {:?}",
                        self.pos, other
                    )));
                }
            }
        }

        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(ExternalSignerError::InvalidWireJson(
                "trailing bytes after JSON object".into(),
            ));
        }
        Ok(map)
    }
}

fn parse_strict_flat_json_object(
    json: &str,
) -> Result<BTreeMap<String, FlatJsonValue>, ExternalSignerError> {
    StrictFlatJsonParser::new(json).parse_object()
}

fn ensure_exact_key_set(
    map: &BTreeMap<String, FlatJsonValue>,
    expected: &[&str],
) -> Result<(), ExternalSignerError> {
    for &key in expected {
        if !map.contains_key(key) {
            return Err(ExternalSignerError::InvalidWireJson(format!(
                "missing required JSON field '{key}'"
            )));
        }
    }
    for key in map.keys() {
        if !expected.contains(&key.as_str()) {
            return Err(ExternalSignerError::InvalidWireJson(format!(
                "unexpected unknown JSON field '{key}'"
            )));
        }
    }
    Ok(())
}

fn take_u64(
    map: &BTreeMap<String, FlatJsonValue>,
    field: &'static str,
) -> Result<u64, ExternalSignerError> {
    match map.get(field) {
        Some(FlatJsonValue::U64(v)) => Ok(*v),
        _ => Err(ExternalSignerError::InvalidField {
            field,
            detail: "expected unsigned JSON integer".into(),
        }),
    }
}

fn take_str(
    map: &BTreeMap<String, FlatJsonValue>,
    field: &'static str,
) -> Result<String, ExternalSignerError> {
    match map.get(field) {
        Some(FlatJsonValue::Str(s)) => Ok(s.clone()),
        _ => Err(ExternalSignerError::InvalidField {
            field,
            detail: "expected JSON string".into(),
        }),
    }
}

// ============================================================================
// Regression Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

    struct TempTestDir(PathBuf);

    impl TempTestDir {
        fn new(tag: &str) -> Self {
            let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "vernam_hw_signer_{tag}_{}_{}",
                std::process::id(),
                seq
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).expect("create temp dir");
            Self(dir)
        }
    }

    impl Drop for TempTestDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn deterministic_seed(tag: u8) -> OtsSecretSeed {
        OtsSecretSeed::from_master_seed(&[tag; 32])
    }

    fn recipient_addr(tag: u8) -> VernamAddress {
        VernamAddress::from_bytes([tag; 32])
    }

    #[test]
    fn test_valid_airgapped_signing_wire_roundtrip_and_wal_persistence() {
        let dir = TempTestDir::new("valid");
        let policy = HardwareSignerPolicy::new(Network::Mainnet.chain_id(), 5_000, 12_000).unwrap();

        let (signer_addr, req0, resp0_json) = {
            let mut signer =
                IsolatedSoftwareHsmSigner::open(deterministic_seed(0x11), 4, &dir.0, policy.clone())
                    .expect("open signer");
            assert_eq!(signer.last_burned_leaf(), None);
            assert_eq!(signer.next_leaf_index(), 0);
            assert!(format!("{signer:?}").contains("REDACTED"));

            let tx0 = UnsignedTx::express(
                Network::Mainnet,
                signer.public_key().address(),
                recipient_addr(0x22),
                4_000,
                500,
                1,
                100_000,
            );
            let req0 = AirGappedSignRequest::from_unsigned_tx(&tx0, 0).unwrap();
            let req0_json = req0.to_wire_json().unwrap();
            assert!(req0_json.len() <= MAX_SIGNER_WIRE_JSON_BYTES);

            // Roundtrip over the canonical wire-JSON boundary.
            let resp0_json = signer.handle_wire_json(&req0_json).expect("sign leaf 0");
            assert!(resp0_json.len() <= MAX_SIGNER_WIRE_JSON_BYTES);
            assert_eq!(signer.last_burned_leaf(), Some(0));
            assert_eq!(signer.next_leaf_index(), 1);
            assert_eq!(signer.epoch_spent_vern(), 4_500);
            (signer.public_key().address(), req0, resp0_json)
        };

        // Untrusted host parses and cryptographically verifies response without any secret key.
        let resp0 = AirGappedSignResponse::from_wire_json(&resp0_json).unwrap();
        let sig0 = resp0
            .verify_against_request(&req0)
            .expect("WOTS+ Merkle signature must verify on host");
        assert_eq!(sig0.leaf_index, 0);

        // Reopen signer from Ring-2 OtsWalStore: monotonic leaf state persists across restarts!
        let mut reopened =
            IsolatedSoftwareHsmSigner::open(deterministic_seed(0x11), 4, &dir.0, policy).unwrap();
        assert_eq!(reopened.last_burned_leaf(), Some(0));
        assert_eq!(reopened.next_leaf_index(), 1);

        let tx1 = UnsignedTx::express(
            Network::Mainnet,
            signer_addr,
            recipient_addr(0x33),
            1_000,
            100,
            2,
            100_005,
        );
        let req1 = AirGappedSignRequest::from_unsigned_tx(&tx1, 1).unwrap();
        let resp1 = reopened.sign_request(&req1).expect("sign leaf 1");
        assert_eq!(resp1.burned_leaf_index, 1);
        resp1
            .verify_against_request(&req1)
            .expect("second signature verifies");
    }

    #[test]
    fn test_blind_sign_rejection() {
        let dir = TempTestDir::new("blind");

        // 1. Policy with allow_blind_sign = true is refused at initialization.
        let bad_policy = HardwareSignerPolicy {
            allowed_chain_id: Network::Mainnet.chain_id(),
            max_single_tx_vern: 10_000,
            max_epoch_spend_vern: 50_000,
            allow_blind_sign: true,
        };
        assert_eq!(
            IsolatedSoftwareHsmSigner::open(deterministic_seed(0x21), 4, &dir.0, bad_policy)
                .unwrap_err(),
            ExternalSignerError::BlindSignForbidden
        );

        // 2. Valid signer rejects explicit "blind" tx_kind and omitted display fields without
        // burning any OTS leaf!
        let policy =
            HardwareSignerPolicy::new(Network::Mainnet.chain_id(), 10_000, 50_000).unwrap();
        let mut signer =
            IsolatedSoftwareHsmSigner::open(deterministic_seed(0x21), 4, &dir.0, policy).unwrap();

        let tx = UnsignedTx::express(
            Network::Mainnet,
            signer.public_key().address(),
            recipient_addr(0x44),
            100,
            10,
            1,
            500,
        );
        let mut blind_req = AirGappedSignRequest::from_unsigned_tx(&tx, 0).unwrap();
        blind_req.tx_kind = "blind".to_string();
        assert_eq!(
            signer.sign_request(&blind_req).unwrap_err(),
            ExternalSignerError::BlindSignForbidden
        );

        let mut empty_recipient_req = AirGappedSignRequest::from_unsigned_tx(&tx, 0).unwrap();
        empty_recipient_req.recipient_bech32.clear();
        assert_eq!(
            signer.sign_request(&empty_recipient_req).unwrap_err(),
            ExternalSignerError::BlindSignForbidden
        );

        // Zero leaves burned on rejected blind requests.
        assert_eq!(signer.last_burned_leaf(), None);
        assert_eq!(signer.next_leaf_index(), 0);
    }

    #[test]
    fn test_wrong_chain_id_and_network_label_rejection() {
        let dir = TempTestDir::new("chain");
        let policy =
            HardwareSignerPolicy::new(Network::Mainnet.chain_id(), 10_000, 50_000).unwrap();
        let mut signer =
            IsolatedSoftwareHsmSigner::open(deterministic_seed(0x31), 4, &dir.0, policy).unwrap();

        // Testnet request sent to a Mainnet-pinned hardware signer must fail closed.
        let testnet_tx = UnsignedTx::express(
            Network::Testnet,
            signer.public_key().address(),
            recipient_addr(0x55),
            500,
            25,
            1,
            999,
        );
        let testnet_req = AirGappedSignRequest::from_unsigned_tx(&testnet_tx, 0).unwrap();
        assert_eq!(
            signer.sign_request(&testnet_req).unwrap_err(),
            ExternalSignerError::ChainIdMismatch {
                allowed: Network::Mainnet.chain_id(),
                requested: Network::Testnet.chain_id(),
            }
        );

        // Mainnet chain_id with spoofed network_label "testnet" must also fail closed.
        let mainnet_tx = UnsignedTx::express(
            Network::Mainnet,
            signer.public_key().address(),
            recipient_addr(0x55),
            500,
            25,
            1,
            999,
        );
        let mut spoofed_label = AirGappedSignRequest::from_unsigned_tx(&mainnet_tx, 0).unwrap();
        spoofed_label.network_label = "testnet".to_string();
        assert_eq!(
            signer.sign_request(&spoofed_label).unwrap_err(),
            ExternalSignerError::NetworkLabelMismatch {
                expected: "mainnet".to_string(),
                got: "testnet".to_string(),
            }
        );
        assert_eq!(signer.next_leaf_index(), 0);
    }

    #[test]
    fn test_single_tx_and_epoch_spend_cap_rejection() {
        let dir = TempTestDir::new("caps");
        let policy = HardwareSignerPolicy::new(Network::Mainnet.chain_id(), 1_000, 1_500).unwrap();
        let mut signer =
            IsolatedSoftwareHsmSigner::open(deterministic_seed(0x41), 4, &dir.0, policy).unwrap();
        let sender = signer.public_key().address();

        // Single tx cap exceeded (amount 950 + fee 100 = 1050 > 1000).
        let over_single = UnsignedTx::express(
            Network::Mainnet,
            sender,
            recipient_addr(0x66),
            950,
            100,
            1,
            1_000,
        );
        let req_over = AirGappedSignRequest::from_unsigned_tx(&over_single, 0).unwrap();
        assert_eq!(
            signer.sign_request(&req_over).unwrap_err(),
            ExternalSignerError::SingleTxCapExceeded {
                total_vern: 1_050,
                cap_vern: 1_000,
            }
        );
        assert_eq!(signer.next_leaf_index(), 0);

        // First tx within cap (900 + 50 = 950 <= 1000) succeeds.
        let tx0 = UnsignedTx::express(
            Network::Mainnet,
            sender,
            recipient_addr(0x66),
            900,
            50,
            1,
            1_000,
        );
        let req0 = AirGappedSignRequest::from_unsigned_tx(&tx0, 0).unwrap();
        signer.sign_request(&req0).expect("within single + epoch cap");
        assert_eq!(signer.epoch_spent_vern(), 950);

        // Second tx fits single cap (550 + 50 = 600 <= 1000) but exceeds epoch cap (950 + 600 = 1550 > 1500)!
        let tx1 = UnsignedTx::express(
            Network::Mainnet,
            sender,
            recipient_addr(0x66),
            550,
            50,
            2,
            1_000,
        );
        let req1 = AirGappedSignRequest::from_unsigned_tx(&tx1, 1).unwrap();
        assert_eq!(
            signer.sign_request(&req1).unwrap_err(),
            ExternalSignerError::EpochSpendCapExceeded {
                projected_vern: 1_550,
                cap_vern: 1_500,
            }
        );
        assert_eq!(signer.next_leaf_index(), 1);
    }

    #[test]
    fn test_leaf_regression_and_replay_rejection() {
        let dir = TempTestDir::new("replay");
        let policy =
            HardwareSignerPolicy::new(Network::Mainnet.chain_id(), 10_000, 50_000).unwrap();
        let mut signer =
            IsolatedSoftwareHsmSigner::open(deterministic_seed(0x51), 4, &dir.0, policy.clone())
                .unwrap();
        let sender = signer.public_key().address();

        // Burn leaf 0 and leaf 1 cleanly.
        for leaf in 0..2u32 {
            let tx = UnsignedTx::express(
                Network::Mainnet,
                sender,
                recipient_addr(0x77),
                100,
                10,
                u64::from(leaf) + 1,
                5_000,
            );
            let req = AirGappedSignRequest::from_unsigned_tx(&tx, leaf).unwrap();
            signer.sign_request(&req).unwrap();
        }
        assert_eq!(signer.last_burned_leaf(), Some(1));
        assert_eq!(signer.next_leaf_index(), 2);

        // Attempt to replay leaf 1 or regress to leaf 0 in-session: strictly rejected!
        for stale_leaf in [0u32, 1u32] {
            let tx = UnsignedTx::express(
                Network::Mainnet,
                sender,
                recipient_addr(0x88),
                200,
                10,
                99,
                5_000,
            );
            let stale_req = AirGappedSignRequest::from_unsigned_tx(&tx, stale_leaf).unwrap();
            assert_eq!(
                signer.sign_request(&stale_req).unwrap_err(),
                ExternalSignerError::LeafRegressionOrReplay {
                    last_burned: 1,
                    requested: stale_leaf,
                }
            );
        }

        // Skipping ahead to leaf 5 is also rejected (must match monotonic next leaf 2).
        let skip_tx = UnsignedTx::express(
            Network::Mainnet,
            sender,
            recipient_addr(0x88),
            200,
            10,
            100,
            5_000,
        );
        let skip_req = AirGappedSignRequest::from_unsigned_tx(&skip_tx, 5).unwrap();
        assert_eq!(
            signer.sign_request(&skip_req).unwrap_err(),
            ExternalSignerError::LeafIndexMismatch {
                expected_next: 2,
                requested: 5,
            }
        );

        // Drop and reopen from WAL: leaf 0 and leaf 1 replay MUST STILL be rejected after restart!
        drop(signer);
        let mut reopened =
            IsolatedSoftwareHsmSigner::open(deterministic_seed(0x51), 4, &dir.0, policy).unwrap();
        let replay_tx = UnsignedTx::express(
            Network::Mainnet,
            sender,
            recipient_addr(0x88),
            200,
            10,
            101,
            5_000,
        );
        let replay_req = AirGappedSignRequest::from_unsigned_tx(&replay_tx, 1).unwrap();
        assert_eq!(
            reopened.sign_request(&replay_req).unwrap_err(),
            ExternalSignerError::LeafRegressionOrReplay {
                last_burned: 1,
                requested: 1,
            }
        );
    }

    #[test]
    fn test_wire_tamper_and_payload_bound_rejection() {
        let dir = TempTestDir::new("tamper");
        let policy =
            HardwareSignerPolicy::new(Network::Mainnet.chain_id(), 10_000, 50_000).unwrap();
        let mut signer =
            IsolatedSoftwareHsmSigner::open(deterministic_seed(0x61), 4, &dir.0, policy).unwrap();

        let tx = UnsignedTx::express(
            Network::Mainnet,
            signer.public_key().address(),
            recipient_addr(0x99),
            500,
            25,
            1,
            10_000,
        );
        let req = AirGappedSignRequest::from_unsigned_tx(&tx, 0).unwrap();

        // 1. Tamper `amount_vern` in wire JSON without recomputing `digest_hex`: caught by DigestMismatch!
        let mut tampered_req = req.clone();
        tampered_req.amount_vern = 9_999;
        let tampered_json = tampered_req.to_wire_json().unwrap();
        assert!(matches!(
            signer.handle_wire_json(&tampered_json),
            Err(ExternalSignerError::DigestMismatch { .. })
        ));
        assert_eq!(signer.next_leaf_index(), 0);

        // 2. Oversized > 16 KiB JSON payload rejected BEFORE parsing!
        let huge = format!("{{\"pad\":\"{}\"}}", "a".repeat(MAX_SIGNER_WIRE_JSON_BYTES));
        assert!(matches!(
            AirGappedSignRequest::from_wire_json(&huge),
            Err(ExternalSignerError::PayloadTooLarge { .. })
        ));
        assert!(matches!(
            AirGappedSignResponse::from_wire_json(&huge),
            Err(ExternalSignerError::PayloadTooLarge { .. })
        ));

        // 3. Duplicate JSON key and unknown extra key strictly rejected.
        let valid_json = req.to_wire_json().unwrap();
        let dup_json = valid_json.replacen("\"chain_id\":1", "\"chain_id\":1,\"chain_id\":1", 1);
        assert!(matches!(
            AirGappedSignRequest::from_wire_json(&dup_json),
            Err(ExternalSignerError::InvalidWireJson(_))
        ));
        let extra_json = valid_json.replacen('}', ",\"evil\":1}", 1);
        assert!(matches!(
            AirGappedSignRequest::from_wire_json(&extra_json),
            Err(ExternalSignerError::InvalidWireJson(_))
        ));

        // 4. Sign legitimately, then tamper with response MAC or signature byte on the wire!
        let resp = signer.sign_request(&req).unwrap();
        let mut bad_mac_resp = resp.clone();
        bad_mac_resp.response_mac_hex = "00".repeat(32);
        assert!(matches!(
            bad_mac_resp.verify_against_request(&req),
            Err(ExternalSignerError::ResponseTampered(_))
        ));

        // Even if an attacker recomputes response_mac_hex after flipping a signature byte,
        // full WOTS+ Merkle signature verification catches the forgery!
        let mut bad_sig_bytes = decode_hex_vec(&resp.signature_hex, "signature_hex").unwrap();
        bad_sig_bytes[50] ^= 0x01;
        let pk_bytes = decode_hex_vec(&resp.signer_pubkey_hex, "signer_pubkey_hex").unwrap();
        let digest = decode_hex_32(&resp.digest_hex, "digest_hex").unwrap();
        let forged_mac = compute_response_integrity_mac(
            resp.protocol_version,
            resp.chain_id,
            resp.burned_leaf_index,
            &pk_bytes,
            &digest,
            &bad_sig_bytes,
        );
        let mut forged_resp = resp;
        forged_resp.signature_hex = encode_hex(&bad_sig_bytes);
        forged_resp.response_mac_hex = encode_hex(&forged_mac);
        assert!(matches!(
            forged_resp.verify_against_request(&req),
            Err(ExternalSignerError::ResponseTampered(_))
        ));
    }
}
