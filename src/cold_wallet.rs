//! 100% Air-Gapped Cold-Wallet Workflow, Watch-Only Wallets, and Transferable TX Envelopes
//! for Vernam (`VRNM`).
//!
//! Zero external crates, zero `unsafe` code.
//!
//! # End-to-End Air-Gapped Flow
//! 1. **Offline Keygen (air-gapped machine, 0 network)**:
//!    - [`airgapped_keygen_ots`] or [`airgapped_keygen_hybrid`] generates keys using hardware QRNG /
//!      OS entropy, creates `OtsKeystoreWal` (+ `UssWalBook` in Hybrid mode), writes
//!      `watch_only.json` (zero spend secrets!), and exports per-verifier `UssVerifierExportBundle`
//!      files so each validator receives ONLY its own independent Pure-IT share.
//!    - Prints the deterministic `vrnm1...` address — ready to receive funds immediately!
//! 2. **Online Watch-Only Preparation (online machine, 0 spend secrets)**:
//!    - [`WatchOnlyWallet::load_json`] imports `watch_only.json` and builds an [`UnsignedTxFile`]
//!      containing the canonical [`UnsignedTx`] plus the on-chain `min_unused_leaf` high-water mark.
//! 3. **Offline Air-Gapped Signing (air-gapped machine, 0 network)**:
//!    - [`airgapped_sign_tx_file`] / [`airgapped_sign_hybrid_tx_file`] loads `unsigned_tx.json`,
//!      runs the backup-restore fast-forward guard, WAL-burns the leaf (`fsync` BEFORE emit), and
//!      writes a self-authenticating [`SignedTxFile`] (`signed_tx.json`).
//! 4. **Untrusted Online Broadcast & Universal Verification**:
//!    - Any online node broadcasts `signed_tx.json`. Even a 100% malicious RPC node cannot alter
//!      recipient/amount/fee/nonce, replay the leaf, or steal future funds.

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};

use crate::address::{Network, VernamAddress};
use crate::ots_session::{SessionDelegationCert, SessionDelegationHeader, SessionLane};
use crate::ots_sig::{
    AuthTier, OtsError, OtsPublicKey, SignedTx, UnsignedTx,
};
use crate::ots_wal::OtsKeystoreWal;
use crate::uss_it::{UssParams, UssVerifierShare, UssWalBook};

// ============================================================================
// Hex & Minimal JSON Helpers (Zero External Crates)
// ============================================================================

fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn hex_to_bytes(hex: &str) -> Result<Vec<u8>, OtsError> {
    let trimmed = hex.trim().strip_prefix("0x").unwrap_or(hex.trim());
    let raw = trimmed.as_bytes();
    if !raw.len().is_multiple_of(2) {
        return Err(OtsError::InvalidEncoding("odd hex length".into()));
    }
    let mut out = Vec::with_capacity(raw.len() / 2);
    for pair in raw.chunks_exact(2) {
        let hi = nibble(pair[0])?;
        let lo = nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

#[inline]
fn nibble(b: u8) -> Result<u8, OtsError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(OtsError::InvalidEncoding("invalid hex character".into())),
    }
}

fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

fn extract_json_str(json: &str, key: &str) -> Option<String> {
    let needle = format!("\"{key}\"");
    let pos = json.find(&needle)?;
    let rest = json[pos + needle.len()..].trim_start();
    let rest = rest.strip_prefix(':')?.trim_start();
    let rest = rest.strip_prefix('"')?;
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(c) = chars.next() {
        if c == '"' {
            return Some(out);
        }
        if c == '\\' {
            match chars.next()? {
                '"' => out.push('"'),
                '\\' => out.push('\\'),
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                't' => out.push('\t'),
                other => out.push(other),
            }
        } else {
            out.push(c);
        }
    }
    None
}

fn extract_json_u64(json: &str, key: &str) -> Option<u64> {
    let needle = format!("\"{key}\"");
    let pos = json.find(&needle)?;
    let rest = json[pos + needle.len()..].trim_start();
    let rest = rest.strip_prefix(':')?.trim_start();
    let end = rest
        .bytes()
        .take_while(|b| b.is_ascii_digit())
        .count();
    if end == 0 {
        return None;
    }
    rest[..end].parse::<u64>().ok()
}

fn write_file_atomic(path: &Path, content: &[u8], owner_only: bool) -> Result<(), OtsError> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    let tmp = path.with_extension(format!("tmp.{}", std::process::id()));
    let mut opts = OpenOptions::new();
    opts.write(true).create(true).truncate(true);
    #[cfg(unix)]
    opts.mode(if owner_only { 0o600 } else { 0o644 });
    let mut f = opts.open(&tmp)?;
    f.write_all(content)?;
    f.sync_all()?;
    drop(f);
    fs::rename(&tmp, path)?;
    #[cfg(unix)]
    if owner_only {
        fs::set_permissions(path, fs::Permissions::from_mode(0o600))?;
    }
    Ok(())
}

// ============================================================================
// Watch-Only Wallet (Online Machine — ZERO Spend Keys)
// ============================================================================

/// Watch-only public wallet profile safe to keep on an internet-connected machine.
///
/// Structurally incapable of holding `sk_seed`, `sk_prf`, or USS signing polynomials!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WatchOnlyWallet {
    pub name: String,
    pub network: Network,
    pub auth_tier: AuthTier,
    pub address: VernamAddress,
    pub pubkey: OtsPublicKey,
    /// Optional domain-isolated view key for shielded scanning (grants ZERO spend rights).
    pub view_key: Option<[u8; 32]>,
    pub node_url: String,
}

impl WatchOnlyWallet {
    /// Serialize to portable JSON (`watch_only.json`).
    pub fn to_json_string(&self) -> String {
        let vk_field = match &self.view_key {
            Some(vk) => format!("\"{}\"", bytes_to_hex(vk)),
            None => "null".to_string(),
        };
        format!(
            concat!(
                "{{\n",
                "  \"format\": \"vernam-watch-only-v1\",\n",
                "  \"name\": \"{}\",\n",
                "  \"network\": \"{}\",\n",
                "  \"auth_tier\": {},\n",
                "  \"threat_model\": \"{}\",\n",
                "  \"address\": \"{}\",\n",
                "  \"pubkey_hex\": \"{}\",\n",
                "  \"tree_height\": {},\n",
                "  \"total_leaves\": {},\n",
                "  \"view_key_hex\": {},\n",
                "  \"node_url\": \"{}\"\n",
                "}}\n"
            ),
            escape_json(&self.name),
            self.network,
            self.auth_tier.to_u8(),
            escape_json(self.auth_tier.threat_model_label()),
            self.address.to_bech32m(self.network),
            bytes_to_hex(&self.pubkey.to_bytes()),
            self.pubkey.tree_height,
            self.pubkey.max_signatures(),
            vk_field,
            escape_json(&self.node_url),
        )
    }

    /// Parse and cryptographically verify that `pubkey_hex` hashes to `address`.
    pub fn from_json_str(json: &str) -> Result<Self, OtsError> {
        let name = extract_json_str(json, "name")
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'name'".into()))?;
        let addr_str = extract_json_str(json, "address")
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'address'".into()))?;
        let (network, address) = VernamAddress::from_bech32m(&addr_str)?;
        let pk_hex = extract_json_str(json, "pubkey_hex")
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'pubkey_hex'".into()))?;
        let pk_bytes = hex_to_bytes(&pk_hex)?;
        let pubkey = OtsPublicKey::from_bytes(&pk_bytes)?;
        if pubkey.address() != address {
            return Err(OtsError::AddressMismatch);
        }
        let tier_u8 = extract_json_u64(json, "auth_tier").unwrap_or(AuthTier::OtsHash as u64) as u8;
        let auth_tier = AuthTier::from_u8(tier_u8)
            .ok_or_else(|| OtsError::InvalidEncoding("invalid 'auth_tier'".into()))?;
        let view_key = match extract_json_str(json, "view_key_hex") {
            Some(hex) if !hex.is_empty() => {
                let raw = hex_to_bytes(&hex)?;
                if raw.len() != 32 {
                    return Err(OtsError::InvalidEncoding("view_key_hex must be 32 bytes".into()));
                }
                let mut arr = [0u8; 32];
                arr.copy_from_slice(&raw);
                Some(arr)
            }
            _ => None,
        };
        let node_url = extract_json_str(json, "node_url")
            .unwrap_or_else(|| "http://127.0.0.1:8080".to_string());
        Ok(Self {
            name,
            network,
            auth_tier,
            address,
            pubkey,
            view_key,
            node_url,
        })
    }

    /// Persist watch-only wallet JSON to disk.
    pub fn save_json(&self, path: impl AsRef<Path>) -> Result<(), OtsError> {
        let owner_only = self.view_key.is_some();
        write_file_atomic(path.as_ref(), self.to_json_string().as_bytes(), owner_only)
    }

    /// Load and verify watch-only wallet JSON from disk.
    pub fn load_json(path: impl AsRef<Path>) -> Result<Self, OtsError> {
        let content = fs::read_to_string(path)?;
        Self::from_json_str(&content)
    }
}

// ============================================================================
// Transferable Air-Gapped Envelopes (`UnsignedTxFile` & `SignedTxFile`)
// ============================================================================

/// Portable unsigned transaction envelope transferred from an online watch-only device to an
/// air-gapped offline signer via USB / QR code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnsignedTxFile {
    pub tx: UnsignedTx,
    /// On-chain `min_unused_leaf` observed by the online watch node (backup-restore safety guard).
    pub min_unused_leaf: u32,
    pub note: Option<String>,
}

impl UnsignedTxFile {
    pub fn to_json_string(&self) -> String {
        let note_json = match &self.note {
            Some(n) => format!("\"{}\"", escape_json(n)),
            None => "null".to_string(),
        };
        let net = if self.tx.chain_id == Network::Mainnet.chain_id() {
            Network::Mainnet
        } else {
            Network::Testnet
        };
        format!(
            concat!(
                "{{\n",
                "  \"format\": \"vernam-unsigned-tx-v1\",\n",
                "  \"chain_id\": {},\n",
                "  \"domain\": {},\n",
                "  \"sender\": \"{}\",\n",
                "  \"recipient\": \"{}\",\n",
                "  \"amount\": {},\n",
                "  \"fee\": {},\n",
                "  \"nonce\": {},\n",
                "  \"expiry_height\": {},\n",
                "  \"min_unused_leaf\": {},\n",
                "  \"tx_hex\": \"{}\",\n",
                "  \"note\": {}\n",
                "}}\n"
            ),
            self.tx.chain_id,
            self.tx.domain.to_u8(),
            self.tx.sender.to_bech32m(net),
            self.tx.recipient.to_bech32m(net),
            self.tx.amount,
            self.tx.fee,
            self.tx.nonce,
            self.tx.expiry_height,
            self.min_unused_leaf,
            bytes_to_hex(&self.tx.canonical_signing_bytes()),
            note_json,
        )
    }

    pub fn from_json_str(json: &str) -> Result<Self, OtsError> {
        let tx_hex = extract_json_str(json, "tx_hex")
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'tx_hex'".into()))?;
        let raw = hex_to_bytes(&tx_hex)?;
        let tx = UnsignedTx::from_signing_bytes(&raw)?;
        let min_unused_leaf = extract_json_u64(json, "min_unused_leaf")
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'min_unused_leaf'".into()))?
            as u32;
        let note = extract_json_str(json, "note");
        Ok(Self {
            tx,
            min_unused_leaf,
            note,
        })
    }

    pub fn save_json(&self, path: impl AsRef<Path>) -> Result<(), OtsError> {
        write_file_atomic(path.as_ref(), self.to_json_string().as_bytes(), false)
    }

    pub fn load_json(path: impl AsRef<Path>) -> Result<Self, OtsError> {
        let content = fs::read_to_string(path)?;
        Self::from_json_str(&content)
    }

    /// Human-readable verification summary shown on the air-gapped screen before signing.
    pub fn human_summary(&self) -> String {
        let net = if self.tx.chain_id == Network::Mainnet.chain_id() {
            Network::Mainnet
        } else {
            Network::Testnet
        };
        format!(
            "=== Vernam Air-Gapped Signing Review ===\n\
             Chain ID        : {} ({})\n\
             Domain          : {:?}\n\
             From            : {}\n\
             To              : {}\n\
             Amount (vern)   : {}\n\
             Fee (vern)      : {}\n\
             Nonce           : {}\n\
             Expiry Height   : {}\n\
             Min OnChain Leaf: {}\n\
             Tx Hash         : {}\n",
            self.tx.chain_id,
            net,
            self.tx.domain,
            self.tx.sender.to_bech32m(net),
            self.tx.recipient.to_bech32m(net),
            self.tx.amount,
            self.tx.fee,
            self.tx.nonce,
            self.tx.expiry_height,
            self.min_unused_leaf,
            bytes_to_hex(&self.tx.tx_hash()),
        )
    }
}

/// Portable signed transaction envelope transferred back to any untrusted online node for broadcast.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedTxFile {
    pub signed_tx: SignedTx,
}

impl SignedTxFile {
    pub fn to_json_string(&self) -> String {
        let net = if self.signed_tx.tx.chain_id == Network::Mainnet.chain_id() {
            Network::Mainnet
        } else {
            Network::Testnet
        };
        format!(
            concat!(
                "{{\n",
                "  \"format\": \"vernam-signed-tx-v1\",\n",
                "  \"auth_tier\": {},\n",
                "  \"threat_model\": \"{}\",\n",
                "  \"tx_hash\": \"{}\",\n",
                "  \"sender\": \"{}\",\n",
                "  \"recipient\": \"{}\",\n",
                "  \"amount\": {},\n",
                "  \"fee\": {},\n",
                "  \"signed_tx_hex\": \"{}\"\n",
                "}}\n"
            ),
            self.signed_tx.auth_tier().to_u8(),
            escape_json(self.signed_tx.auth_tier().threat_model_label()),
            bytes_to_hex(&self.signed_tx.tx_hash()),
            self.signed_tx.tx.sender.to_bech32m(net),
            self.signed_tx.tx.recipient.to_bech32m(net),
            self.signed_tx.tx.amount,
            self.signed_tx.tx.fee,
            bytes_to_hex(&self.signed_tx.to_bytes()),
        )
    }

    pub fn from_json_str(json: &str) -> Result<Self, OtsError> {
        let hex = extract_json_str(json, "signed_tx_hex")
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'signed_tx_hex'".into()))?;
        let raw = hex_to_bytes(&hex)?;
        let signed_tx = SignedTx::from_bytes(&raw)?;
        Ok(Self { signed_tx })
    }

    pub fn save_json(&self, path: impl AsRef<Path>) -> Result<(), OtsError> {
        write_file_atomic(path.as_ref(), self.to_json_string().as_bytes(), false)
    }

    pub fn load_json(path: impl AsRef<Path>) -> Result<Self, OtsError> {
        let content = fs::read_to_string(path)?;
        Self::from_json_str(&content)
    }
}

// ============================================================================
// Split-Verifier Pure-IT USS Air-Gapped Export Bundle
// ============================================================================

/// Per-verifier export bundle written during offline `ItUss` / `HybridDual` keygen.
///
/// Each file `uss_vk_v<j>.bin` (`0600`) contains **ONLY** verifier `j`'s independent evaluations
/// `vk_j` so no central node or `N - 1` coalition ever sees another verifier's shares!
#[derive(Debug, Clone)]
pub struct UssVerifierExportBundle {
    pub account: VernamAddress,
    pub verifier_files: Vec<(usize, PathBuf)>,
}

impl UssVerifierExportBundle {
    /// Export per-verifier binary share files (`[account(32) || count(4) || shares...]`) into `out_dir`.
    pub fn export_split_files(
        account: VernamAddress,
        per_verifier_shares: &[Vec<UssVerifierShare>],
        out_dir: impl AsRef<Path>,
    ) -> Result<Self, OtsError> {
        let out_dir = out_dir.as_ref();
        fs::create_dir_all(out_dir)?;
        let mut verifier_files = Vec::with_capacity(per_verifier_shares.len());

        for (vid, shares) in per_verifier_shares.iter().enumerate() {
            let mut buf = Vec::with_capacity(36 + shares.len() * UssVerifierShare::BYTE_LEN);
            buf.extend_from_slice(account.as_bytes());
            buf.extend_from_slice(&(shares.len() as u32).to_be_bytes());
            for s in shares {
                buf.extend_from_slice(&s.to_bytes());
            }
            let file_path = out_dir.join(format!("uss_vk_v{vid}.bin"));
            write_file_atomic(&file_path, &buf, true)?;
            verifier_files.push((vid, file_path));
        }
        Ok(Self {
            account,
            verifier_files,
        })
    }

    /// Load a single verifier's share file produced by [`Self::export_split_files`].
    pub fn load_verifier_file(
        path: impl AsRef<Path>,
    ) -> Result<(VernamAddress, Vec<UssVerifierShare>), OtsError> {
        let raw = fs::read(path)?;
        if raw.len() < 36 {
            return Err(OtsError::InvalidEncoding("truncated USS verifier export file".into()));
        }
        let mut acct_bytes = [0u8; 32];
        acct_bytes.copy_from_slice(&raw[..32]);
        let count = u32::from_be_bytes(raw[32..36].try_into().unwrap()) as usize;
        let expected = 36 + count * UssVerifierShare::BYTE_LEN;
        if raw.len() != expected {
            return Err(OtsError::InvalidEncoding(format!(
                "USS verifier export len {} != expected {expected}",
                raw.len()
            )));
        }
        let mut shares = Vec::with_capacity(count);
        for i in 0..count {
            let start = 36 + i * UssVerifierShare::BYTE_LEN;
            shares.push(UssVerifierShare::from_bytes(
                &raw[start..start + UssVerifierShare::BYTE_LEN],
            )?);
        }
        Ok((VernamAddress::from_bytes(acct_bytes), shares))
    }
}

// ============================================================================
// High-Level Air-Gapped Workflow Entry Points
// ============================================================================

/// Step 1A (Air-Gapped): Generate a zero-setup offline `AuthTier::OtsHash` cold wallet + watch-only file.
pub fn airgapped_keygen_ots(
    cold_dir: impl AsRef<Path>,
    name: &str,
    network: Network,
    tree_height: u8,
    passphrase: Option<&[u8]>,
    include_view_key_in_watch: bool,
) -> Result<(WatchOnlyWallet, PathBuf), OtsError> {
    let cold_dir = cold_dir.as_ref();
    let ks = OtsKeystoreWal::create_offline(cold_dir, network, tree_height, passphrase)?;
    let export = ks.export_watch_only(include_view_key_in_watch);
    let watch = WatchOnlyWallet {
        name: name.to_string(),
        network,
        auth_tier: AuthTier::OtsHash,
        address: export.address,
        pubkey: export.pubkey,
        view_key: export.view_key,
        node_url: "http://127.0.0.1:8080".to_string(),
    };
    let watch_path = cold_dir.join("watch_only.json");
    watch.save_json(&watch_path)?;
    Ok((watch, watch_path))
}

/// Step 1B (Air-Gapped): Generate a defense-in-depth `AuthTier::HybridDual` cold wallet
/// (Pure-IT `P = NP`-proof `ItUss` + Zero-Setup PQ `OtsHash`) + split per-verifier share files.
#[allow(clippy::too_many_arguments)]
pub fn airgapped_keygen_hybrid(
    cold_dir: impl AsRef<Path>,
    name: &str,
    network: Network,
    tree_height: u8,
    uss_params: UssParams,
    uss_slot_count: usize,
    passphrase: Option<&[u8]>,
    include_view_key_in_watch: bool,
) -> Result<(WatchOnlyWallet, PathBuf, UssVerifierExportBundle), OtsError> {
    let cold_dir = cold_dir.as_ref();
    let ks = OtsKeystoreWal::create_offline(cold_dir, network, tree_height, passphrase)?;
    let export = ks.export_watch_only(include_view_key_in_watch);

    let uss_book_path = cold_dir.join("uss_slots.bin");
    let (_uss_book, per_verifier) =
        UssWalBook::create_offline(&uss_book_path, uss_params, uss_slot_count)?;

    let uss_bundle = UssVerifierExportBundle::export_split_files(
        export.address,
        &per_verifier,
        cold_dir.join("uss_verifier_shares"),
    )?;

    let watch = WatchOnlyWallet {
        name: name.to_string(),
        network,
        auth_tier: AuthTier::HybridDual,
        address: export.address,
        pubkey: export.pubkey,
        view_key: export.view_key,
        node_url: "http://127.0.0.1:8080".to_string(),
    };
    let watch_path = cold_dir.join("watch_only.json");
    watch.save_json(&watch_path)?;
    Ok((watch, watch_path, uss_bundle))
}

/// Step 2 (Online Watch-Only): Prepare an unsigned transaction file carrying on-chain `min_unused_leaf`.
#[allow(clippy::too_many_arguments)]
pub fn online_prepare_unsigned_tx(
    watch: &WatchOnlyWallet,
    recipient: VernamAddress,
    amount: u64,
    fee: u64,
    nonce: u64,
    expiry_height: u64,
    min_unused_leaf: u32,
    note: Option<String>,
    out_path: impl AsRef<Path>,
) -> Result<UnsignedTxFile, OtsError> {
    let tx = UnsignedTx::express(
        watch.network,
        watch.address,
        recipient,
        amount,
        fee,
        nonce,
        expiry_height,
    );
    let env = UnsignedTxFile {
        tx,
        min_unused_leaf,
        note,
    };
    env.save_json(out_path)?;
    Ok(env)
}

/// Step 3A (Air-Gapped): Sign an `UnsignedTxFile` offline (`AuthTier::OtsHash`) with WAL burn-before-sign.
pub fn airgapped_sign_tx_file(
    cold_dir: impl AsRef<Path>,
    passphrase: Option<&[u8]>,
    unsigned_path: impl AsRef<Path>,
    signed_out_path: impl AsRef<Path>,
) -> Result<SignedTxFile, OtsError> {
    let unsigned = UnsignedTxFile::load_json(unsigned_path)?;
    let mut ks = OtsKeystoreWal::open(cold_dir, passphrase)?;
    let signed_tx = ks.sign_tx_crash_safe(&unsigned.tx, Some(unsigned.min_unused_leaf))?;
    let file = SignedTxFile { signed_tx };
    file.save_json(signed_out_path)?;
    Ok(file)
}

/// Step 3B (Air-Gapped): Sign an `UnsignedTxFile` offline (`AuthTier::HybridDual`: Pure-IT USS + PQ OTS).
pub fn airgapped_sign_hybrid_tx_file(
    cold_dir: impl AsRef<Path>,
    passphrase: Option<&[u8]>,
    unsigned_path: impl AsRef<Path>,
    signed_out_path: impl AsRef<Path>,
) -> Result<SignedTxFile, OtsError> {
    let cold_dir = cold_dir.as_ref();
    let unsigned = UnsignedTxFile::load_json(unsigned_path)?;
    let mut ks = OtsKeystoreWal::open(cold_dir, passphrase)?;
    let mut uss_book = UssWalBook::open(cold_dir.join("uss_slots.bin"))?;
    let signed_tx =
        ks.sign_hybrid_tx_crash_safe(&unsigned.tx, &mut uss_book, Some(unsigned.min_unused_leaf))?;
    let file = SignedTxFile { signed_tx };
    file.save_json(signed_out_path)?;
    Ok(file)
}

/// Portable JSON envelope carrying an air-gapped offline-signed [`SessionDelegationCert`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SessionDelegationFile {
    pub cert: SessionDelegationCert,
}

impl SessionDelegationFile {
    pub fn to_json_string(&self) -> String {
        let net = if self.cert.header.chain_id == Network::Mainnet.chain_id() {
            Network::Mainnet
        } else {
            Network::Testnet
        };
        format!(
            concat!(
                "{{\n",
                "  \"format\": \"vernam-session-delegation-v1\",\n",
                "  \"chain_id\": {},\n",
                "  \"shard_id\": {},\n",
                "  \"epoch_start\": {},\n",
                "  \"epoch_end\": {},\n",
                "  \"max_spend_cap\": {},\n",
                "  \"max_seq\": {},\n",
                "  \"allowed_lane\": {},\n",
                "  \"owner\": \"{}\",\n",
                "  \"cert_id\": \"{}\",\n",
                "  \"cert_hex\": \"{}\"\n",
                "}}\n"
            ),
            self.cert.header.chain_id,
            self.cert.header.shard_id,
            self.cert.header.epoch_start,
            self.cert.header.epoch_end,
            self.cert.header.max_spend_cap,
            self.cert.header.max_seq,
            self.cert.header.allowed_lane.to_u8(),
            self.cert.header.owner_address.to_bech32m(net),
            bytes_to_hex(&self.cert.cert_id()),
            bytes_to_hex(&self.cert.to_bytes()),
        )
    }

    pub fn from_json_str(json: &str) -> Result<Self, OtsError> {
        let hex = extract_json_str(json, "cert_hex")
            .ok_or_else(|| OtsError::InvalidEncoding("missing 'cert_hex'".into()))?;
        let raw = hex_to_bytes(&hex)?;
        let cert = SessionDelegationCert::from_bytes(&raw)
            .map_err(|e| OtsError::InvalidEncoding(e.to_string()))?;
        Ok(Self { cert })
    }

    pub fn save_json(&self, path: impl AsRef<Path>) -> Result<(), OtsError> {
        write_file_atomic(path.as_ref(), self.to_json_string().as_bytes(), false)
    }

    pub fn load_json(path: impl AsRef<Path>) -> Result<Self, OtsError> {
        let content = fs::read_to_string(path)?;
        Self::from_json_str(&content)
    }
}

/// Step 3C (Air-Gapped): Sign a bounded epoch [`SessionDelegationCert`] 100% offline on an
/// air-gapped [`OtsKeystoreWal`] (WAL-burning one OTS leaf) and write a portable
/// [`SessionDelegationFile`] JSON envelope for the hot shard/agent/channel node.
#[allow(clippy::too_many_arguments)]
pub fn airgapped_sign_session_delegation_offline(
    cold_dir: impl AsRef<Path>,
    passphrase: Option<&[u8]>,
    shard_id: u16,
    epoch_start: u64,
    epoch_end: u64,
    max_spend_cap: u64,
    max_seq: u64,
    allowed_lane: SessionLane,
    session_key_root: [u8; 32],
    out_path: impl AsRef<Path>,
) -> Result<SessionDelegationFile, OtsError> {
    let mut ks = OtsKeystoreWal::open(cold_dir, passphrase)?;
    let header = SessionDelegationHeader::new(
        ks.network().chain_id(),
        shard_id,
        epoch_start,
        epoch_end,
        max_spend_cap,
        max_seq,
        allowed_lane,
        ks.address(),
        session_key_root,
    )
    .map_err(|e| OtsError::InvalidEncoding(e.to_string()))?;
    let cert = SessionDelegationCert::sign_offline(&mut ks, header)
        .map_err(|e| OtsError::InvalidEncoding(e.to_string()))?;
    let file = SessionDelegationFile { cert };
    file.save_json(out_path)?;
    Ok(file)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ots_sig::{MultiTierAuthVerifier, VernamAuthVerifier};
    use crate::uss_it::UssVerifierKeyStore;
    use std::sync::atomic::{AtomicU64, Ordering};

    static COLD_SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempDir(PathBuf);
    impl TempDir {
        fn new(label: &str) -> Self {
            let seq = COLD_SEQ.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir().join(format!(
                "vernam_cold_{}_{}_{}",
                label,
                std::process::id(),
                seq
            ));
            let _ = fs::remove_dir_all(&p);
            Self(p)
        }
        fn path(&self) -> &Path {
            &self.0
        }
    }
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn test_end_to_end_airgapped_hybrid_cold_wallet_flow() {
        let cold = TempDir::new("cold_box");
        let online = TempDir::new("online_box");
        let pw = b"airgap-vault-secret";

        // 1. AIR-GAPPED KEYGEN (HybridDual: 4-verifier N-1/N Pure-IT USS + H=4 WOTS+ Merkle).
        let params = UssParams::full_dishonest_majority(4).unwrap();
        let (watch_orig, watch_path, uss_bundle) = airgapped_keygen_hybrid(
            cold.path(),
            "treasury-cold",
            Network::Mainnet,
            4,
            params,
            4,
            Some(pw),
            true,
        )
        .expect("airgapped hybrid keygen");

        // Verify watch_only.json contains valid vrnm1... address and ZERO spend secrets.
        let watch_json = fs::read_to_string(&watch_path).unwrap();
        assert!(watch_json.contains("\"address\": \"vrnm1p"));
        assert!(!watch_json.contains("sk_seed"));
        assert!(!watch_json.contains("sk_prf"));
        assert_eq!(uss_bundle.verifier_files.len(), 4);

        // Deliver ONLY verifier 3's independent share file to honest Validator 3 (x=4).
        let (acct_v3, shares_v3) =
            UssVerifierExportBundle::load_verifier_file(&uss_bundle.verifier_files[3].1)
                .expect("load V3 USS share file");
        assert_eq!(acct_v3, watch_orig.address);
        assert_eq!(shares_v3.len(), 4);
        let mut v3_store = UssVerifierKeyStore::new(4).unwrap();
        for s in shares_v3 {
            v3_store.install_share(*acct_v3.as_bytes(), s).unwrap();
        }
        let mut honest_node = MultiTierAuthVerifier::with_uss_store(v3_store);

        // 2. ONLINE WATCH-ONLY TX PREP (0 spend keys on online machine).
        let watch = WatchOnlyWallet::load_json(&watch_path).expect("import watch-only");
        assert_eq!(watch, watch_orig);

        let recipient = VernamAddress::from_bytes([0x9Au8; 32]);
        let unsigned_path = online.path().join("unsigned_tx.json");
        let unsigned = online_prepare_unsigned_tx(
            &watch,
            recipient,
            50_000,
            10_000,
            1,
            500,
            0,
            Some("cold-payment-1".to_string()),
            &unsigned_path,
        )
        .expect("prepare unsigned tx");
        assert!(unsigned.human_summary().contains("vrnm1p"));

        // 3. AIR-GAPPED OFFLINE SIGNING (burns WAL leaf #0 + USS slot #0).
        let signed_path = online.path().join("signed_tx.json");
        let signed_file = airgapped_sign_hybrid_tx_file(
            cold.path(),
            Some(pw),
            &unsigned_path,
            &signed_path,
        )
        .expect("airgapped hybrid sign");
        assert_eq!(signed_file.signed_tx.auth_tier(), AuthTier::HybridDual);

        // 4. UNTRUSTED ONLINE BROADCAST & HONEST NODE VERIFICATION.
        let loaded_signed = SignedTxFile::load_json(&signed_path).expect("load signed_tx.json");
        assert_eq!(loaded_signed, signed_file);

        // Honest node verifies BOTH Pure-IT USS AND PQ-OTS atomically!
        honest_node
            .verify_signed_tx(&loaded_signed.signed_tx, Network::Mainnet.chain_id(), 100)
            .expect("honest verifier accepts cold-signed HybridDual tx");

        // Replay by malicious RPC node is immediately rejected!
        assert!(honest_node
            .verify_signed_tx(&loaded_signed.signed_tx, Network::Mainnet.chain_id(), 101)
            .is_err());
    }

    #[test]
    fn test_airgapped_sign_session_delegation_offline_roundtrip() {
        let cold = TempDir::new("sess_cold");
        let out_dir = TempDir::new("sess_out");
        let pw = b"offline-delegation-pass";

        let (watch, _wp) =
            airgapped_keygen_ots(cold.path(), "alice_cold", Network::Mainnet, 4, Some(pw), false)
                .expect("offline keygen");

        let deleg_path = out_dir.path().join("session_delegation.json");
        let file = airgapped_sign_session_delegation_offline(
            cold.path(),
            Some(pw),
            5,       // shard 5
            100,     // epoch_start
            200,     // epoch_end
            500_000, // max_spend_cap
            10_000,  // max_seq
            SessionLane::Express,
            [0xEEu8; 32],
            &deleg_path,
        )
        .expect("airgapped offline session delegation");

        let reloaded = SessionDelegationFile::load_json(&deleg_path).expect("reload json");
        assert_eq!(reloaded, file);
        assert_eq!(reloaded.cert.header.owner_address, watch.address);
        reloaded
            .cert
            .verify_offline(Network::Mainnet.chain_id(), 150)
            .expect("verify inside epoch window");
        assert!(reloaded
            .cert
            .verify_offline(Network::Mainnet.chain_id(), 201)
            .is_err());
    }
}
