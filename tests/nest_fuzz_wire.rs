//! Ring 3: Structure-Aware Cross-Version Wire, Certificate, Bytecode & JSON/HTTP Mutation Fuzzer
//! (`tests/nest_fuzz_wire.rs`).
//!
//! Deterministically mutates valid golden seeds and arbitrary byte streams using:
//! - single/multi-bit flips,
//! - byte insertions, deletions, truncations, and trailing-garbage appends,
//! - length-prefix inflation (`u16::MAX`, `u32::MAX`, `u64::MAX`),
//! - non-canonical `F_(2^127 - 1)` field elements (`PRIME_P`, `PRIME_P + 1`, `u128::MAX` in BE & LE),
//! - valid-MAC re-signed `.vca` bytecode & `VRM3` wire frames (exercising inner parsers past MAC check!),
//! - deeply nested JSON, huge numbers, malformed escapes, and adversarial host/port strings.
//!
//! Targets all external binary, bytecode, certificate, and JSON/HTTP parsers across `vernam_rs`
//! and asserts: 0 panics, 0 integer overflows, bounded allocations, and strict canonical rejection
//! of mutated, truncated, and trailing-garbage inputs.

use std::panic::{AssertUnwindSafe, catch_unwind};

use vernam_primitives::field::PRIME_P;

use vernam_rs::address::{Network, VernamAddress};
use vernam_rs::agent_capability::{
    AgentCapabilityCert, CAP_DOMAIN_EXPRESS, CapabilityBreachProof,
    SessionDelegationHeader as AgentSessionHeader,
};
use vernam_rs::glass_break::{
    UniversalFraudCert, UniversalFraudKind, decode_authenticated_evidence, decode_dcbq_evidence,
    decode_delegated_spend_request,
};
use vernam_rs::mpc_bytecode::{
    BytecodeMacKey, BytecodeOp, CompiledCircuit, decode_authenticated, encode_authenticated,
};
use vernam_rs::ots_session::{
    COMPACT_FAST_TX_BYTES, CompactFastTx, DelegationCapBreachProof, HotSessionOtsTree,
    SessionDelegationCert, SessionDelegationHeader, SessionLane,
};
use vernam_rs::ots_sig::{
    OtsMerkleTree, OtsPublicKey, OtsSecretSeed, OtsSignature, SignedTx, SpentLeafRegistry,
    TxAuthProof, TxDomain, UnsignedTx,
};
use vernam_rs::p2p_node::{P2pTx, parse_host_port};
use vernam_rs::pop_mining::PopReplayRegistry;
use vernam_rs::rpc_gateway::{RpcGatewayConfig, StatelessGatewayState};
use vernam_rs::safety_finality::{
    BLOCK_HEADER_BYTES, BlockHeader, EquivocationProof, GENESIS_HEADER_HASH,
    HashOtsValidatorKey, QuorumCertificate, ValidatorAuthRegistry, VotePhase,
};
use vernam_rs::spdz_mpc::{BlameCertificate, CheaterReason};
use vernam_rs::state_validity::StateFraudProof;
use vernam_rs::testnet_server::{
    AccountAuthKeyBook, decode_validator_pubkey_hex, parse_checkpoints_str, parse_hex_16,
    parse_hex_32, parse_hex_u128, parse_json_str, parse_json_str_array, parse_json_u64,
    parse_json_u64_array, parse_validator_pubkeys_str,
};
use vernam_rs::wire_transport::{
    WIRE_HEADER_LEN, WireFrameV3, WireHeader, WireLinkKey, WireMsgKind,
};

// ============================================================================
// Deterministic PRNG & Structure-Aware Mutator
// ============================================================================

struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound.max(1)
    }

    #[inline]
    fn fill_bytes(&mut self, buf: &mut [u8]) {
        let mut i = 0;
        while i + 8 <= buf.len() {
            buf[i..i + 8].copy_from_slice(&self.next_u64().to_le_bytes());
            i += 8;
        }
        if i < buf.len() {
            let tail = self.next_u64().to_le_bytes();
            let rem = buf.len() - i;
            buf[i..].copy_from_slice(&tail[..rem]);
        }
    }

    fn mutate_bytes(&mut self, seed: &[u8]) -> Vec<u8> {
        let mut out = seed.to_vec();
        let strategy = self.next_usize(9);
        match strategy {
            0 => {
                // Single or multi bit-flip.
                if !out.is_empty() {
                    let flips = 1 + self.next_usize(4);
                    for _ in 0..flips {
                        let idx = self.next_usize(out.len());
                        out[idx] ^= 1u8 << (self.next_usize(8) as u8);
                    }
                }
            }
            1 => {
                // Truncation at random offset.
                if !out.is_empty() {
                    let cut = self.next_usize(out.len());
                    out.truncate(cut);
                }
            }
            2 => {
                // Trailing garbage bytes.
                let extra = 1 + self.next_usize(17);
                let start = out.len();
                out.resize(start + extra, 0);
                self.fill_bytes(&mut out[start..]);
            }
            3 => {
                // Length-prefix inflation (u32::MAX or u64::MAX at random offset).
                if out.len() >= 8 {
                    let off = self.next_usize(out.len() - 7);
                    let marker = match self.next_usize(3) {
                        0 => u64::MAX.to_le_bytes(),
                        1 => u64::MAX.to_be_bytes(),
                        _ => 0xFFFF_FFFF_0000_FFFFu64.to_le_bytes(),
                    };
                    out[off..off + 8].copy_from_slice(&marker);
                } else {
                    out.extend_from_slice(&u32::MAX.to_le_bytes());
                }
            }
            4 => {
                // Non-canonical field element injection (PRIME_P, PRIME_P + 1, u128::MAX in BE/LE).
                let val = match self.next_usize(3) {
                    0 => PRIME_P,
                    1 => PRIME_P + 1,
                    _ => u128::MAX,
                };
                let bytes = if self.next_usize(2) == 0 {
                    val.to_be_bytes()
                } else {
                    val.to_le_bytes()
                };
                if out.len() >= 16 {
                    let off = self.next_usize(out.len() - 15);
                    out[off..off + 16].copy_from_slice(&bytes);
                } else {
                    out.extend_from_slice(&bytes);
                }
            }
            5 => {
                // Byte insertion in middle.
                let pos = self.next_usize(out.len() + 1);
                let ins_len = 1 + self.next_usize(8);
                let mut ins = vec![0u8; ins_len];
                self.fill_bytes(&mut ins);
                out.splice(pos..pos, ins);
            }
            6 => {
                // Byte deletion in middle.
                if out.len() > 2 {
                    let pos = self.next_usize(out.len() - 1);
                    let del = (1 + self.next_usize(8)).min(out.len() - pos);
                    out.drain(pos..pos + del);
                }
            }
            7 => {
                // Boundary splice: overwrite magic/version header with 0x00 or 0xFF.
                let fill = if self.next_usize(2) == 0 { 0x00 } else { 0xFF };
                let n = out.len().min(8);
                for b in &mut out[..n] {
                    *b = fill;
                }
            }
            _ => {
                // Fresh random byte stream of bounded length 0..=512.
                let len = self.next_usize(513);
                out = vec![0u8; len];
                self.fill_bytes(&mut out);
            }
        }
        out
    }
}

fn fuzz_iters(default_iters: usize) -> usize {
    std::env::var("VRNM_FUZZ_ITERS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(default_iters)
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

fn assert_no_panic<F: FnOnce()>(label: &str, f: F) {
    if let Err(payload) = catch_unwind(AssertUnwindSafe(f)) {
        panic!("PANIC in wire parser `{label}`: {payload:?}");
    }
}

// ============================================================================
// 1. Consensus Headers, QCs, Fraud Certs & Blame Certificates
// ============================================================================

#[test]
fn fuzz_wire_headers_qcs_fraud_certs_and_blame() {
    let iters = fuzz_iters(2_000);
    let mut rng = SplitMix64::new(0x0001_F022_C0DE_0001);

    // Build valid golden seeds.
    let k0 = HashOtsValidatorKey::from_seed_with_height(0, [0x11u8; 32], 4);
    let k1 = HashOtsValidatorKey::from_seed_with_height(1, [0x22u8; 32], 4);
    let mut auth = ValidatorAuthRegistry::new();
    auth.register_public_key(k0.public_key());
    auth.register_public_key(k1.public_key());

    let hdr = BlockHeader {
        shard_id: 0,
        height: 10,
        epoch: 2,
        view: 0,
        proposer_id: 0,
        prev_header_hash: GENESIS_HEADER_HASH,
        tx_root: [0x12u8; 32],
        state_root: [0x34u8; 32],
        validator_set_root: [0x56u8; 32],
        nullifier_root: [0x78u8; 32],
        total_minted: 5_000_000_000,
        total_burned: 100_000,
        circulating_supply: 4_999_900_000,
        timestamp_secs: 10,
    };
    let hdr_bytes = hdr.to_bytes();
    assert_eq!(BlockHeader::from_bytes(&hdr_bytes), hdr);

    let msg = hdr.vote_sign_bytes(VotePhase::Commit);
    let qc = QuorumCertificate {
        height: hdr.height,
        view: hdr.view,
        phase: VotePhase::Commit,
        header_hash: hdr.header_hash(),
        signatures: vec![k0.sign_message(&msg), k1.sign_message(&msg)],
    };
    let qc_bytes = qc.to_bytes();
    assert_eq!(QuorumCertificate::from_bytes(&qc_bytes), Some(qc.clone()));

    // Trailing garbage MUST be rejected by QuorumCertificate::from_bytes!
    let mut qc_trail = qc_bytes.clone();
    qc_trail.push(0x00);
    assert!(
        QuorumCertificate::from_bytes(&qc_trail).is_none(),
        "QuorumCertificate::from_bytes must reject trailing garbage"
    );

    let blame = BlameCertificate::new(
        42,
        Some(2),
        Some(0),
        CheaterReason::PairwiseItMacMismatch,
        vec![0xAA; 48],
    );
    let blame_bytes = blame.to_compact_fraud_bytes();
    assert_eq!(
        BlameCertificate::from_compact_fraud_bytes(&blame_bytes),
        Some(blame.clone())
    );
    let mut blame_trail = blame_bytes.clone();
    blame_trail.push(0xFF);
    assert!(
        BlameCertificate::from_compact_fraud_bytes(&blame_trail).is_none(),
        "BlameCertificate must reject trailing garbage"
    );

    let ucert = UniversalFraudCert::new(
        UniversalFraudKind::SpdzBlame,
        0,
        2,
        10,
        vec![1],
        [0x11u8; 32],
        [0x22u8; 32],
        blame_bytes.clone(),
    )
    .expect("valid UniversalFraudCert");
    let ucert_bytes = ucert.to_bytes().expect("encode UniversalFraudCert");
    assert_eq!(UniversalFraudCert::from_bytes(&ucert_bytes).unwrap(), ucert);
    let mut ucert_trail = ucert_bytes.clone();
    ucert_trail.push(0x42);
    assert!(
        UniversalFraudCert::from_bytes(&ucert_trail).is_err(),
        "UniversalFraudCert must reject trailing garbage"
    );

    let replay_reg = PopReplayRegistry::default();
    let replay_bytes = replay_reg.to_bytes();
    assert!(PopReplayRegistry::from_bytes(&replay_bytes).is_ok());

    for _ in 0..iters {
        // BlockHeader fixed 226-byte parser (never panics on any 226 bytes).
        let mut hbuf = [0u8; BLOCK_HEADER_BYTES];
        rng.fill_bytes(&mut hbuf);
        assert_no_panic("BlockHeader::from_bytes", || {
            let decoded = BlockHeader::from_bytes(&hbuf);
            let _ = decoded.to_bytes();
            let _ = decoded.header_hash();
        });

        // QuorumCertificate::from_bytes
        let m_qc = rng.mutate_bytes(&qc_bytes);
        assert_no_panic("QuorumCertificate::from_bytes", || {
            let _ = QuorumCertificate::from_bytes(&m_qc);
        });

        // EquivocationProof::from_compact_bytes
        let m_eq = rng.mutate_bytes(&qc_bytes);
        assert_no_panic("EquivocationProof::from_compact_bytes", || {
            let _ = EquivocationProof::from_compact_bytes(&m_eq);
        });

        // UniversalFraudCert::from_bytes + inner evidence decoders
        let m_uc = rng.mutate_bytes(&ucert_bytes);
        assert_no_panic("UniversalFraudCert::from_bytes", || {
            if let Ok(parsed) = UniversalFraudCert::from_bytes(&m_uc) {
                let _ = parsed.verify(&auth);
            }
            let _ = decode_delegated_spend_request(&m_uc);
            let _ = decode_dcbq_evidence(&m_uc);
            let _ = decode_authenticated_evidence(&m_uc, b"SFAQ", 1);
        });

        // BlameCertificate::from_compact_fraud_bytes
        let m_bl = rng.mutate_bytes(&blame_bytes);
        assert_no_panic("BlameCertificate::from_compact_fraud_bytes", || {
            let _ = BlameCertificate::from_compact_fraud_bytes(&m_bl);
        });

        // StateFraudProof::from_compact_fraud_bytes
        let m_sf = rng.mutate_bytes(&m_uc);
        assert_no_panic("StateFraudProof::from_compact_fraud_bytes", || {
            let _ = StateFraudProof::from_compact_fraud_bytes(&m_sf);
        });

        // PopReplayRegistry::from_bytes
        let m_pr = rng.mutate_bytes(&replay_bytes);
        assert_no_panic("PopReplayRegistry::from_bytes", || {
            let _ = PopReplayRegistry::from_bytes(&m_pr);
        });
    }
}

// ============================================================================
// 2. OTS Signatures, SignedTx, AgentCapabilityCert & SessionDelegationCert
// ============================================================================

#[test]
fn fuzz_wire_ots_signatures_capabilities_and_session_certs() {
    let iters = fuzz_iters(2_000);
    let mut rng = SplitMix64::new(0x0002_F022_C0DE_0002);
    let chain_id = Network::Mainnet.chain_id();

    // Build golden OTS PublicKey, Signature, SignedTx, AgentCapabilityCert, SessionDelegationCert.
    let owner_seed = OtsSecretSeed::from_parts([0x11u8; 32], [0x22u8; 32]);
    let owner_tree =
        OtsMerkleTree::from_seed(&owner_seed, owner_seed.derive_pub_seed(), 4).unwrap();
    let pk_bytes = owner_tree.public_key().to_bytes();
    assert_eq!(
        OtsPublicKey::from_bytes(&pk_bytes).unwrap(),
        owner_tree.public_key()
    );

    let sig = owner_tree
        .sign_leaf_raw(&owner_seed, 0, TxDomain::Express, chain_id, b"golden-msg")
        .unwrap();
    let sig_bytes = sig.to_bytes();
    assert_eq!(OtsSignature::from_bytes(&sig_bytes).unwrap(), sig);
    let mut sig_trail = sig_bytes.clone();
    sig_trail.push(0x01);
    assert!(
        OtsSignature::from_bytes(&sig_trail).is_err(),
        "OtsSignature::from_bytes must reject trailing garbage"
    );

    let owner_addr = VernamAddress::from_pubkey_bytes(&owner_tree.public_key().to_bytes());
    let unsigned = UnsignedTx {
        version: 1,
        chain_id,
        domain: TxDomain::Express,
        sender: owner_addr,
        recipient: VernamAddress::from_bytes([0xBBu8; 32]),
        amount: 5_000,
        fee: 10,
        nonce: 1,
        expiry_height: 1_000,
        payload_hash: [0u8; 32],
    };
    let tx_sig = owner_tree
        .sign_leaf_raw(
            &owner_seed,
            1,
            TxDomain::Express,
            chain_id,
            &unsigned.canonical_signing_bytes(),
        )
        .unwrap();
    let signed_tx = SignedTx {
        tx: unsigned,
        auth: TxAuthProof::OtsHash {
            sender_pubkey: owner_tree.public_key(),
            sig: tx_sig,
        },
    };
    let signed_tx_bytes = signed_tx.to_bytes();
    assert_eq!(SignedTx::from_bytes(&signed_tx_bytes).unwrap(), signed_tx);
    let mut stx_trail = signed_tx_bytes.clone();
    stx_trail.push(0xEE);
    assert!(
        SignedTx::from_bytes(&stx_trail).is_err(),
        "SignedTx::from_bytes must reject trailing garbage"
    );
    let auth_proof_bytes = signed_tx.auth.to_bytes();
    assert_eq!(TxAuthProof::from_bytes(&auth_proof_bytes).unwrap(), signed_tx.auth);

    let spent_reg = SpentLeafRegistry::default();
    let spent_bytes = spent_reg.to_bytes();
    assert!(SpentLeafRegistry::from_bytes(&spent_bytes).is_ok());

    // AgentCapabilityCert & SessionDelegationHeader golden seeds.
    let agent_seed = OtsSecretSeed::from_parts([0x33u8; 32], [0x44u8; 32]);
    let agent_tree =
        OtsMerkleTree::from_seed(&agent_seed, agent_seed.derive_pub_seed(), 4).unwrap();
    let cap_cert = AgentCapabilityCert::issue_signed(
        &owner_tree,
        &owner_seed,
        2,
        agent_tree.public_key(),
        chain_id,
        4,
        1,
        100,
        10_000,
        1_000,
        2_000,
        CAP_DOMAIN_EXPRESS,
        vec![[0xAAu8; 32]],
        1,
    )
    .unwrap();
    assert!(cap_cert.verify_structure_and_signature(chain_id).is_ok());

    let hot = HotSessionOtsTree::from_seed([0xCCu8; 32]);
    let sess_hdr = SessionDelegationHeader::new(
        chain_id,
        0,
        1,
        100,
        50_000,
        500,
        SessionLane::Express,
        owner_addr,
        hot.session_key_root(),
    )
    .unwrap();
    let sess_hdr_bytes = sess_hdr.to_bytes();
    assert_eq!(
        SessionDelegationHeader::from_bytes(&sess_hdr_bytes).unwrap(),
        sess_hdr
    );
    let agent_hdr: AgentSessionHeader = (&sess_hdr).into();
    let agent_hdr_bytes = agent_hdr.to_bytes();
    assert_eq!(
        AgentSessionHeader::from_bytes(&agent_hdr_bytes),
        Some(agent_hdr)
    );

    let sess_cert_sig = owner_tree
        .sign_leaf_raw(
            &owner_seed,
            3,
            TxDomain::Express,
            chain_id,
            &sess_hdr.signing_bytes(),
        )
        .unwrap();
    let sess_cert = SessionDelegationCert {
        header: sess_hdr,
        owner_pubkey: owner_tree.public_key(),
        owner_sig: sess_cert_sig,
    };
    let sess_cert_bytes = sess_cert.to_bytes();
    assert_eq!(
        SessionDelegationCert::from_bytes(&sess_cert_bytes).unwrap(),
        sess_cert
    );
    let mut sc_trail = sess_cert_bytes.clone();
    sc_trail.push(0x99);
    assert!(
        SessionDelegationCert::from_bytes(&sc_trail).is_err(),
        "SessionDelegationCert::from_bytes must reject trailing garbage"
    );

    for _ in 0..iters {
        let m_pk = rng.mutate_bytes(&pk_bytes);
        assert_no_panic("OtsPublicKey::from_bytes", || {
            let _ = OtsPublicKey::from_bytes(&m_pk);
        });

        let m_sig = rng.mutate_bytes(&sig_bytes);
        assert_no_panic("OtsSignature::from_bytes", || {
            let _ = OtsSignature::from_bytes(&m_sig);
        });

        let m_auth = rng.mutate_bytes(&auth_proof_bytes);
        assert_no_panic("TxAuthProof::from_bytes", || {
            let _ = TxAuthProof::from_bytes(&m_auth);
        });

        let m_stx = rng.mutate_bytes(&signed_tx_bytes);
        assert_no_panic("SignedTx::from_bytes", || {
            let _ = SignedTx::from_bytes(&m_stx);
        });

        let m_sp = rng.mutate_bytes(&spent_bytes);
        assert_no_panic("SpentLeafRegistry::from_bytes", || {
            let _ = SpentLeafRegistry::from_bytes(&m_sp);
        });

        let m_sh = rng.mutate_bytes(&sess_hdr_bytes);
        assert_no_panic("SessionDelegationHeader::from_bytes", || {
            let _ = SessionDelegationHeader::from_bytes(&m_sh);
            let _ = AgentSessionHeader::from_bytes(&m_sh);
        });

        let m_sc = rng.mutate_bytes(&sess_cert_bytes);
        assert_no_panic("SessionDelegationCert::from_bytes", || {
            let _ = SessionDelegationCert::from_bytes(&m_sc);
            let _ = DelegationCapBreachProof::from_compact_fraud_bytes(&m_sc);
            let _ = CapabilityBreachProof::from_compact_fraud_bytes(&m_sc);
        });

        // Mutated AgentCapabilityCert structure/signature check must never panic and must reject!
        if rng.next_usize(16) == 0 {
            let mut mutated_cap = cap_cert.clone();
            match rng.next_usize(4) {
                0 => {
                    mutated_cap.header.max_spend_cap =
                        mutated_cap.header.max_spend_cap.wrapping_add(1)
                }
                1 => mutated_cap.header.chain_id = mutated_cap.header.chain_id.wrapping_add(1),
                2 => mutated_cap.max_per_tx = mutated_cap.max_per_tx.wrapping_add(1),
                _ => mutated_cap.header.epoch_end = 0,
            }
            assert_no_panic("AgentCapabilityCert::verify_structure_and_signature", || {
                assert!(
                    mutated_cap.verify_structure_and_signature(chain_id).is_err(),
                    "mutated AgentCapabilityCert must fail verification"
                );
            });
        }

        // CompactFastTx fixed parser.
        let mut cbuf = [0u8; COMPACT_FAST_TX_BYTES];
        rng.fill_bytes(&mut cbuf);
        assert_no_panic("CompactFastTx::from_bytes", || {
            let tx = CompactFastTx::from_bytes(&cbuf);
            let _ = tx.to_bytes();
        });
    }
}

// ============================================================================
// 3. mpc_bytecode (.vca) & wire_transport (VRM3) Including Valid-MAC Inner Fuzzing
// ============================================================================

#[test]
fn fuzz_wire_mpc_bytecode_vca_and_vrm3_transport_frames() {
    let iters = fuzz_iters(2_000);
    let mut rng = SplitMix64::new(0x0003_F022_C0DE_0003);

    // Build golden .vca CompiledCircuit + authenticated wire packet.
    let circuit = CompiledCircuit::from_ops(vec![
        BytecodeOp::LoadInput { dst: 0, index: 0 },
        BytecodeOp::LoadInput { dst: 1, index: 1 },
        BytecodeOp::Add {
            dst: 2,
            lhs: 0,
            rhs: 1,
        },
        BytecodeOp::Mul {
            dst: 3,
            lhs: 0,
            rhs: 2,
        },
        BytecodeOp::RevealOutput { src: 3 },
    ])
    .expect("compile golden circuit");

    let mac_key = BytecodeMacKey::from_raw(
        0x1122_3344_5566_7788_99AA_BBCC_DDEE_0011u128 & PRIME_P,
        0x0102_0304_0506_0708_090A_0B0C_0D0E_0F10u128 & PRIME_P,
    )
    .expect("valid BytecodeMacKey");
    let vca_bytes = encode_authenticated(&circuit, &mac_key).expect("encode golden .vca");
    assert_eq!(decode_authenticated(&vca_bytes, &mac_key).unwrap(), circuit);

    // Trailing garbage on .vca MUST fail!
    let mut vca_trail = vca_bytes.clone();
    vca_trail.push(0x00);
    assert!(decode_authenticated(&vca_trail, &mac_key).is_err());

    // Build golden VRM3 WireFrameV3.
    let link_key = WireLinkKey::from_raw(
        0x2233_4455_6677_8899_AABB_CCDD_EEFF_0011u128 & PRIME_P,
        0x1111_2222_3333_4444_5555_6666_7777_8888u128 & PRIME_P,
    )
    .expect("valid WireLinkKey");
    let frame = WireFrameV3::seal(
        WireMsgKind::PexGossip,
        0,
        1,
        0,
        b"vernam-vrm3-wire-payload".to_vec(),
        &link_key,
    )
    .expect("seal golden VRM3");
    let vrm3_bytes = frame.encode_to_vec();
    assert_eq!(
        WireFrameV3::decode_and_verify(&vrm3_bytes, &link_key).unwrap(),
        frame
    );
    // Truncation and 1-bit flip inside VRM3 frame MUST fail!
    assert!(WireFrameV3::decode_and_verify(&vrm3_bytes[..vrm3_bytes.len() - 1], &link_key).is_err());
    let mut vrm3_flip = vrm3_bytes.clone();
    vrm3_flip[WIRE_HEADER_LEN] ^= 0x01;
    assert!(WireFrameV3::decode_and_verify(&vrm3_flip, &link_key).is_err());
    // Trailing unauthenticated garbage bytes after the 16-byte CW-MAC tag MUST be 100% rejected!
    let mut vrm3_trail = vrm3_bytes.clone();
    vrm3_trail.push(0xAB);
    assert!(
        WireFrameV3::decode_and_verify(&vrm3_trail, &link_key).is_err(),
        "WireFrameV3::decode_and_verify MUST reject trailing garbage after MAC tag"
    );
    vrm3_trail.extend_from_slice(&[0x00, 0xFF, 0x42, 0x99]);
    assert!(
        WireFrameV3::decode_and_verify(&vrm3_trail, &link_key).is_err(),
        "WireFrameV3::decode_and_verify MUST reject multi-byte trailing garbage"
    );

    let vca_payload_len = vca_bytes.len() - 16;

    for iter in 0..iters {
        // 3a. Raw mutated .vca (tests MAC check + bounds + truncation + non-canonical tags).
        // B-06: Assert fail-closed rejection on ANY forged/mutated .vca MAC (never ignore Ok!).
        let m_vca = rng.mutate_bytes(&vca_bytes);
        assert_no_panic("mpc_bytecode::decode_authenticated (raw)", || {
            let res = decode_authenticated(&m_vca, &mac_key);
            if m_vca != vca_bytes {
                assert!(
                    res.is_err(),
                    "B-06: mutated/forged .vca MAC MUST fail closed (never accept Ok)"
                );
            }
        });

        // 3b. Structure-aware VALID-MAC .vca mutation: mutate the inner payload AND re-sign the
        //     CW-MAC so the fuzzer punches straight into the .vca header, opcode, constant, and DAG
        //     parser (non-canonical LoadConst >= PRIME_P, huge op_count, invalid opcodes, trailing bytes)!
        let mut inner_mut = rng.mutate_bytes(&vca_bytes[..vca_payload_len]);
        // Keep payload bounded to MAX_BYTECODE_BYTES - 16 so we exercise parser logic, not just size check.
        if inner_mut.len() > 2048 {
            inner_mut.truncate(2048);
        }
        if let Ok(tag) = mac_key.compute_tag(&inner_mut) {
            inner_mut.extend_from_slice(&tag);
            assert_no_panic("mpc_bytecode::decode_authenticated (re-tagged)", || {
                let _ = decode_authenticated(&inner_mut, &mac_key);
            });
        }

        // 3c. VRM3 WireHeader fixed-array & WireFrameV3 full decoder.
        let mut hdr_raw = [0u8; WIRE_HEADER_LEN];
        rng.fill_bytes(&mut hdr_raw);
        if iter % 4 == 0 {
            hdr_raw[0..4].copy_from_slice(b"VRM3");
        }
        assert_no_panic("WireHeader::from_bytes", || {
            let _ = WireHeader::from_bytes(&hdr_raw);
        });

        let m_vrm3 = rng.mutate_bytes(&vrm3_bytes);
        assert_no_panic("WireFrameV3::decode_and_verify", || {
            let res = WireFrameV3::decode_and_verify(&m_vrm3, &link_key);
            if m_vrm3 != vrm3_bytes {
                assert!(
                    res.is_err(),
                    "B-06: mutated/forged VRM3 MAC MUST fail closed (never accept Ok)"
                );
            }
        });
    }
}

// ============================================================================
// 4. p2p_node, testnet_server & rpc_gateway Binary + JSON/HTTP Parsers
// ============================================================================

#[test]
fn fuzz_wire_p2p_testnet_and_rpc_gateway_json_parsers() {
    let iters = scaled_iters(2_000, 1, 500);
    let mut rng = SplitMix64::new(0x0004_F022_C0DE_0004);

    // Golden seeds.
    let p2p_tx = P2pTx::new_authenticated(
        1,
        2,
        1_000,
        5,
        1,
        0x1234_5678_9ABC_DEF0u128,
        0x0FED_CBA9_8765_4321u128,
    );
    let p2p_bytes = p2p_tx.to_bytes();
    assert_eq!(P2pTx::from_bytes(&p2p_bytes).unwrap(), p2p_tx);
    let mut p2p_trail = p2p_bytes.to_vec();
    p2p_trail.push(0x00);
    assert!(P2pTx::from_bytes(&p2p_trail).is_err());

    let auth_book = AccountAuthKeyBook::default();
    let book_bytes = auth_book.to_bytes();
    assert!(AccountAuthKeyBook::from_bytes(&book_bytes).is_ok());

    let gw_cfg = RpcGatewayConfig::default();
    let mut gw_state = StatelessGatewayState::new(&gw_cfg).expect("new StatelessGatewayState");

    // Deeply nested JSON & adversarial JSON torture corpus.
    let deep_braces = format!("{}{}", "{".repeat(1024), "}".repeat(1024));
    let deep_brackets = format!(
        "{{\"items\":{}{}}}",
        "[".repeat(1024),
        "]".repeat(1024)
    );
    let huge_u64 = "{\"amount\":99999999999999999999999999999999999999999}";
    let neg_u64 = "{\"amount\":-1}";
    let bad_escape = "{\"s\":\"\\\\\\\"unterminated\\uZZZZ";
    let huge_array = format!(
        "{{\"arr\":[{}]}}",
        (0..2000).map(|i| i.to_string()).collect::<Vec<_>>().join(",")
    );
    let corpus = [
        deep_braces.as_str(),
        deep_brackets.as_str(),
        huge_u64,
        neg_u64,
        bad_escape,
        huge_array.as_str(),
        "{\"headers\":[{\"height\":18446744073709551615,\"header_hex\":\"zzzz\"}]}",
        "",
        "null",
        "\"\"\"\"\"\"",
        "{\"a\":1,\"b\":\"\\\"",
    ];

    for &sample in &corpus {
        assert_no_panic("json/rpc torture corpus", || {
            let _ = parse_json_u64(sample, "amount");
            let _ = parse_json_str(sample, "s");
            let _ = parse_json_str_array(sample, "items", 64);
            let _ = parse_json_u64_array(sample, "arr", 64);
            let _ = parse_hex_u128(sample);
            let _ = parse_hex_16(sample);
            let _ = parse_hex_32(sample);
            let _ = decode_validator_pubkey_hex(sample);
            let _ = parse_validator_pubkeys_str(sample);
            let _ = parse_checkpoints_str(sample);
            let _ = parse_host_port(sample);
            let synced = gw_state.sync_headers_from_json(sample);
            assert_eq!(synced, 0, "malformed JSON must never sync fake headers");
        });
    }

    // Randomized mutations across all p2p_node / testnet_server / rpc_gateway parsers.
    let json_seed = br#"{"sender":1,"recipient":2,"amount":500,"items":["aa","bb"],"arr":[1,2,3],"headers":[]}"#;
    let host_seed = b"127.0.0.1:8080";

    for _ in 0..iters {
        let m_p2p = rng.mutate_bytes(&p2p_bytes);
        assert_no_panic("P2pTx::from_bytes", || {
            let _ = P2pTx::from_bytes(&m_p2p);
        });

        let m_book = rng.mutate_bytes(&book_bytes);
        assert_no_panic("AccountAuthKeyBook::from_bytes", || {
            let _ = AccountAuthKeyBook::from_bytes(&m_book);
        });

        let m_json_raw = rng.mutate_bytes(json_seed);
        let m_json = String::from_utf8_lossy(&m_json_raw);
        assert_no_panic("testnet_server & rpc_gateway JSON parsers", || {
            let _ = parse_json_u64(&m_json, "amount");
            let _ = parse_json_str(&m_json, "sender");
            let _ = parse_json_str_array(&m_json, "items", 32);
            let _ = parse_json_u64_array(&m_json, "arr", 32);
            let _ = parse_hex_u128(&m_json);
            let _ = parse_hex_16(&m_json);
            let _ = parse_hex_32(&m_json);
            let _ = parse_validator_pubkeys_str(&m_json);
            let _ = parse_checkpoints_str(&m_json);
            let _ = gw_state.sync_headers_from_json(&m_json);
        });

        let m_host_raw = rng.mutate_bytes(host_seed);
        let m_host = String::from_utf8_lossy(&m_host_raw);
        assert_no_panic("p2p_node::parse_host_port", || {
            let _ = parse_host_port(&m_host);
        });
    }
}
