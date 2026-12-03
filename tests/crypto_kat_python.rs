//! Independent Python 3 Known-Answer Test (KAT) cross-check for custom Rust crypto primitives:
//! 1. NIST FIPS 202 `SHA3-256` and `SHAKE256` (`vernam-primitives::keccak256` & `vernam-rs::keccak`)
//!    cross-checked against Python's stdlib `hashlib.sha3_256` and `hashlib.shake_256`.
//! 2. Prime field `GF(2^127 - 1)` (`vernam-primitives::field::FieldElement`) add/sub/mul/inv/pow
//!    cross-checked against Python arbitrary-precision `int % ((1 << 127) - 1)`.
//! 3. Post-quantum asymmetric WOTS+ (`w = 16`, 67 chains) + Merkle authentication tree
//!    (`vernam-primitives::proof_tokens::PqSignerKey`) cross-checked byte-for-byte against an
//!    independent pure-Python reference implementation written directly from the specification.

use std::io::Write;
use std::process::{Command, Stdio};

use vernam_primitives::field::{PRIME_P, add_mod, inv_mod, mul_mod, pow_mod, sub_mod};
use vernam_primitives::keccak256::sha3_256;
use vernam_primitives::proof_tokens::{PqSignerKey, WOTS_CHAINS};
use vernam_rs::keccak::{sha3_256 as root_sha3_256, shake256};

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn run_python3(script: &str, stdin_data: &str) -> String {
    let mut child = Command::new("python3")
        .arg("-c")
        .arg(script)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("python3 must be installed to run independent crypto KAT cross-checks");
    child
        .stdin
        .as_mut()
        .expect("stdin")
        .write_all(stdin_data.as_bytes())
        .expect("write stdin");
    let output = child.wait_with_output().expect("wait python3");
    assert!(
        output.status.success(),
        "python3 KAT verifier failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("utf8 stdout")
}

#[test]
fn kat_python_keccak_sha3_and_shake256() {
    let mut vectors = String::new();
    let test_lens: Vec<usize> = (0..=40)
        .chain([64, 71, 72, 73, 134, 135, 136, 137, 138, 271, 272, 273, 512, 1024])
        .collect();
    for len in test_lens {
        let msg: Vec<u8> = (0..len)
            .map(|i| ((i.wrapping_mul(73).wrapping_add(len.wrapping_mul(17))) & 0xFF) as u8)
            .collect();
        let d_prim = sha3_256(&msg);
        let d_root = root_sha3_256(&msg);
        assert_eq!(d_prim, d_root, "primitives vs root SHA3-256 diverged at len={len}");
        let mut xof = [0u8; 97];
        shake256(&msg, &mut xof);
        vectors.push_str(&format!(
            "{}|{}|{}\n",
            hex_encode(&msg),
            hex_encode(&d_prim),
            hex_encode(&xof)
        ));
    }

    let py = r#"
import hashlib, sys
count = 0
for line in sys.stdin:
    line = line.rstrip("\r\n")
    if not line:
        continue
    msg_hex, sha_hex, xof_hex = line.split("|")
    msg = bytes.fromhex(msg_hex)
    exp_sha = hashlib.sha3_256(msg).hexdigest()
    exp_xof = hashlib.shake_256(msg).hexdigest(97)
    assert exp_sha == sha_hex, f"SHA3 mismatch len={len(msg)}: {exp_sha} != {sha_hex}"
    assert exp_xof == xof_hex, f"SHAKE256 mismatch len={len(msg)}: {exp_xof} != {xof_hex}"
    count += 1
print(f"OK {count}")
"#;
    let out = run_python3(py, &vectors);
    assert!(out.starts_with("OK "), "unexpected python output: {out}");
}

#[test]
fn kat_python_gf_2_127_minus_1_field_arithmetic() {
    let mut lines = String::new();
    let edge_vals: [u128; 10] = [
        0,
        1,
        2,
        3,
        PRIME_P - 1,
        PRIME_P - 2,
        (1u128 << 64) - 1,
        1u128 << 64,
        (1u128 << 126) - 1,
        1u128 << 126,
    ];
    let mut state: u128 = 0x5652_4E4D_CAFE_BABE_1234_5678_9ABC_DEF1;
    let mut next_u128 = || -> u128 {
        state = state
            .wrapping_mul(6364136223846793005u128)
            .wrapping_add(1442695040888963407u128);
        let hi = state;
        state = state
            .wrapping_mul(6364136223846793005u128)
            .wrapping_add(1442695040888963407u128);
        ((hi << 64) ^ state) % PRIME_P
    };

    let mut pairs: Vec<(u128, u128)> = Vec::new();
    for &a in &edge_vals {
        for &b in &edge_vals {
            pairs.push((a, b));
        }
    }
    for _ in 0..200 {
        pairs.push((next_u128(), next_u128()));
    }

    for (a_raw, b_raw) in pairs {
        let sum = add_mod(a_raw, b_raw);
        let diff = sub_mod(a_raw, b_raw);
        let prod = mul_mod(a_raw, b_raw);
        let inv_a = inv_mod(a_raw).unwrap_or(0);
        let exp: u64 = (b_raw as u64) & 0xFFFF;
        let pwr = pow_mod(a_raw, exp as u128);
        lines.push_str(&format!(
            "{a_raw} {b_raw} {sum} {diff} {prod} {inv_a} {exp} {pwr}\n"
        ));
    }

    let py = r#"
import sys
P = (1 << 127) - 1
count = 0
for line in sys.stdin:
    line = line.strip()
    if not line:
        continue
    a, b, s, d, m, inv_a, exp, pwr = map(int, line.split())
    assert (a + b) % P == s, f"add mismatch for ({a}, {b})"
    assert (a - b) % P == d, f"sub mismatch for ({a}, {b})"
    assert (a * b) % P == m, f"mul mismatch for ({a}, {b})"
    exp_inv = 0 if a == 0 else pow(a, P - 2, P)
    assert exp_inv == inv_a, f"inv mismatch for {a}: {exp_inv} != {inv_a}"
    assert pow(a, exp, P) == pwr, f"pow mismatch for ({a}, {exp})"
    count += 1
print(f"OK {count}")
"#;
    let out = run_python3(py, &lines);
    assert!(out.starts_with("OK 300"), "unexpected python output: {out}");
}

#[test]
fn kat_python_wots_plus_merkle_independent_reference() {
    let seed = [0xA5u8; 32];
    let tree_height = 3u8; // 8 leaves
    let signer = PqSignerKey::from_seed(seed, tree_height).expect("keygen");
    let pk = signer.public_key();
    let msg = sha3_256(b"VRNM-V5.3-INDEPENDENT-PYTHON-WOTS-KAT");
    let leaf_idx = 5u64;
    let sig = signer.sign_digest(leaf_idx, &msg).expect("sign");

    let mut payload = String::new();
    payload.push_str(&format!(
        "{} {} {} {} {} {}\n",
        hex_encode(&seed),
        tree_height,
        leaf_idx,
        hex_encode(&msg),
        hex_encode(&pk),
        hex_encode(&sig.pk_salt),
    ));
    for c in 0..WOTS_CHAINS {
        payload.push_str(&format!("CHAIN {c} {}\n", hex_encode(&sig.wots_chains[c])));
    }
    for lvl in 0..(tree_height as usize) {
        payload.push_str(&format!("AUTH {lvl} {}\n", hex_encode(&sig.auth_path[lvl])));
    }

    let py = r#"
import hashlib, struct, sys

def h(*parts):
    m = hashlib.sha3_256()
    for p in parts:
        m.update(p)
    return m.digest()

def wots_nibbles(digest):
    nibs = []
    csum = 0
    for b in digest:
        hi = (b >> 4) & 0x0F
        lo = b & 0x0F
        nibs.extend([hi, lo])
        csum += (15 - hi) + (15 - lo)
    nibs.extend([(csum >> 8) & 0x0F, (csum >> 4) & 0x0F, csum & 0x0F])
    return nibs

def chain_step(pk_salt, leaf, c, step, val):
    return h(b"VRNM-WOTS-F-V1", pk_salt, struct.pack("<Q", leaf), bytes([c, step]), val)

def chain_advance(pk_salt, leaf, c, start, end, val):
    for s in range(start, end):
        val = chain_step(pk_salt, leaf, c, s, val)
    return val

def leaf_hash_from_tips(pk_salt, height, leaf, tips):
    return h(b"VRNM-WOTS-LEAF-V1", pk_salt, bytes([height]), struct.pack("<Q", leaf), *tips)

def leaf_hash(seed, pk_salt, height, leaf):
    tips = []
    for c in range(67):
        sk = h(b"VRNM-WOTS-SK-V1", seed, struct.pack("<Q", leaf), bytes([c]))
        tips.append(chain_advance(pk_salt, leaf, c, 0, 15, sk))
    return leaf_hash_from_tips(pk_salt, height, leaf, tips)

lines = [l.strip() for l in sys.stdin if l.strip()]
seed_h, th_s, leaf_s, msg_h, pk_h, salt_h = lines[0].split()
seed = bytes.fromhex(seed_h)
th = int(th_s)
leaf_idx = int(leaf_s)
msg = bytes.fromhex(msg_h)
rust_pk = bytes.fromhex(pk_h)
rust_salt = bytes.fromhex(salt_h)

# 1. Independently derive pk_salt and full Merkle tree + public key root
pk_salt = h(b"VRNM-PQ-SALT-V1", seed, bytes([th]))
assert pk_salt == rust_salt, "pk_salt mismatch"

nodes = [leaf_hash(seed, pk_salt, th, i) for i in range(1 << th)]
cur = nodes
auth_expected = []
idx = leaf_idx
for lvl in range(th):
    auth_expected.append(cur[idx ^ 1])
    nxt = []
    for p in range(len(cur) // 2):
        nxt.append(h(b"VRNM-OTS-NODE-V1", pk_salt, bytes([lvl]), struct.pack("<Q", p), cur[2*p], cur[2*p+1]))
    cur = nxt
    idx >>= 1
merkle_root = cur[0]
expected_pk = h(b"VRNM-PQ-PK-V1", bytes([th]), pk_salt, merkle_root)
assert expected_pk == rust_pk, "PqPublicKey root mismatch"

# 2. Independently verify every WOTS+ chain element & auth path sibling AND reconstruct pk from signature
nibs = wots_nibbles(msg)
rust_chains = {}
rust_auth = {}
for line in lines[1:]:
    kind, k, v = line.split()
    if kind == "CHAIN":
        rust_chains[int(k)] = bytes.fromhex(v)
    elif kind == "AUTH":
        rust_auth[int(k)] = bytes.fromhex(v)

recovered_tips = []
for c in range(67):
    sk = h(b"VRNM-WOTS-SK-V1", seed, struct.pack("<Q", leaf_idx), bytes([c]))
    exp_sig_elem = chain_advance(pk_salt, leaf_idx, c, 0, nibs[c], sk)
    assert rust_chains[c] == exp_sig_elem, f"WOTS chain {c} signature mismatch"
    recovered_tips.append(chain_advance(pk_salt, leaf_idx, c, nibs[c], 15, rust_chains[c]))

node = leaf_hash_from_tips(pk_salt, th, leaf_idx, recovered_tips)
idx = leaf_idx
for lvl in range(th):
    assert rust_auth[lvl] == auth_expected[lvl], f"auth path level {lvl} mismatch"
    sib = rust_auth[lvl]
    parent = idx >> 1
    if (idx & 1) == 0:
        node = h(b"VRNM-OTS-NODE-V1", pk_salt, bytes([lvl]), struct.pack("<Q", parent), node, sib)
    else:
        node = h(b"VRNM-OTS-NODE-V1", pk_salt, bytes([lvl]), struct.pack("<Q", parent), sib, node)
    idx = parent

recovered_pk = h(b"VRNM-PQ-PK-V1", bytes([th]), pk_salt, node)
assert recovered_pk == rust_pk, "verified signature failed to reconstruct PqPublicKey"
print("OK WOTS+67+MERKLE")
"#;
    let out = run_python3(py, &payload);
    assert!(out.starts_with("OK WOTS+67+MERKLE"), "unexpected python output: {out}");
}
