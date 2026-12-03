//! Pure-`rustc` (ZERO external crates!) negative-compile security test suite.
//!
//! Invokes stable `rustc --edition 2024 --emit=metadata` with ONLY `vernam_primitives`
//! and `vernam_persist` linked as direct `--extern` crates (mirroring `vernam-node`'s
//! Cargo DAG!) to prove that 11 Ring 0 and Ring 2 security violations are hard
//! compile-time errors.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn find_profile_dir() -> PathBuf {
    let exe = std::env::current_exe().expect("current_exe");
    for anc in exe.ancestors() {
        if let Some(name) = anc.file_name().and_then(|s| s.to_str()) {
            if name == "debug" || name == "release" {
                return anc.to_path_buf();
            }
        }
    }
    exe.parent()
        .expect("exe parent")
        .parent()
        .expect("profile dir")
        .to_path_buf()
}

fn collect_rlibs(dir: &Path, out: &mut Vec<(std::time::SystemTime, PathBuf)>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_rlibs(&path, out);
        } else if let Some(fname) = path.file_name().and_then(|s| s.to_str()) {
            if fname.starts_with("lib") && fname.ends_with(".rlib") {
                let mtime = entry
                    .metadata()
                    .and_then(|m| m.modified())
                    .unwrap_or(std::time::UNIX_EPOCH);
                out.push((mtime, path));
            }
        }
    }
}

fn newest_rlib(rlibs: &[(std::time::SystemTime, PathBuf)], crate_name: &str) -> PathBuf {
    let prefix = format!("lib{crate_name}-");
    let exact = format!("lib{crate_name}.rlib");
    rlibs
        .iter()
        .filter(|(_, p)| {
            p.file_name()
                .and_then(|s| s.to_str())
                .is_some_and(|f| f.starts_with(&prefix) || f == exact)
        })
        .max_by_key(|(t, _)| *t)
        .map(|(_, p)| p.clone())
        .unwrap_or_else(|| panic!("missing rlib for {crate_name}"))
}

fn compile_snippet(name: &str, code: &str) -> (bool, String) {
    let profile_dir = find_profile_dir();
    let mut all_rlibs = Vec::new();
    collect_rlibs(&profile_dir, &mut all_rlibs);

    let prim_rlib = newest_rlib(&all_rlibs, "vernam_primitives");
    let persist_rlib = newest_rlib(&all_rlibs, "vernam_persist");

    let mut dep_dirs = BTreeSet::new();
    for (_, p) in &all_rlibs {
        if let Some(parent) = p.parent() {
            dep_dirs.insert(parent.to_path_buf());
        }
    }

    let work_dir = std::env::temp_dir().join(format!(
        "vernam_compile_fail_{}_{}",
        std::process::id(),
        name
    ));
    let _ = fs::remove_dir_all(&work_dir);
    fs::create_dir_all(&work_dir).expect("create temp dir");
    let src_path = work_dir.join("snippet.rs");
    let out_path = work_dir.join("libsnippet.rmeta");
    fs::write(&src_path, code).expect("write snippet");

    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let mut cmd = Command::new(rustc);
    cmd.arg("--edition=2024")
        .arg("--crate-type=lib")
        .arg("--emit=metadata")
        .arg("-o")
        .arg(&out_path);
    for dir in &dep_dirs {
        cmd.arg("-L").arg(format!("dependency={}", dir.display()));
    }
    cmd.arg("--extern")
        .arg(format!("vernam_primitives={}", prim_rlib.display()))
        .arg("--extern")
        .arg(format!("vernam_persist={}", persist_rlib.display()))
        .arg(&src_path);

    let output = cmd.output().expect("invoke rustc");
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let _ = fs::remove_dir_all(&work_dir);
    (output.status.success(), stderr)
}

#[test]
fn test_ring0_and_ring2_negative_compile_suite() {
    // 0. Positive control: confirms the rustc harness compiles valid Ring 0 + Ring 2 usage.
    let (ok, stderr) = compile_snippet(
        "positive_control",
        r#"
        use vernam_primitives::field::{PublicField, SecretField};
        use vernam_primitives::cw_mac::OneTimeCwKey;
        use vernam_persist::KernelStateHeader;
        pub fn valid_usage(h: &KernelStateHeader) -> u64 {
            let _p = PublicField::new(7).unwrap();
            let s1 = SecretField::new(11).unwrap();
            let s2 = SecretField::new(11).unwrap();
            assert!(s1.ct_eq(&s2));
            let k = OneTimeCwKey::new(3, 5).unwrap();
            let _ = k.mac_bytes(1, b"ok");
            h.height()
        }
        "#,
    );
    assert!(ok, "positive control failed to compile:\n{stderr}");

    // Negative compile cases: EVERY case MUST fail compilation with the expected error!
    let cases: &[(&str, &str, &[&str])] = &[
        (
            "01_reuse_one_time_cw_key",
            r#"
            use vernam_primitives::cw_mac::OneTimeCwKey;
            pub fn bad() {
                let k = OneTimeCwKey::new(3, 5).unwrap();
                let _ = k.mac_bytes(1, b"first");
                let _ = k.mac_bytes(1, b"second");
            }
            "#,
            &["E0382", "use of moved value"],
        ),
        (
            "02_clone_one_time_beaver_triple",
            r#"
            use vernam_primitives::spdz::OneTimeBeaverTriple;
            pub fn bad(t: &OneTimeBeaverTriple) -> OneTimeBeaverTriple {
                (*t).clone()
            }
            "#,
            &["E0599", "no method named `clone`"],
        ),
        (
            "03_forged_public_field_constructor",
            r#"
            use vernam_primitives::field::{PRIME_P, PublicField};
            pub fn bad() -> PublicField {
                PublicField(PRIME_P)
            }
            "#,
            &["E0423", "private", "tuple struct"],
        ),
        (
            "04_forged_secret_field_constructor",
            r#"
            use vernam_primitives::field::SecretField;
            pub fn bad() -> SecretField {
                SecretField(0)
            }
            "#,
            &["E0423", "private", "tuple struct"],
        ),
        (
            "05_secret_field_eq_operator_forbidden",
            r#"
            use vernam_primitives::field::SecretField;
            pub fn bad(a: SecretField, b: SecretField) -> bool {
                a == b
            }
            "#,
            &["E0369", "binary operation `==` cannot be applied"],
        ),
        (
            "06_forged_verified_auth_and_qc",
            r#"
            use vernam_primitives::domains::{DomainTag, ReplayContext};
            use vernam_primitives::proof_tokens::{PhaseHeaderFinality, VerifiedQuorumCert};
            pub fn bad() -> VerifiedQuorumCert<PhaseHeaderFinality> {
                VerifiedQuorumCert {
                    context: ReplayContext::new(1, 0, 0, 0, DomainTag::BftHeaderFinality),
                    height: 1,
                    view: 0,
                    digest: [0u8; 32],
                    signer_count: 3,
                    committee_root: [0u8; 32],
                    _phase: core::marker::PhantomData,
                }
            }
            "#,
            &["E0451", "private"],
        ),
        (
            "07_mutate_kernel_state_header_private_field",
            r#"
            use vernam_persist::KernelStateHeader;
            pub fn bad(h: &mut KernelStateHeader) {
                h.height = 999;
            }
            "#,
            &["E0616", "private"],
        ),
        (
            "08_direct_vernam_kernel_import_blocked",
            r#"
            pub fn bad() {
                let _ = vernam_kernel::commit_gate::KernelEngine::from_genesis;
            }
            "#,
            &["E0433", "unresolved"],
        ),
        (
            "09_forged_one_time_ots_leaf_without_wal",
            r#"
            use vernam_persist::OneTimeOtsLeaf;
            pub fn bad() -> OneTimeOtsLeaf {
                OneTimeOtsLeaf {
                    leaf_index: 0,
                    msg_digest: [0u8; 32],
                    tier: 1,
                }
            }
            "#,
            &["E0451", "private"],
        ),
        (
            "10_smuggle_exclusive_opening_token_across_threads",
            r#"
            use vernam_primitives::spdz::{EpochTaintLatch, SpdzKernelError, verify_mac_residuals_with_token};
            use vernam_primitives::field::SecretField;
            pub fn bad(latch: &EpochTaintLatch) {
                let _ = latch.with_exclusive_opening(|tok| {
                    std::thread::scope(|s| {
                        s.spawn(|| {
                            let _ = tok.opening_seq();
                        });
                    });
                    let receipt = verify_mac_residuals_with_token(tok, &[SecretField::ZERO])?;
                    Ok::<_, SpdzKernelError>(((), receipt))
                });
            }
            "#,
            &["E0277", "Sync", "Send"],
        ),
        (
            "11_escape_verified_mac_receipt_from_closure",
            r#"
            use vernam_primitives::spdz::{EpochTaintLatch, SpdzKernelError, VerifiedMacReceipt, verify_mac_residuals_with_token};
            use vernam_primitives::field::SecretField;
            pub fn bad<'outer>(latch: &EpochTaintLatch) -> Option<VerifiedMacReceipt<'outer>> {
                let mut leaked: Option<VerifiedMacReceipt<'outer>> = None;
                let _ = latch.with_exclusive_opening(|tok| {
                    let receipt = verify_mac_residuals_with_token(tok, &[SecretField::ZERO])?;
                    leaked = Some(receipt);
                    let receipt2 = verify_mac_residuals_with_token(tok, &[SecretField::ZERO])?;
                    Ok::<_, SpdzKernelError>(((), receipt2))
                });
                leaked
            }
            "#,
            &["E0521", "E0597", "lifetime", "escaped"],
        ),
        (
            "12_clone_epoch_share_token_forbidden",
            r#"
            use vernam_primitives::spdz::EpochShareToken;
            pub fn bad<'a>(tok: &EpochShareToken<'a>) -> EpochShareToken<'a> {
                tok.clone()
            }
            "#,
            &["E0599", "no method named `clone`", "mismatched types"],
        ),
        (
            "13_unauthenticated_spdz_value_share_opening_forbidden",
            r#"
            use vernam_primitives::spdz::SpdzWireShare;
            pub fn bad(s: &SpdzWireShare) {
                let _ = s.value_share_for_opening();
            }
            "#,
            &["E0061", "argument", "takes 1"],
        ),
        (
            "14_standalone_open_shielded_pool_bypass_removed",
            r#"
            use vernam_persist::DurableKernel;
            pub fn bad(dk: &mut DurableKernel) {
                let _ = dk.open_shielded_pool(1000);
            }
            "#,
            &["E0599", "no method named `open_shielded_pool`"],
        ),
    ];

    for &(name, code, expected_any) in cases {
        let (compiled, stderr) = compile_snippet(name, code);
        assert!(
            !compiled,
            "Negative-compile case `{name}` unexpectedly compiled cleanly!"
        );
        assert!(
            expected_any.iter().any(|needle| stderr.contains(needle)),
            "Negative-compile case `{name}` failed with unexpected error:\n{stderr}"
        );
    }
}
