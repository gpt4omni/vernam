//! Exercise the installed CLI interface including exit codes and on-disk roundtrips.
use std::fs;
use std::process::{Command, Output};
use vernam_rs::address::{Network, VernamAddress};

fn kit(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_vernam-kit"))
        .args(args)
        .output()
        .unwrap()
}

fn success(args: &[&str]) -> String {
    let out = kit(args);
    assert!(out.status.success(), "{args:?}: {out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn rejected(args: &[&str]) {
    let out = kit(args);
    assert_eq!(out.status.code(), Some(1), "{args:?}: {out:?}");
    assert!(out.stderr.starts_with(b"error:"), "{args:?}: {out:?}");
}

#[test]
fn reject_ignored_subcommands_and_options_before_writing() {
    let path =
        std::env::temp_dir().join(format!("vernam-kit-unwritten-{}.json", std::process::id()));
    let file = path.to_str().unwrap();
    rejected(&["asset", "creat"]);
    rejected(&["subnet", "create"]);
    for (kind, action) in [("asset", "create"), ("subnet", "init")] {
        rejected(&[kind, action, "--network=testnet", "--out"]);
        rejected(&[kind, action, "--network=testnet", "--creator="]);
        rejected(&[
            kind,
            action,
            "--network=testnet",
            "--nonce=1",
            "--nonce",
            "2",
        ]);
        rejected(&[kind, action, "--network=testnet", "--name", "--out", file]);
        rejected(&[
            kind,
            action,
            "--network=testnet",
            "--out",
            file,
            "--suplly=12",
        ]);
        rejected(&[kind, "verify", "--file"]);
    }
    assert!(!path.exists());
}

#[test]
fn creator_formats_match_the_network_aware_address_parser() {
    let addr = VernamAddress::from_bytes([0x12; 32]);
    let upper = addr.to_bech32m(Network::Testnet).to_ascii_uppercase();
    let hex = format!("0X{}", addr.to_hex());
    let create =
        |creator: &str| success(&["asset", "create", "--network=testnet", "--creator", creator]);
    assert_eq!(create(&upper), create(&hex));
    rejected(&["asset", "create", "--network=mainnet", "--creator", &upper]);
    rejected(&[
        "asset",
        "create",
        "--creator",
        &format!("1é{}", "0".repeat(61)),
    ]);
}

#[test]
fn subnet_flags_and_custom_adapter_must_be_unambiguous() {
    for arg in [
        "--x402=false",
        "--mcp=1",
        "--custom-stf=abcéxyz",
        &format!("--custom-stf={}", "a".repeat(65)),
    ] {
        rejected(&["subnet", "init", "--network=testnet", arg]);
    }
    let out = success(&[
        "subnet",
        "init",
        "--network=testnet",
        "--preset=institutional-bft",
        "--mcp",
        "--x402",
        "--custom-stf=runner --mode=1",
    ]);
    assert!(out.contains("x402=true, mcp=true"));
    assert!(out.contains("runner --mode=1"));
}

#[test]
fn verify_exactly_one_file_and_match_creation_hash() {
    let dir = std::env::temp_dir().join(format!("vernam-kit-roundtrip-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    for (kind, action) in [("asset", "create"), ("subnet", "init")] {
        let path = dir.join(format!("{kind} file.json"));
        let file = path.to_str().unwrap();
        let created = success(&[
            kind,
            action,
            "--network",
            "testnet",
            "--name=Example A=B",
            "--out",
            file,
        ]);
        let hash = created
            .lines()
            .find(|line| line.contains("ManifestHash:"))
            .unwrap();
        let verified = success(&[kind, "verify", file]);
        assert!(verified.contains(hash));
        assert!(verified.contains("Example A=B"));
        assert_eq!(verified, success(&[kind, "verify", "--file", file]));
        assert_eq!(
            verified,
            success(&[kind, "verify", &format!("--file={file}")])
        );
        rejected(&[kind, "verify", file, "other.json"]);
        rejected(&[kind, "verify", "other.json", "--file", file]);
        fs::remove_file(path).unwrap();
    }
    fs::remove_dir(dir).unwrap();
}

#[test]
fn help_reflects_the_installed_build() {
    let help = success(&["--help"]);
    assert!(help.contains(env!("CARGO_PKG_VERSION")));
    assert_eq!(help.contains("x402-demo"), !cfg!(feature = "mainnet"));
    assert_eq!(help.contains("vm-bench"), !cfg!(feature = "mainnet"));
    assert_eq!(
        help.contains("trillion-bench"),
        cfg!(all(feature = "bench-sim", not(feature = "mainnet")))
    );
    assert_eq!(help, success(&["asset", "create", "--help"]));
    assert_eq!(help, success(&["subnet", "verify", "-h"]));
}
