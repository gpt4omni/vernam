//! Ultra-minimal Vernam (VRNM) v6.2 production mainnet node CLI (`vernam-node`).

#![forbid(unsafe_code)]

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use vernam_mainnet_node::{
    MinimalNodeServer, NODE_VERSION, ServeConfig, audit_surface_report, verify_genesis_file,
};

fn print_usage() {
    println!(
        "vernam-node {NODE_VERSION} (ultra-minimal zero-dependency mainnet node)\n\
         \n\
         USAGE:\n\
           vernam-node genesis verify <path>\n\
           vernam-node audit-surface\n\
           vernam-node serve --bind <addr> --data-dir <dir> [--genesis <path>]\n\
           vernam-node --version\n\
           vernam-node --help"
    );
}

fn parse_serve_args(args: &[String]) -> Result<Option<ServeConfig>, String> {
    let mut bind_addr: Option<String> = None;
    let mut data_dir: Option<PathBuf> = None;
    let mut genesis_path: Option<PathBuf> = None;

    let mut args = args.iter().map(String::as_str);
    while let Some(flag) = args.next() {
        let mut value = || {
            args.next()
                .filter(|s| !s.is_empty() && !s.starts_with("--") && *s != "-h")
                .ok_or_else(|| format!("missing value for {flag}"))
        };
        match flag {
            "--bind" if bind_addr.is_none() => bind_addr = Some(value()?.to_owned()),
            "--data-dir" if data_dir.is_none() => data_dir = Some(PathBuf::from(value()?)),
            "--genesis" if genesis_path.is_none() => genesis_path = Some(PathBuf::from(value()?)),
            "--bind" | "--data-dir" | "--genesis" => return Err(format!("duplicate {flag}")),
            "-h" | "--help" => return Ok(None),
            other => return Err(format!("unknown serve argument '{other}'")),
        }
    }

    let bind_addr = bind_addr.ok_or_else(|| "serve requires --bind <addr>".to_string())?;
    let data_dir = data_dir.ok_or_else(|| "serve requires --data-dir <dir>".to_string())?;

    Ok(Some(ServeConfig {
        bind_addr,
        data_dir,
        genesis_path,
    }))
}

fn run_serve(args: &[String]) -> Result<(), String> {
    let Some(cfg) = parse_serve_args(args)? else {
        print_usage();
        return Ok(());
    };
    let server = MinimalNodeServer::bind_and_open(&cfg).map_err(|e| e.to_string())?;
    let snap = server.snapshot().map_err(|e| e.to_string())?;
    eprintln!(
        "[vernam-node] v{NODE_VERSION} listening on http://{} | chain_id={} | height={} | boot_sync_pending={} | frozen={}",
        server.local_addr(),
        snap.chain_id,
        snap.height,
        snap.boot_sync_pending,
        snap.frozen
    );
    server.serve_until_shutdown().map_err(|e| e.to_string())
}

fn run(args: &[String]) -> Result<(), String> {
    let Some(cmd) = args.first().map(String::as_str) else {
        print_usage();
        return Err("missing subcommand".to_string());
    };
    match cmd {
        "-h" | "--help" => {
            print_usage();
            Ok(())
        }
        "-V" | "--version" => {
            println!("vernam-node {NODE_VERSION}");
            Ok(())
        }
        "audit-surface" => {
            if args.len() != 1 {
                return Err("audit-surface takes no arguments".to_string());
            }
            print!("{}", audit_surface_report());
            Ok(())
        }
        "genesis" => {
            if args.get(1).map(String::as_str) != Some("verify") || args.len() != 3 {
                return Err("usage: vernam-node genesis verify <path>".to_string());
            }
            let summary = verify_genesis_file(&args[2]).map_err(|e| e.to_string())?;
            println!("{}", summary.pass_line());
            Ok(())
        }
        "serve" => run_serve(&args[1..]),
        other => Err(format!("unknown subcommand '{other}'")),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &[&str]) -> Result<Option<ServeConfig>, String> {
        parse_serve_args(&args.iter().map(|s| s.to_string()).collect::<Vec<_>>())
    }

    #[test]
    fn serve_rejects_missing_values_and_duplicate_flags() {
        for flag in ["--bind", "--data-dir", "--genesis"] {
            for next in ["", "--help", "-h", "--bind"] {
                assert_eq!(
                    parse(&[flag, next]).unwrap_err(),
                    format!("missing value for {flag}")
                );
            }
            assert_eq!(
                parse(&[flag, "one", flag, "two"]).unwrap_err(),
                format!("duplicate {flag}")
            );
        }
    }

    #[test]
    fn serve_accepts_help_and_reordered_flags() {
        assert!(parse(&["--help"]).unwrap().is_none());
        let cfg = parse(&[
            "--data-dir",
            "data",
            "--genesis",
            "chain.json",
            "--bind",
            "127.0.0.1:0",
        ])
        .unwrap()
        .unwrap();
        assert_eq!(cfg.data_dir, PathBuf::from("data"));
        assert_eq!(cfg.genesis_path, Some(PathBuf::from("chain.json")));
        assert_eq!(cfg.bind_addr, "127.0.0.1:0");
    }
}
