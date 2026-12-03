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

fn run_serve(args: &[String]) -> Result<(), String> {
    let mut bind_addr: Option<String> = None;
    let mut data_dir: Option<PathBuf> = None;
    let mut genesis_path: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--bind" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "missing value for --bind".to_string())?;
                bind_addr = Some(val.clone());
                i += 2;
            }
            "--data-dir" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "missing value for --data-dir".to_string())?;
                data_dir = Some(PathBuf::from(val));
                i += 2;
            }
            "--genesis" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "missing value for --genesis".to_string())?;
                genesis_path = Some(PathBuf::from(val));
                i += 2;
            }
            "-h" | "--help" => {
                print_usage();
                return Ok(());
            }
            other => return Err(format!("unknown serve argument '{other}'")),
        }
    }

    let bind_addr = bind_addr.ok_or_else(|| "serve requires --bind <addr>".to_string())?;
    let data_dir = data_dir.ok_or_else(|| "serve requires --data-dir <dir>".to_string())?;

    let cfg = ServeConfig {
        bind_addr,
        data_dir,
        genesis_path,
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
