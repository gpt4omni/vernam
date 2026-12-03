//! Ring 3: Byte-Offset Power-Loss, ENOSPC, Bit-Flip & Rollback Storage Fuzzer
//! (`tests/nest_fuzz_crash_storage.rs`).
//!
//! Exercises `CrashSafeChainStore` (`src/storage.rs`), `OtsKeystoreWal` (`src/ots_wal.rs`),
//! and `WalPadBook` (`src/otp.rs`) across deterministic fault injection:
//! - Truncation at every critical offset (0 bytes, mid-header, mid-payload, trailing garbage,
//!   mid-WAL record boundary, full WAL/snapshot deletion after HWM commit),
//! - Single-bit flips across snapshot, WAL, keyfile, HWM tape, OTS keystore/WAL, and OTP files,
//! - Stale snapshot / stale WAL rollback attacks (height h -> h - 1),
//! - Simulated power loss between burn-in-WAL and sign / data-slot wipe on OtsKeystoreWal & WalPadBook.
//!
//! Asserts:
//! (a) Recovery NEVER returns corrupt or torn state,
//! (b) OtsKeystoreWal NEVER re-issues a previously burned leaf index after crash,
//! (c) WalPadBook NEVER re-issues a burned OTP page after crash,
//! (d) WAL deletion, truncation, and rollback fail closed cleanly.

use std::collections::BTreeSet;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use vernam_rs::address::Network;
use vernam_rs::otp::{PadPage, WalPadBook};
use vernam_rs::ots_sig::{OtsSecretSeed, TxDomain};
use vernam_rs::ots_wal::OtsKeystoreWal;
use vernam_rs::storage::{
    CrashSafeChainStore, PersistedChainSnapshot, PersistedExpressAccount, WalDeltaEvent,
};

// ============================================================================
// Deterministic PRNG & Isolated Temp Dir Helpers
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

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Self {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "vernam_nest_crash_{label}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn copy_dir_files(src: &Path, dst: &Path) {
    let _ = fs::remove_dir_all(dst);
    fs::create_dir_all(dst).expect("mkdir dst");
    for entry in fs::read_dir(src).expect("read_dir src") {
        let entry = entry.expect("dir entry");
        let p = entry.path();
        let name = p.file_name().unwrap();
        if p.is_file() {
            // Skip lock files if present.
            if name == ".ots.lock" || name == ".vernam.lock" || name == "ots.lock" {
                continue;
            }
            fs::copy(&p, dst.join(name)).expect("copy file");
        } else if p.is_dir() {
            copy_dir_files(&p, &dst.join(name));
        }
    }
}

fn make_snapshot(height: u64, bal0: u64, bal1: u64) -> PersistedChainSnapshot {
    PersistedChainSnapshot {
        blocks_finalized: height,
        express_txs: height * 3,
        circulating_supply: bal0 + bal1,
        total_burned: height * 10,
        express_accounts: vec![
            PersistedExpressAccount {
                account_id: 0,
                balance: bal0,
                nonce: height,
            },
            PersistedExpressAccount {
                account_id: 1,
                balance: bal1,
                nonce: height,
            },
        ],
        recent_events: vec![format!("height:{height}")],
        ..Default::default()
    }
}

fn make_wal_event(seq: u64) -> WalDeltaEvent {
    WalDeltaEvent::ExpressTransfer {
        sender: 0,
        recipient: 1,
        amount: 100 + seq,
        sender_nonce: seq,
        block_height: 10 + seq,
        next_page_id: 50 + seq,
        fee_burned: 20,
    }
}

// ============================================================================
// 1. CrashSafeChainStore: Byte-Offset Truncation, Bit-Flips, Trailing Garbage & Rollback
// ============================================================================

#[test]
fn fuzz_crash_storage_chain_store_truncation_bitflip_and_rollback() {
    let bitflip_iters = scaled_iters(400, 25, 64);
    let mut rng = SplitMix64::new(0xC2A5_0001_5702_A6E1);

    // Prepare golden store at height h-1 (snapshot 1) and height h (snapshot 2 + 4 WAL records).
    let base_dir = TempDirGuard::new("chain_base");
    let stale_h_minus_1 = TempDirGuard::new("chain_stale_hm1");
    let stale_mid_wal = TempDirGuard::new("chain_stale_midwal");

    let snap_h1 = make_snapshot(1, 50_000, 50_000);
    let snap_h2 = make_snapshot(2, 49_000, 51_000);
    let wal_events: Vec<WalDeltaEvent> = (1..=4).map(make_wal_event).collect();

    let (snap_path_name, wal_path_name, key_path_name, tape_path_name) = {
        let mut store = CrashSafeChainStore::open(base_dir.path()).expect("open fresh store");
        store.save_snapshot(&snap_h1).expect("save snap h-1");
        copy_dir_files(base_dir.path(), stale_h_minus_1.path());

        store.save_snapshot(&snap_h2).expect("save snap h");
        store.append_wal(&wal_events[0]).expect("wal 1");
        store.append_wal(&wal_events[1]).expect("wal 2");
        copy_dir_files(base_dir.path(), stale_mid_wal.path());

        store.append_wal(&wal_events[2]).expect("wal 3");
        store.append_wal(&wal_events[3]).expect("wal 4");

        // Verify clean load of golden state.
        let (loaded_snap, loaded_wal) = store.load_latest().expect("golden load");
        assert_eq!(loaded_snap.as_ref(), Some(&snap_h2));
        assert_eq!(loaded_wal, wal_events);

        (
            store.snapshot_path().file_name().unwrap().to_os_string(),
            store.wal_path().file_name().unwrap().to_os_string(),
            store.key_path().file_name().unwrap().to_os_string(),
            store.pad_tape_path().file_name().unwrap().to_os_string(),
        )
    };

    // 1a. Truncate snapshot at every critical offset (0, 1, 4, 8, mid-header, mid-payload, len-1)
    //     + trailing garbage -> MUST fail closed (never return torn snapshot!).
    let orig_snap = fs::read(base_dir.path().join(&snap_path_name)).expect("read orig snap");
    let snap_offsets = [
        0usize,
        1,
        4,
        7,
        8,
        12,
        16,
        24,
        32,
        orig_snap.len() / 3,
        orig_snap.len() / 2,
        orig_snap.len().saturating_sub(17),
        orig_snap.len().saturating_sub(1),
    ];
    for &cut in &snap_offsets {
        if cut >= orig_snap.len() {
            continue;
        }
        let work = TempDirGuard::new("snap_trunc");
        copy_dir_files(base_dir.path(), work.path());
        fs::write(work.path().join(&snap_path_name), &orig_snap[..cut]).unwrap();
        let res = CrashSafeChainStore::open(work.path()).and_then(|s| s.load_latest());
        assert!(
            res.is_err(),
            "truncated snapshot at offset {cut}/{} MUST fail closed!",
            orig_snap.len()
        );
    }

    // Trailing garbage appended to snapshot -> MUST fail closed!
    {
        let work = TempDirGuard::new("snap_trail");
        copy_dir_files(base_dir.path(), work.path());
        let mut with_garbage = orig_snap.clone();
        with_garbage.extend_from_slice(&[0xDE, 0xAD, 0xBE, 0xEF]);
        fs::write(work.path().join(&snap_path_name), &with_garbage).unwrap();
        let res = CrashSafeChainStore::open(work.path()).and_then(|s| s.load_latest());
        assert!(res.is_err(), "snapshot with trailing garbage MUST fail closed!");
    }

    // 1b. Truncate WAL at critical offsets (0, mid-header, mid-record, record boundaries, len-1)
    //     + full WAL deletion after HWM commit + trailing garbage -> MUST fail closed!
    let orig_wal = fs::read(base_dir.path().join(&wal_path_name)).expect("read orig wal");
    let wal_offsets = [
        0usize,
        1,
        4,
        8,
        12,
        20,
        orig_wal.len() / 4,
        orig_wal.len() / 2,
        (orig_wal.len() * 3) / 4,
        orig_wal.len().saturating_sub(16),
        orig_wal.len().saturating_sub(1),
    ];
    for &cut in &wal_offsets {
        if cut >= orig_wal.len() {
            continue;
        }
        let work = TempDirGuard::new("wal_trunc");
        copy_dir_files(base_dir.path(), work.path());
        fs::write(work.path().join(&wal_path_name), &orig_wal[..cut]).unwrap();
        let res = CrashSafeChainStore::open(work.path()).and_then(|s| s.load_latest());
        assert!(
            res.is_err(),
            "truncated WAL at offset {cut}/{} after HWM commit MUST fail closed!",
            orig_wal.len()
        );
    }

    // Full WAL deletion after HWM commit -> MUST fail closed (H-40 rollback protection)!
    {
        let work = TempDirGuard::new("wal_del");
        copy_dir_files(base_dir.path(), work.path());
        fs::remove_file(work.path().join(&wal_path_name)).unwrap();
        let res = CrashSafeChainStore::open(work.path()).and_then(|s| s.load_latest());
        assert!(res.is_err(), "deleted WAL after HWM commit MUST fail closed!");
    }

    // Full snapshot deletion after HWM commit -> MUST fail closed (H-25 rollback protection)!
    {
        let work = TempDirGuard::new("snap_del");
        copy_dir_files(base_dir.path(), work.path());
        fs::remove_file(work.path().join(&snap_path_name)).unwrap();
        let res = CrashSafeChainStore::open(work.path()).and_then(|s| s.load_latest());
        assert!(res.is_err(), "deleted snapshot after HWM commit MUST fail closed!");
    }

    // Trailing garbage appended to WAL:
    // - A full-length corrupted record (>= 16 bytes) MUST fail closed!
    // - A strictly partial (< 16 bytes) simulated crash tail after all 4 HWM-committed records
    //   must either fail closed OR cleanly truncate the uncommitted tail and return the EXACT
    //   golden (snap_h2, wal_events) with ZERO corruption!
    {
        let work = TempDirGuard::new("wal_trail_full");
        copy_dir_files(base_dir.path(), work.path());
        let mut bad_wal = orig_wal.clone();
        bad_wal.extend_from_slice(&[0xAAu8; 32]);
        fs::write(work.path().join(&wal_path_name), &bad_wal).unwrap();
        let res = CrashSafeChainStore::open(work.path()).and_then(|s| s.load_latest());
        assert!(res.is_err(), "WAL with corrupted full trailing record MUST fail closed!");
    }
    {
        let work = TempDirGuard::new("wal_trail_torn");
        copy_dir_files(base_dir.path(), work.path());
        let mut torn_wal = orig_wal.clone();
        torn_wal.extend_from_slice(&[0x01, 0x02, 0x03, 0x04, 0x05]);
        fs::write(work.path().join(&wal_path_name), &torn_wal).unwrap();
        match CrashSafeChainStore::open(work.path()).and_then(|s| s.load_latest()) {
            Err(_) => {}
            Ok((loaded_snap, loaded_wal)) => {
                assert_eq!(loaded_snap.as_ref(), Some(&snap_h2));
                assert_eq!(loaded_wal, wal_events);
            }
        }
    }

    // 1c. Rollback attacks: replace snapshot with stale height h-1 OR replace WAL with stale mid-WAL!
    {
        let work = TempDirGuard::new("rollback_snap");
        copy_dir_files(base_dir.path(), work.path());
        fs::copy(
            stale_h_minus_1.path().join(&snap_path_name),
            work.path().join(&snap_path_name),
        )
        .unwrap();
        let res = CrashSafeChainStore::open(work.path()).and_then(|s| s.load_latest());
        assert!(
            res.is_err(),
            "stale height h-1 snapshot rollback MUST fail closed against HWM tape!"
        );
    }
    {
        let work = TempDirGuard::new("rollback_wal");
        copy_dir_files(base_dir.path(), work.path());
        fs::copy(
            stale_mid_wal.path().join(&wal_path_name),
            work.path().join(&wal_path_name),
        )
        .unwrap();
        let res = CrashSafeChainStore::open(work.path()).and_then(|s| s.load_latest());
        assert!(
            res.is_err(),
            "stale WAL rollback (2 records vs 4 HWM) MUST fail closed!"
        );
    }

    // 1d. Randomized single-bit flips across snapshot, WAL, keyfile, and HWM tape.
    let target_files = [
        (&snap_path_name, orig_snap.clone()),
        (&wal_path_name, orig_wal.clone()),
        (
            &key_path_name,
            fs::read(base_dir.path().join(&key_path_name)).expect("read keyfile"),
        ),
        (
            &tape_path_name,
            fs::read(base_dir.path().join(&tape_path_name)).expect("read tape"),
        ),
    ];

    for iter in 0..bitflip_iters {
        let (fname, orig_bytes) = &target_files[iter % target_files.len()];
        let byte_idx = rng.next_usize(orig_bytes.len());
        let bit_mask = 1u8 << (rng.next_usize(8) as u8);

        let work = TempDirGuard::new("bitflip");
        copy_dir_files(base_dir.path(), work.path());
        let mut mutated = orig_bytes.clone();
        mutated[byte_idx] ^= bit_mask;
        fs::write(work.path().join(fname), &mutated).unwrap();

        match CrashSafeChainStore::open(work.path()).and_then(|s| s.load_latest()) {
            Err(_) => {
                // Fail-closed rejection: safe!
            }
            Ok((loaded_snap, loaded_wal)) => {
                // If an unused/obsolete pad entry in mac_pads.tape was flipped and recovery
                // succeeded, recovered state MUST be 100% bit-exact equal to golden state (NEVER torn/corrupt!).
                assert_eq!(
                    loaded_snap.as_ref(),
                    Some(&snap_h2),
                    "CORRUPT SNAPSHOT RETURNED after bitflip in {fname:?} byte {byte_idx} mask {bit_mask:#x}!"
                );
                assert_eq!(
                    loaded_wal, wal_events,
                    "CORRUPT WAL RETURNED after bitflip in {fname:?} byte {byte_idx} mask {bit_mask:#x}!"
                );
            }
        }
    }
}

// ============================================================================
// 2. OtsKeystoreWal: Crash Between Burn & Sign, Truncation, Bit-Flips, Rollback
// ============================================================================

#[test]
fn fuzz_crash_storage_ots_keystore_wal_monotonic_and_fault_injection() {
    let iters = scaled_iters(120, 80, 24);
    let mut rng = SplitMix64::new(0xC2A5_0002_0750_0001);

    let base_dir = TempDirGuard::new("ots_base");
    let seed = OtsSecretSeed::from_master_seed(&[0x3Cu8; 32]);
    let mut burned_leaves = BTreeSet::new();

    // Create keystore (height = 6 -> 64 leaves) and burn leaves 0, 1, 2 cleanly.
    let stale_after_1 = TempDirGuard::new("ots_stale_1");
    {
        let mut ks = OtsKeystoreWal::create_from_seed_with_kdf(
            base_dir.path(),
            seed.clone(),
            Network::Mainnet,
            6,
            Some(b"nest-crash-pass"),
            256,
        )
        .expect("create ots keystore");

        let cid = Network::Mainnet.chain_id();
        let sig0 = ks
            .sign_message_crash_safe(TxDomain::Express, cid, b"msg-0")
            .expect("sign 0");
        assert_eq!(sig0.leaf_index, 0);
        burned_leaves.insert(sig0.leaf_index);
        copy_dir_files(base_dir.path(), stale_after_1.path());

        let sig1 = ks
            .sign_message_crash_safe(TxDomain::Express, cid, b"msg-1")
            .expect("sign 1");
        assert_eq!(sig1.leaf_index, 1);
        burned_leaves.insert(sig1.leaf_index);

        let sig2 = ks
            .sign_message_crash_safe(TxDomain::Express, cid, b"msg-2")
            .expect("sign 2");
        assert_eq!(sig2.leaf_index, 2);
        burned_leaves.insert(sig2.leaf_index);
        assert_eq!(ks.next_leaf_index(), 3);
    }

    let orig_ks = fs::read(base_dir.path().join("ots_keystore.bin")).expect("read ots_keystore");
    let orig_wal = fs::read(base_dir.path().join("ots_state.wal")).expect("read ots_state.wal");
    let orig_hwm = fs::read(base_dir.path().join("ots_hwm.bin")).expect("read ots_hwm.bin");

    // 2a. Simulated crash BETWEEN burn and sign (mid-WAL record truncation / partial ENOSPC write):
    //     Reopening MUST NEVER re-issue leaf 0, 1, or 2; either fail closed OR advance past all burned leaves!
    let wal_header_len = 8usize;
    let wal_rec_len = 77usize;
    assert_eq!(orig_wal.len(), wal_header_len + 3 * wal_rec_len);

    // Append a torn 4th WAL record (simulated ENOSPC / power cut mid-write of burn for leaf 3).
    for torn_bytes in [1usize, 5, 13, 38, 76] {
        let work = TempDirGuard::new("ots_torn_append");
        copy_dir_files(base_dir.path(), work.path());
        let mut wal_bytes = orig_wal.clone();
        // Borrow bytes from a valid record prefix to simulate partial write.
        wal_bytes.extend_from_slice(&orig_wal[wal_header_len..wal_header_len + torn_bytes]);
        fs::write(work.path().join("ots_state.wal"), &wal_bytes).unwrap();

        match OtsKeystoreWal::open(work.path(), Some(b"nest-crash-pass")) {
            Err(_) => {
                // Fail-closed on torn WAL record: safe!
            }
            Ok(mut ks) => {
                // If torn tail was safely discarded, next_leaf_index MUST STILL be >= 3 (NEVER reuse 0..=2)!
                assert!(
                    ks.next_leaf_index() >= 3,
                    "OTS REUSE VULNERABILITY: next_leaf_index regressed to {} after torn write!",
                    ks.next_leaf_index()
                );
                let next_sig = ks
                    .sign_message_crash_safe(
                        TxDomain::Express,
                        Network::Mainnet.chain_id(),
                        b"post-crash",
                    )
                    .expect("sign post crash");
                assert!(
                    !burned_leaves.contains(&next_sig.leaf_index),
                    "OTS REUSE: re-issued burned leaf {}!",
                    next_sig.leaf_index
                );
            }
        }
    }

    // Simulate crash RIGHT AFTER WAL burn commit for leaf 3 (before caller received signature):
    // Replay the exact committed WAL record structure -> reopening MUST see next_leaf_index == 4
    // and NEVER sign a DIFFERENT message with leaf 3!
    {
        let work = TempDirGuard::new("ots_burn_before_sign_crash");
        copy_dir_files(base_dir.path(), work.path());
        let sig3_leaf = {
            let mut ks = OtsKeystoreWal::open(work.path(), Some(b"nest-crash-pass")).unwrap();
            let s3 = ks
                .sign_message_crash_safe(
                    TxDomain::Express,
                    Network::Mainnet.chain_id(),
                    b"msg-3-crashed",
                )
                .unwrap();
            assert_eq!(s3.leaf_index, 3);
            s3.leaf_index
        };
        // Delete ots_tree.cache to simulate crash losing volatile cache; reopen from keystore + WAL.
        let _ = fs::remove_file(work.path().join("ots_tree.cache"));
        let mut ks_recovered =
            OtsKeystoreWal::open(work.path(), Some(b"nest-crash-pass")).expect("reopen after crash");
        assert_eq!(ks_recovered.next_leaf_index(), 4);
        let sig4 = ks_recovered
            .sign_message_crash_safe(
                TxDomain::Express,
                Network::Mainnet.chain_id(),
                b"msg-4-different",
            )
            .expect("sign different msg after crash");
        assert_ne!(sig4.leaf_index, sig3_leaf, "MUST NEVER reuse leaf 3 for a different message!");
        assert_eq!(sig4.leaf_index, 4);
    }

    // 2b. Truncate ots_keystore.bin & ots_state.wal at critical offsets + deletion -> MUST fail closed!
    for &cut in &[0usize, 1, 7, 8, 16, 64, 128, orig_ks.len() - 1] {
        let work = TempDirGuard::new("ots_ks_trunc");
        copy_dir_files(base_dir.path(), work.path());
        fs::write(work.path().join("ots_keystore.bin"), &orig_ks[..cut]).unwrap();
        assert!(
            OtsKeystoreWal::open(work.path(), Some(b"nest-crash-pass")).is_err(),
            "truncated ots_keystore.bin at {cut} MUST fail closed"
        );
    }

    // Truncating ots_state.wal header (< 8 bytes) OR rolling back committed records
    // (truncating back to byte 8, record 1, or record 2 after leaves 0..=2 were burned)
    // MUST 100% fail closed against the MAC-authenticated ots_hwm.bin anchor!
    for &cut in &[
        0usize,
        1,
        4,
        7,
        wal_header_len,
        wal_header_len + wal_rec_len,
        wal_header_len + 2 * wal_rec_len,
    ] {
        let work = TempDirGuard::new("ots_wal_trunc_rollback");
        copy_dir_files(base_dir.path(), work.path());
        fs::write(work.path().join("ots_state.wal"), &orig_wal[..cut]).unwrap();
        assert!(
            OtsKeystoreWal::open(work.path(), Some(b"nest-crash-pass")).is_err(),
            "truncated/rolled-back ots_state.wal at byte {cut} MUST fail closed against ots_hwm.bin"
        );
    }

    // Replacing ots_state.wal with stale snapshot after leaf 1 MUST fail closed against ots_hwm.bin!
    {
        let work = TempDirGuard::new("ots_wal_stale_copy");
        copy_dir_files(base_dir.path(), work.path());
        fs::copy(
            stale_after_1.path().join("ots_state.wal"),
            work.path().join("ots_state.wal"),
        )
        .unwrap();
        assert!(
            OtsKeystoreWal::open(work.path(), Some(b"nest-crash-pass")).is_err(),
            "stale ots_state.wal copy MUST fail closed against ots_hwm.bin anchor"
        );
    }

    // Deleting ots_hwm.bin MUST fail closed!
    {
        let work = TempDirGuard::new("ots_hwm_del");
        copy_dir_files(base_dir.path(), work.path());
        fs::remove_file(work.path().join("ots_hwm.bin")).unwrap();
        assert!(
            OtsKeystoreWal::open(work.path(), Some(b"nest-crash-pass")).is_err(),
            "deleted ots_hwm.bin MUST fail closed"
        );
    }

    // Corrupting any byte inside a full committed WAL record MUST fail closed (C-18)!
    for rec_idx in 0..3 {
        let work = TempDirGuard::new("ots_wal_rec_corrupt");
        copy_dir_files(base_dir.path(), work.path());
        let mut bad_wal = orig_wal.clone();
        bad_wal[wal_header_len + rec_idx * wal_rec_len + 10] ^= 0x80;
        fs::write(work.path().join("ots_state.wal"), &bad_wal).unwrap();
        assert!(
            OtsKeystoreWal::open(work.path(), Some(b"nest-crash-pass")).is_err(),
            "corrupted committed WAL record #{rec_idx} MUST fail closed"
        );
    }

    // Full WAL deletion MUST fail closed (cannot silently reset leaf counter to 0!).
    {
        let work = TempDirGuard::new("ots_wal_del");
        copy_dir_files(base_dir.path(), work.path());
        fs::remove_file(work.path().join("ots_state.wal")).unwrap();
        assert!(
            OtsKeystoreWal::open(work.path(), Some(b"nest-crash-pass")).is_err(),
            "deleted ots_state.wal MUST fail closed instead of resetting leaf index to 0!"
        );
    }

    // 2c. Single-bit flips across ots_keystore.bin, ots_state.wal, and ots_hwm.bin -> NEVER return corrupt state or reuse leaves!
    for iter in 0..iters {
        let work = TempDirGuard::new("ots_bitflip");
        copy_dir_files(base_dir.path(), work.path());

        let (fname, orig) = match iter % 3 {
            0 => ("ots_keystore.bin", &orig_ks),
            1 => ("ots_state.wal", &orig_wal),
            _ => ("ots_hwm.bin", &orig_hwm),
        };
        let byte_idx = rng.next_usize(orig.len());
        let mask = 1u8 << (rng.next_usize(8) as u8);
        let mut mutated = orig.clone();
        mutated[byte_idx] ^= mask;
        fs::write(work.path().join(fname), &mutated).unwrap();

        match OtsKeystoreWal::open(work.path(), Some(b"nest-crash-pass")) {
            Err(_) => {}
            Ok(ks) => {
                // Any single-bit flip in authenticated keystore or WAL MUST be caught!
                panic!(
                    "bit-flip in {fname} at byte {byte_idx} mask {mask:#x} bypassed integrity check (next_leaf={})!",
                    ks.next_leaf_index()
                );
            }
        }
    }
}

// ============================================================================
// 3. WalPadBook: Crash Between WAL Burn & Data Wipe, Truncation, Bit-Flips, Deletion
// ============================================================================

#[test]
fn fuzz_crash_storage_wal_pad_book_burn_atomicity_and_corruption() {
    let iters = scaled_iters(200, 50, 40);
    let mut rng = SplitMix64::new(0xC2A5_0003_0790_9AD5);

    let base_dir = TempDirGuard::new("pad_base");
    let pre_burn_dir = TempDirGuard::new("pad_pre_burn");
    let data_file_name = "link_pads.bin";
    let enc_key_bytes = 64usize;

    let pages: Vec<PadPage> = (0..16u64)
        .map(|id| PadPage::generate(id, enc_key_bytes))
        .collect();
    let burned_ids = [0u64, 1, 2, 3];

    {
        let mut book =
            WalPadBook::create(base_dir.path().join(data_file_name), enc_key_bytes, pages)
                .expect("create WalPadBook");
        // Snapshot pre-burn data file before burning pages 0..=3.
        copy_dir_files(base_dir.path(), pre_burn_dir.path());

        for &pid in &burned_ids {
            let p = book.pop_next().expect("pop page");
            assert_eq!(p.page_id, pid);
        }
        assert_eq!(book.remaining(), 12);
    }

    let data_path = base_dir.path().join(data_file_name);
    let wal_path = WalPadBook::wal_path_for(&data_path);
    let wal_file_name = wal_path.file_name().unwrap().to_os_string();
    let orig_data = fs::read(&data_path).expect("read pad data");
    let orig_wal = fs::read(&wal_path).expect("read pad wal");

    // 3a. Simulated crash BETWEEN WAL burn record fsync and data-file slot zeroing:
    //     Take pre-burn data file (slots 0..=3 STILL non-zero on disk!) + post-burn WAL!
    //     Recovery MUST replay WAL, wipe slots 0..=3 on disk, and NEVER re-issue pages 0..=3!
    {
        let work = TempDirGuard::new("pad_crash_mid_burn");
        fs::copy(
            pre_burn_dir.path().join(data_file_name),
            work.path().join(data_file_name),
        )
        .unwrap();
        fs::copy(
            base_dir.path().join(&wal_file_name),
            work.path().join(&wal_file_name),
        )
        .unwrap();

        let mut recovered =
            WalPadBook::open(work.path().join(data_file_name)).expect("recover WalPadBook");
        assert_eq!(recovered.remaining(), 12);
        for &pid in &burned_ids {
            assert!(recovered.is_burned(pid), "burned page {pid} must remain burned!");
            assert!(
                recovered.pop_page(pid).is_err(),
                "TWO-TIME PAD: burned page {pid} was re-issued after crash!"
            );
            assert!(recovered.peek_unused(pid).is_none());
        }
        let next = recovered.pop_next().expect("pop page 4");
        assert_eq!(next.page_id, 4);
    }

    // 3b. Truncation of pad data file:
    //     - Header truncation (< 16 bytes) MUST fail closed!
    //     - Mid-slot truncation (simulated crash during append_pages) MUST either fail closed
    //       OR cleanly zero the incomplete trailing slot while keeping ALL burned pages 0..=3 burned!
    for &cut in &[0usize, 1, 7, 8, 12, 15] {
        let work = TempDirGuard::new("pad_data_hdr_trunc");
        copy_dir_files(base_dir.path(), work.path());
        fs::write(work.path().join(data_file_name), &orig_data[..cut]).unwrap();
        assert!(
            WalPadBook::open(work.path().join(data_file_name)).is_err(),
            "truncated pad data file header at offset {cut} MUST fail closed"
        );
    }
    for &cut in &[20usize, orig_data.len() / 2, orig_data.len() - 1] {
        let work = TempDirGuard::new("pad_data_slot_trunc");
        copy_dir_files(base_dir.path(), work.path());
        fs::write(work.path().join(data_file_name), &orig_data[..cut]).unwrap();
        match WalPadBook::open(work.path().join(data_file_name)) {
            Err(_) => {}
            Ok(mut book) => {
                for &pid in &burned_ids {
                    assert!(
                        book.pop_page(pid).is_err(),
                        "TWO-TIME PAD after data truncation at {cut}: burned page {pid} re-issued!"
                    );
                }
            }
        }
    }

    // 3c. Truncation of WAL file (header < 8, mid-record, or deletion) -> MUST fail closed
    //     and NEVER allow re-issuing burned pages!
    for &cut in &[0usize, 1, 7, 8 + 1, 8 + 9, 8 + 16, orig_wal.len() - 1] {
        let work = TempDirGuard::new("pad_wal_trunc");
        copy_dir_files(base_dir.path(), work.path());
        fs::write(work.path().join(&wal_file_name), &orig_wal[..cut]).unwrap();
        match WalPadBook::open(work.path().join(data_file_name)) {
            Err(_) => {}
            Ok(mut book) => {
                // Even if a torn tail record was safely ignored, pages 0..=3 whose data slots were
                // already wiped MUST NEVER be re-issued!
                for &pid in &burned_ids {
                    assert!(
                        book.pop_page(pid).is_err(),
                        "TWO-TIME PAD after WAL truncation at {cut}: page {pid} re-issued!"
                    );
                }
            }
        }
    }

    // Deleted WAL file -> MUST fail closed!
    {
        let work = TempDirGuard::new("pad_wal_del");
        copy_dir_files(base_dir.path(), work.path());
        fs::remove_file(work.path().join(&wal_file_name)).unwrap();
        assert!(
            WalPadBook::open(work.path().join(data_file_name)).is_err(),
            "deleted pad WAL file MUST fail closed!"
        );
    }

    // Trailing garbage appended to pad WAL -> MUST fail closed or preserve all burns!
    {
        let work = TempDirGuard::new("pad_wal_garbage");
        copy_dir_files(base_dir.path(), work.path());
        let mut f = OpenOptions::new()
            .append(true)
            .open(work.path().join(&wal_file_name))
            .unwrap();
        f.write_all(&[0xFF, 0x00, 0xAA, 0x55, 0x11]).unwrap();
        f.sync_all().unwrap();
        match WalPadBook::open(work.path().join(data_file_name)) {
            Err(_) => {}
            Ok(mut book) => {
                for &pid in &burned_ids {
                    assert!(book.pop_page(pid).is_err());
                }
            }
        }
    }

    // 3d. Randomized single-bit flips across WAL file (magic, opcode, page_id, !page_id complement):
    //     EVERY single-bit flip in WAL MUST fail closed (complement check catches 100% of 1-bit flips!).
    for _ in 0..iters {
        let byte_idx = rng.next_usize(orig_wal.len());
        let mask = 1u8 << (rng.next_usize(8) as u8);
        let work = TempDirGuard::new("pad_wal_bitflip");
        copy_dir_files(base_dir.path(), work.path());
        let mut mutated = orig_wal.clone();
        mutated[byte_idx] ^= mask;
        fs::write(work.path().join(&wal_file_name), &mutated).unwrap();

        assert!(
            WalPadBook::open(work.path().join(data_file_name)).is_err(),
            "1-bit flip in pad WAL at byte {byte_idx} mask {mask:#x} MUST fail closed!"
        );
    }
}
