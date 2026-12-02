//! Zero-allocation hot-path verification (`MED-R2-01`) using a custom `GlobalAlloc`.
//!
//! Asserts strictly `alloc_count == 0` during `SealedShardLedger::begin_staged_wave`,
//! `execute_wave_hot`, `finalize_wave_infallible`, `rollback_wave_infallible`, and
//! `commit_checkpoint_mst` after pre-flight `try_reserve()`.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};

use vernam_kernel::shard_ledger::{AccountId, ExpressTx, SealedShardLedger};

struct CountingAlloc;

thread_local! {
    static TRACK_THIS_THREAD: Cell<bool> = const { Cell::new(false) };
}

static ALLOC_COUNT: AtomicUsize = AtomicUsize::new(0);

// SAFETY: Delegates directly to the standard `System` allocator while counting allocations
// performed strictly on the tracked test thread (immune to `libtest` runner thread noise).
unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if TRACK_THIS_THREAD.try_with(|c| c.get()).unwrap_or(false) {
            ALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if TRACK_THIS_THREAD.try_with(|c| c.get()).unwrap_or(false) {
            ALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
        }
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static GLOBAL: CountingAlloc = CountingAlloc;

#[test]
fn test_sealed_shard_ledger_hot_path_zero_allocations() {
    // Self-check: verify CountingAlloc is active and detects a deliberate heap allocation.
    ALLOC_COUNT.store(0, Ordering::SeqCst);
    TRACK_THIS_THREAD.with(|c| c.set(true));
    let probe = std::hint::black_box(Vec::<u8>::with_capacity(64));
    TRACK_THIS_THREAD.with(|c| c.set(false));
    drop(probe);
    assert!(
        ALLOC_COUNT.load(Ordering::SeqCst) >= 1,
        "CountingAlloc self-check failed to observe deliberate Vec allocation"
    );

    let mut ledger = SealedShardLedger::new(256).unwrap();
    let mut ids = Vec::with_capacity(64);
    for i in 0..64u8 {
        let mut addr = [0u8; 32];
        addr[0] = i;
        addr[31] = i.wrapping_mul(17);
        ids.push(ledger.register_account(addr, 10_000_000).unwrap());
    }
    let fee_recipient = ids[0];
    let _ = ledger.commit_checkpoint_mst().unwrap();

    // Build 128 hot Express transactions outside the tracked region.
    let mut txs = Vec::with_capacity(128);
    for wave_idx in 0..128usize {
        let s = ids[1 + (wave_idx % 31)];
        let r = ids[32 + (wave_idx % 31)];
        let leaf = (wave_idx / 31) as u64;
        txs.push(ExpressTx {
            sender_id: s,
            recipient_id: r,
            amount: 1_000,
            fee: 50,
            ots_leaf: leaf,
        });
    }

    // Pre-flight reservation outside the hot path (`MED-R2-01`).
    ledger.try_reserve(0, txs.len()).unwrap();

    // Measure allocations across hot-path wave execution + finalize + checkpoint MST!
    ALLOC_COUNT.store(0, Ordering::SeqCst);
    TRACK_THIS_THREAD.with(|c| c.set(true));

    ledger.begin_staged_wave();
    let summary = ledger.execute_wave_hot(&txs, fee_recipient).unwrap();
    ledger.finalize_wave_infallible();
    let (_root, mst_sum) = ledger.commit_checkpoint_mst().unwrap();

    TRACK_THIS_THREAD.with(|c| c.set(false));
    let hot_allocs = ALLOC_COUNT.load(Ordering::SeqCst);

    assert_eq!(summary.tx_count, 128);
    assert_eq!(mst_sum, ledger.express_balances_sum());
    assert_eq!(
        hot_allocs, 0,
        "Expected ZERO heap allocations on hot wave path, observed {hot_allocs}"
    );

    // Also verify zero allocations on rollback path!
    let bad_tx = [ExpressTx {
        sender_id: AccountId(1),
        recipient_id: AccountId(2),
        amount: 500,
        fee: 50,
        ots_leaf: 0, // Replay!
    }];
    ALLOC_COUNT.store(0, Ordering::SeqCst);
    TRACK_THIS_THREAD.with(|c| c.set(true));

    ledger.begin_staged_wave();
    assert!(ledger.execute_wave_hot(&bad_tx, fee_recipient).is_err());
    ledger.rollback_wave_infallible();

    TRACK_THIS_THREAD.with(|c| c.set(false));
    let rollback_allocs = ALLOC_COUNT.load(Ordering::SeqCst);
    assert_eq!(
        rollback_allocs, 0,
        "Expected ZERO heap allocations on rollback path, observed {rollback_allocs}"
    );
}
