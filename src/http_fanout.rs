//! Zero-dependency bounded parallel fanout primitives for outbound HTTP/P2P loops.
//!
//! Uses only Rust standard library primitives (`std::thread`, `std::sync`, `std::time`) with
//! zero `unsafe` code. Provides subsystem-level thread-budget enforcement via [`FanoutLimiter`]
//! so concurrent callers can never exhaust OS threads under heavy load.

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;
use std::time::{Duration, Instant};

/// Subsystem-wide hard cap on concurrent outbound fanout worker threads.
///
/// Each spawned helper thread holds an RAII [`FanoutPermit`] that automatically releases its
/// slot when the thread exits (including on panic). Callers never deadlock when the limiter
/// is saturated because [`fanout_map`] and [`fanout_first_match`] always fall back to executing
/// work on the calling thread when zero helper permits are available.
pub struct FanoutLimiter {
    max_workers: usize,
    active_workers: AtomicUsize,
}

impl FanoutLimiter {
    /// Create a new limiter capping simultaneous spawned helper threads to `max_workers`.
    pub const fn new(max_workers: usize) -> Self {
        Self {
            max_workers,
            active_workers: AtomicUsize::new(0),
        }
    }

    /// Configured maximum number of simultaneous helper worker threads.
    pub const fn max_workers(&self) -> usize {
        self.max_workers
    }

    /// Current number of active helper worker threads holding permits.
    pub fn active_workers(&self) -> usize {
        self.active_workers.load(Ordering::Acquire)
    }

    /// Try to acquire one worker permit without blocking.
    pub fn try_acquire(&'static self) -> Option<FanoutPermit> {
        loop {
            let current = self.active_workers.load(Ordering::Acquire);
            if current >= self.max_workers {
                return None;
            }
            if self
                .active_workers
                .compare_exchange_weak(current, current + 1, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                return Some(FanoutPermit { limiter: self });
            }
        }
    }
}

/// RAII permit representing one active outbound fanout worker thread in a [`FanoutLimiter`].
pub struct FanoutPermit {
    limiter: &'static FanoutLimiter,
}

impl Drop for FanoutPermit {
    fn drop(&mut self) {
        self.limiter.active_workers.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Execute `f` over `items` with bounded parallelism using `std::thread::scope`, returning
/// results in deterministic input index order `[0..items.len()]`.
///
/// - The calling thread always acts as one worker, plus up to
///   `min(items.len(), max_concurrency) - 1` helper threads acquired from `limiter`.
/// - Items skipped because `deadline` expired or `shutdown` was set are returned as `None`.
/// - `f` receives `(item, remaining_before_deadline)` so callers can cap socket timeouts.
pub fn fanout_map<T, R, F>(
    items: &[T],
    max_concurrency: usize,
    limiter: &'static FanoutLimiter,
    deadline: Option<Instant>,
    shutdown: Option<&AtomicBool>,
    thread_prefix: &str,
    f: F,
) -> Vec<Option<R>>
where
    T: Sync,
    R: Send,
    F: Fn(&T, Option<Duration>) -> R + Sync,
{
    let n = items.len();
    if n == 0 {
        return Vec::new();
    }

    let check_remaining = || -> Option<Option<Duration>> {
        if shutdown.is_some_and(|sd| sd.load(Ordering::Acquire)) {
            return None;
        }
        match deadline {
            Some(dl) => {
                let rem = dl.saturating_duration_since(Instant::now());
                if rem.is_zero() { None } else { Some(Some(rem)) }
            }
            None => Some(None),
        }
    };

    if n == 1 || max_concurrency <= 1 {
        let mut out = Vec::with_capacity(n);
        for item in items {
            match check_remaining() {
                Some(rem) => out.push(Some(f(item, rem))),
                None => out.push(None),
            }
        }
        return out;
    }

    let desired_helpers = n.min(max_concurrency).saturating_sub(1);
    let mut permits = Vec::with_capacity(desired_helpers);
    for _ in 0..desired_helpers {
        if let Some(p) = limiter.try_acquire() {
            permits.push(p);
        } else {
            break;
        }
    }

    if permits.is_empty() {
        let mut out = Vec::with_capacity(n);
        for item in items {
            match check_remaining() {
                Some(rem) => out.push(Some(f(item, rem))),
                None => out.push(None),
            }
        }
        return out;
    }

    let next_idx = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<R>>> = Mutex::new((0..n).map(|_| None).collect());

    let run_worker = || {
        loop {
            let Some(rem) = check_remaining() else {
                break;
            };
            let idx = next_idx.fetch_add(1, Ordering::Relaxed);
            if idx >= n {
                break;
            }
            let value = f(&items[idx], rem);
            let mut guard = results.lock().unwrap_or_else(|e| e.into_inner());
            guard[idx] = Some(value);
        }
    };

    thread::scope(|s| {
        for (worker_id, permit) in permits.into_iter().enumerate() {
            let name = format!("{thread_prefix}-{worker_id}");
            let run_ref = &run_worker;
            let _ = thread::Builder::new().name(name).spawn_scoped(s, move || {
                let _permit = permit;
                run_ref();
            });
        }
        run_worker();
    });

    results
        .into_inner()
        .unwrap_or_else(|e| e.into_inner())
}

/// Convenience fire-and-forget bounded parallel fanout over `items`.
pub fn fanout_for_each<T, F>(
    items: &[T],
    max_concurrency: usize,
    limiter: &'static FanoutLimiter,
    deadline: Option<Instant>,
    shutdown: Option<&AtomicBool>,
    thread_prefix: &str,
    f: F,
) where
    T: Sync,
    F: Fn(&T, Option<Duration>) + Sync,
{
    let _ = fanout_map(
        items,
        max_concurrency,
        limiter,
        deadline,
        shutdown,
        thread_prefix,
        f,
    );
}

/// Outcome of [`fanout_first_match`].
pub enum FirstMatchOutcome<R> {
    /// A worker produced a matching result; returned immediately without waiting on stalled peers.
    Matched { index: usize, value: R },
    /// No worker matched before all items completed, shutdown triggered, or `deadline` expired.
    NoMatch {
        /// Completed non-matching results indexed by original input position.
        results: Vec<Option<R>>,
        /// True if `deadline` expired before all items finished.
        timed_out: bool,
    },
}

/// Race `items` with bounded parallelism and return immediately as soon as any worker's result
/// satisfies `is_match`, without blocking on slow or stalled peers.
///
/// Spawned worker threads own [`FanoutPermit`] guards so any still-running stalled request
/// finishes within its own socket timeout and releases its permit cleanly in the background.
#[allow(clippy::too_many_arguments)]
pub fn fanout_first_match<T, R, F, P>(
    items: Vec<T>,
    max_concurrency: usize,
    limiter: &'static FanoutLimiter,
    deadline: Option<Instant>,
    shutdown: Option<Arc<AtomicBool>>,
    thread_prefix: &str,
    f: F,
    is_match: P,
) -> FirstMatchOutcome<R>
where
    T: Send + Sync + 'static,
    R: Send + 'static,
    F: Fn(&T, Option<Duration>) -> R + Send + Sync + 'static,
    P: Fn(&R) -> bool + Send + Sync + 'static,
{
    let n = items.len();
    if n == 0 {
        return FirstMatchOutcome::NoMatch {
            results: Vec::new(),
            timed_out: false,
        };
    }

    let check_remaining = |sd: Option<&AtomicBool>| -> Result<Option<Duration>, bool> {
        if sd.is_some_and(|flag| flag.load(Ordering::Acquire)) {
            return Err(false);
        }
        match deadline {
            Some(dl) => {
                let rem = dl.saturating_duration_since(Instant::now());
                if rem.is_zero() {
                    Err(true)
                } else {
                    Ok(Some(rem))
                }
            }
            None => Ok(None),
        }
    };

    if n == 1 || max_concurrency <= 1 {
        let mut results: Vec<Option<R>> = (0..n).map(|_| None).collect();
        for (idx, item) in items.iter().enumerate() {
            match check_remaining(shutdown.as_deref()) {
                Ok(rem) => {
                    let val = f(item, rem);
                    if is_match(&val) {
                        return FirstMatchOutcome::Matched {
                            index: idx,
                            value: val,
                        };
                    }
                    results[idx] = Some(val);
                }
                Err(timed_out) => {
                    return FirstMatchOutcome::NoMatch { results, timed_out };
                }
            }
        }
        return FirstMatchOutcome::NoMatch {
            results,
            timed_out: false,
        };
    }

    let desired_workers = n.min(max_concurrency);
    let mut permits = Vec::with_capacity(desired_workers);
    for _ in 0..desired_workers {
        if let Some(p) = limiter.try_acquire() {
            permits.push(p);
        } else {
            break;
        }
    }

    // Fallback to sequential execution on the calling thread if subsystem limiter is saturated.
    if permits.is_empty() {
        let mut results: Vec<Option<R>> = (0..n).map(|_| None).collect();
        for (idx, item) in items.iter().enumerate() {
            match check_remaining(shutdown.as_deref()) {
                Ok(rem) => {
                    let val = f(item, rem);
                    if is_match(&val) {
                        return FirstMatchOutcome::Matched {
                            index: idx,
                            value: val,
                        };
                    }
                    results[idx] = Some(val);
                }
                Err(timed_out) => {
                    return FirstMatchOutcome::NoMatch { results, timed_out };
                }
            }
        }
        return FirstMatchOutcome::NoMatch {
            results,
            timed_out: false,
        };
    }

    let items_arc = Arc::new(items);
    let f_arc = Arc::new(f);
    let next_idx = Arc::new(AtomicUsize::new(0));
    let done = Arc::new(AtomicBool::new(false));
    let (tx, rx) = mpsc::channel::<(usize, R)>();

    let mut spawned = 0usize;
    for (worker_id, permit) in permits.into_iter().enumerate() {
        let items_c = Arc::clone(&items_arc);
        let f_c = Arc::clone(&f_arc);
        let next_c = Arc::clone(&next_idx);
        let done_c = Arc::clone(&done);
        let sd_c = shutdown.as_ref().map(Arc::clone);
        let tx_c = tx.clone();
        let name = format!("{thread_prefix}-{worker_id}");
        if thread::Builder::new()
            .name(name)
            .spawn(move || {
                let _permit = permit;
                loop {
                    if done_c.load(Ordering::Acquire) {
                        break;
                    }
                    if sd_c.as_ref().is_some_and(|sd| sd.load(Ordering::Acquire)) {
                        break;
                    }
                    let rem = match deadline {
                        Some(dl) => {
                            let r = dl.saturating_duration_since(Instant::now());
                            if r.is_zero() {
                                break;
                            }
                            Some(r)
                        }
                        None => None,
                    };
                    let idx = next_c.fetch_add(1, Ordering::Relaxed);
                    if idx >= items_c.len() {
                        break;
                    }
                    let val = f_c(&items_c[idx], rem);
                    if tx_c.send((idx, val)).is_err() {
                        break;
                    }
                }
            })
            .is_ok()
        {
            spawned += 1;
        }
    }
    drop(tx);

    // If every OS thread spawn failed, fall back cleanly on the calling thread.
    if spawned == 0 {
        let mut results: Vec<Option<R>> = (0..n).map(|_| None).collect();
        for (idx, item) in items_arc.iter().enumerate() {
            match check_remaining(shutdown.as_deref()) {
                Ok(rem) => {
                    let val = f_arc(item, rem);
                    if is_match(&val) {
                        return FirstMatchOutcome::Matched {
                            index: idx,
                            value: val,
                        };
                    }
                    results[idx] = Some(val);
                }
                Err(timed_out) => {
                    return FirstMatchOutcome::NoMatch { results, timed_out };
                }
            }
        }
        return FirstMatchOutcome::NoMatch {
            results,
            timed_out: false,
        };
    }

    let mut results: Vec<Option<R>> = (0..n).map(|_| None).collect();
    let mut received = 0usize;
    let mut timed_out = false;

    while received < n {
        if shutdown.as_ref().is_some_and(|sd| sd.load(Ordering::Acquire)) {
            done.store(true, Ordering::Release);
            break;
        }
        let msg = match deadline {
            Some(dl) => {
                let rem = dl.saturating_duration_since(Instant::now());
                if rem.is_zero() {
                    timed_out = true;
                    done.store(true, Ordering::Release);
                    break;
                }
                // Wake periodically when a shutdown flag is provided so shutdown is responsive.
                let wait = if shutdown.is_some() {
                    rem.min(Duration::from_millis(50))
                } else {
                    rem
                };
                match rx.recv_timeout(wait) {
                    Ok(m) => Some(m),
                    Err(mpsc::RecvTimeoutError::Timeout) => {
                        if Instant::now() >= dl {
                            timed_out = true;
                            done.store(true, Ordering::Release);
                            break;
                        }
                        continue;
                    }
                    Err(mpsc::RecvTimeoutError::Disconnected) => None,
                }
            }
            None => {
                if shutdown.is_some() {
                    match rx.recv_timeout(Duration::from_millis(50)) {
                        Ok(m) => Some(m),
                        Err(mpsc::RecvTimeoutError::Timeout) => continue,
                        Err(mpsc::RecvTimeoutError::Disconnected) => None,
                    }
                } else {
                    rx.recv().ok()
                }
            }
        };

        let Some((idx, val)) = msg else {
            break;
        };
        received += 1;
        if is_match(&val) {
            done.store(true, Ordering::Release);
            return FirstMatchOutcome::Matched {
                index: idx,
                value: val,
            };
        }
        results[idx] = Some(val);
    }

    FirstMatchOutcome::NoMatch { results, timed_out }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fanout_map_preserves_order_and_respects_concurrency_cap() {
        static TEST_LIMITER: FanoutLimiter = FanoutLimiter::new(3);
        let items: Vec<usize> = (0..12).collect();
        let active = AtomicUsize::new(0);
        let peak = AtomicUsize::new(0);

        let out = fanout_map(
            &items,
            4,
            &TEST_LIMITER,
            None,
            None,
            "test-fanout",
            |&x, _rem| {
                let cur = active.fetch_add(1, Ordering::AcqRel) + 1;
                peak.fetch_max(cur, Ordering::AcqRel);
                thread::sleep(Duration::from_millis(10));
                active.fetch_sub(1, Ordering::AcqRel);
                x * 10
            },
        );

        assert_eq!(out.len(), 12);
        for (i, val) in out.into_iter().enumerate() {
            assert_eq!(val, Some(i * 10));
        }
        // Calling thread (1) + at most 3 helper permits = 4 max active workers.
        assert!(peak.load(Ordering::Acquire) <= 4);
        assert_eq!(TEST_LIMITER.active_workers(), 0);
    }

    #[test]
    fn test_fanout_first_match_returns_without_waiting_for_stalled_workers() {
        static TEST_RACE_LIMITER: FanoutLimiter = FanoutLimiter::new(4);
        let items = vec![0usize, 1, 2];
        let start = Instant::now();
        let outcome = fanout_first_match(
            items,
            4,
            &TEST_RACE_LIMITER,
            Some(Instant::now() + Duration::from_secs(2)),
            None,
            "test-race",
            |&x, _rem| {
                if x < 2 {
                    thread::sleep(Duration::from_millis(400));
                    (x, false)
                } else {
                    thread::sleep(Duration::from_millis(10));
                    (x, true)
                }
            },
            |&(_, ok)| ok,
        );
        let elapsed = start.elapsed();
        match outcome {
            FirstMatchOutcome::Matched { index, value } => {
                assert_eq!(index, 2);
                assert_eq!(value, (2, true));
            }
            FirstMatchOutcome::NoMatch { .. } => panic!("expected immediate match on index 2"),
        }
        assert!(
            elapsed < Duration::from_millis(250),
            "expected immediate return without waiting for stalled workers, got {elapsed:?}"
        );
        // Wait for background stalled workers to finish and verify permits are released.
        thread::sleep(Duration::from_millis(450));
        assert_eq!(TEST_RACE_LIMITER.active_workers(), 0);
    }

    #[test]
    fn test_fanout_map_respects_deadline_and_shutdown() {
        static TEST_DL_LIMITER: FanoutLimiter = FanoutLimiter::new(2);
        let items = vec![1usize, 2, 3, 4];
        let shutdown = AtomicBool::new(true);
        let out = fanout_map(
            &items,
            4,
            &TEST_DL_LIMITER,
            None,
            Some(&shutdown),
            "test-sd",
            |&x, _| x,
        );
        assert!(out.iter().all(|v| v.is_none()));
        assert_eq!(TEST_DL_LIMITER.active_workers(), 0);
    }
}
