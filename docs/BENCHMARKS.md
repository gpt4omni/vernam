# Benchmarks

Every number here was measured on one desktop computer: an Intel i9-11900 with 8 cores, 16 threads and AVX-512. Nodes that talk to each other do it inside that computer, so real networks will be slower.

Unless a row says otherwise, it shows the middle result of five runs on 23 December 2026, with the lowest and highest in brackets where shown. Another program was using about two of the 16 threads at the time.

## The whole path

These save every batch, or have several nodes agree on it.

| Test | Transactions a second | Notes |
| :--- | ---: | :--- |
| 16 shards, saved to an SSD | 13.6 million (7.1 to 19.0) | 54 runs of 8.4 million transactions, each with a cold restart to check the result |
| 16 shards, in memory | 78.0 million (36.6 to 102.5) | The same 54 runs on a RAM disk |
| Four separate node processes in agreement | 4.79 million (3.68 to 5.09) | 20 runs, in batches of 16,384. Half of the batches commit within 2.7 ms |
| Full signature on every transaction, saved to an SSD | 12,584 | Earlier v6.2.0 result, not measured again |
| Full signature on every transaction, in memory | 14,304 | Earlier v6.2.0 result, not measured again |

In the first three rows, each account signs once to open a session. After that, every payment carries a one-time MAC, which is much cheaper to check than a signature. The last two rows show the cost of checking a full signature every time.

## Agreement between nodes

Four validators run in one process and talk over local TCP. Nothing is saved to disk.

| Test | Transactions a second | Time to final |
| :--- | ---: | ---: |
| No added delay | 2.51 million | 2.4 ms |
| 100 ms of added delay | 414,000 | 302 ms |

The delay is added in software. It is not a test across a real long-distance network.

## Parts on their own

These run in memory, with no network and no disk. The second column includes the work done before the timed part, such as creating keys.

| Test | Timed part | With preparation |
| :--- | ---: | ---: |
| Payments, each sender checked | 61.2 million a second | 9.86 million a second |
| Payments, checked as one batch | 185 million a second | 39.7 million a second |
| Payments between two owners, no consensus | 37.5 million a second | 9.41 million a second |
| Private transfers, 3 of 4 validators | 70,000 a second | 2,000 a second |

The private transfer test uses a simulated dealer for its setup and hides only the amount.

A payment in an open channel takes 0.29 microseconds on one core. Opening a channel for 10,000 payments takes 155 ms.

## Before and after BLAKE3

On 23 December 2026, payment checks and batch fingerprints moved from SHA3-256 to BLAKE3. Signatures and addresses did not. Both versions ran in turns on the same computer:

| Test | SHA3-256 | BLAKE3 |
| :--- | ---: | ---: |
| Four separate node processes in agreement | 1.95 million a second | 4.79 million a second |
| Four validators in one process, no added delay | 499,000 a second | 2.51 million a second |
| 16 shards, in memory | 56.1 million a second | 78.0 million a second |
| 16 shards, saved to an SSD | 15.6 million a second | 13.6 million a second |
| Private transfers, timed part | 28,500 a second | 70,000 a second |
| One payment in an open channel | 0.99 microseconds | 0.29 microseconds |

Saving to an SSD got slower. The work between batches takes half as long, but all 16 shards now reach the disk at almost the same moment and wait for each other. Saving a batch takes about 144 ms instead of 120 ms.

## The billion goal

The full design has 4,096 shards at 250,000 transactions a second each, which is 1.024 billion in total. The parts are written and tested one by one. They have never run together as a live network, so this is a goal and not a result.

## Run them yourself

```bash
cargo build --workspace --release --offline

# 16 shards, in memory and on disk
./target/release/vernam-bench durable-1000x

# Four node processes in agreement
./target/release/vernam-rs bench-live

# Agreement, parts on their own, and payment channels
./target/release/vernam-bench hyper

# Full signature on every transaction
./target/release/vernam-rs bench --prod-l1 --data-dir ./bench-data
```

Close other programs first, and run each test several times. The SSD result changes the most between runs.
