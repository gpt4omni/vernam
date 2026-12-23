# Benchmarks

Every number here was measured on one desktop computer: an Intel i9-11900 with 8 cores, 16 threads and AVX-512. Nodes that talk to each other do it inside that computer, so real networks will be slower.

Unless a row says otherwise, it shows the middle result of five runs on 22 December 2026, with the lowest and highest in brackets where shown.

## The whole path

These save every batch, or have several nodes agree on it.

| Test | Transactions a second | Notes |
| :--- | ---: | :--- |
| 16 shards, saved to an SSD | 17.3 million (13.8 to 23.1) | 8.4 million transactions, then a cold restart to check the result |
| 16 shards, in memory | 61.3 million (58.2 to 62.6) | The same test on a RAM disk |
| Four separate node processes in agreement | 2.03 million (1.94 to 2.06) | Batches of 16,384. Half of the batches commit within 7.4 ms |
| Full signature on every transaction, saved to an SSD | 12,584 | Earlier v6.2.0 result, not measured again |
| Full signature on every transaction, in memory | 14,304 | Earlier v6.2.0 result, not measured again |

In the first three rows, each account signs once to open a session. After that, every payment carries a one-time MAC, which is much cheaper to check than a signature. The last two rows show the cost of checking a full signature every time.

## Agreement between nodes

Four validators run in one process and talk over local TCP. Nothing is saved to disk.

| Test | Transactions a second | Time to final |
| :--- | ---: | ---: |
| No added delay | 519,000 | 10 ms |
| 100 ms of added delay | 347,000 | 310 ms |

The delay is added in software. It is not a test across a real long-distance network.

## Parts on their own

These run in memory, with no network and no disk. The second column includes the work done before the timed part, such as creating keys.

| Test | Timed part | With preparation |
| :--- | ---: | ---: |
| Payments, each sender checked | 10.3 million a second | 2.07 million a second |
| Payments, checked as one batch | 25.5 million a second | 17.6 million a second |
| Payments between two owners, no consensus | 12.5 million a second | 2.19 million a second |
| Private transfers, 3 of 4 validators | 32,400 a second | 1,410 a second |

The private transfer test uses a simulated dealer for its setup and hides only the amount.

A payment in an open channel takes 0.89 microseconds on one core. Opening a channel for 10,000 payments takes 154 ms.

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
