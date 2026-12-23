# Benchmarks

Every number here was measured on one desktop computer: an Intel i9-11900 with 8 cores, 16 threads and AVX-512. Nodes that talk to each other do it inside that computer, so real networks will be slower.

Unless a row says otherwise, it shows the middle result of five runs on 23 December 2026, with the lowest and highest in brackets where shown. Another program was using about two of the 16 threads at the time.

## The whole path

These save every batch to a log, on an SSD or in memory.

| Test | Transactions a second | Notes |
| :--- | ---: | :--- |
| 16 shards, saved to an SSD | 21.5 million (4.7 to 38.3) | 34 runs of 8.4 million transactions, each with a cold restart to check the result |
| 16 shards, in memory | 89.9 million (65.3 to 102.8) | The same 34 runs on a RAM disk |
| One node accepts and copies to three others | 4.79 million (3.68 to 5.09) | 20 runs, in batches of 16,384. Half of the batches commit within 2.7 ms. Logs in memory |
| Full signature on every transaction, saved to an SSD | 12,584 | Earlier v6.2.0 result, not measured again |
| Full signature on every transaction, in memory | 14,304 | Earlier v6.2.0 result, not measured again |

The third row is the old payment path of the test node, which has been removed. All four nodes ran in one process, without a vote between them. Earlier versions of this page and the README called it four separate processes in agreement, which was wrong. The test node now uses payment lanes.

In the first three rows, each account signs once to open a session. After that, every payment carries a one-time MAC, which is much cheaper to check than a signature. The last two rows show the cost of checking a full signature every time.

## Payment lanes

Four separate processes, each leading one [lane](PAYMENT_LANES.md). Three of four nodes vote for every batch, and every node checks and logs all of it. The clock stops when all four have applied every payment and report the same state.

| Payments | Payments a second | Half are final within |
| :--- | ---: | ---: |
| 2,048 signed at once, small equal amounts | 531 million (345 to 555) | 5.0 ms |
| The same, tuned for low delay | 445 million (268 to 475) | 0.7 ms |
| 2,048 signed at once, random amounts, 65,536 recipients | 202 million (151 to 210) | 6.6 ms |
| 16 signed at once | 59.6 million (41.3 to 65.6) | 11 ms |
| Every payment signed on its own | 5.55 million (4.20 to 6.20) | 14 ms |

These are 18 runs each, with logs kept in memory. The old payment path ran in turns with them and reached 5.80 million a second (4.06 to 6.24).

- **The gain comes from signing payments together.** A payment then takes 3 to 6 bytes instead of 44. A sender that signs every payment on its own gains nothing.
- **On a disk it is slower.** With all four logs on one SATA SSD, the first row reached 28.5 million (12.6 to 30.7, 5 runs). The four logs then write about 350 MB a second to the same disk. After several runs in a row the disk itself slowed down, and one run fell to 2.8 million. In a real cluster every node has its own disk.
- The client signs everything before the clock starts.

### On real servers

The numbers above come from one fast computer. We also ran the lanes between four small rented servers with one processor core each. One of them is 34 ms away from the other three, all logs go to disk, and the program that sends the payments shares the same core.

| Payments | Result |
| :--- | ---: |
| 33 million, 2,048 signed at once, small equal amounts | 2.9 million a second (2.4 to 4.2, 8 runs) |
| One payment at a time | Final in about 45 ms (middle) |

On three of the servers, one safe write to the disk takes 14 ms, which is most of the wait for a single payment. At full load, some payments waited 2 seconds.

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
| One node accepts and copies to three others | 1.95 million a second | 4.79 million a second |
| Four validators in one process, no added delay | 499,000 a second | 2.51 million a second |
| 16 shards, in memory | 60.0 million a second | 89.9 million a second |
| 16 shards, saved to an SSD | 14.5 million a second | 21.5 million a second |
| Private transfers, timed part | 28,500 a second | 70,000 a second |
| One payment in an open channel | 0.99 microseconds | 0.29 microseconds |

The SSD gain comes from how batches are saved, not from BLAKE3. Each shard now waits for one disk flush fewer per batch, and another flush runs while the batch is being signed. Every file is still on the disk before the batch that needs it is committed.

## The billion goal

The full design has 4,096 shards at 250,000 transactions a second each, which is 1.024 billion in total. The parts are written and tested one by one. They have never run together as a live network, so this is a goal and not a result.

## Run them yourself

```bash
cargo build --workspace --release --offline

# 16 shards, in memory and on disk
./target/release/vernam-bench durable-1000x

# Payment lanes: four node processes in agreement
./target/release/vernam-rs lanes bench --amounts small --recipients senders --payments 384
./target/release/vernam-rs lanes bench --amounts small --recipients senders --request-kb 128 --in-flight 2
./target/release/vernam-rs lanes bench

# Agreement, parts on their own, and payment channels
./target/release/vernam-bench hyper

# Full signature on every transaction
./target/release/vernam-rs bench --prod-l1 --data-dir ./bench-data
```

Close other programs first, and run each test several times. The SSD result changes the most between runs.
