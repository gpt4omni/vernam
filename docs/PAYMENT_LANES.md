# Payment lanes

Payment lanes let several nodes agree on payments side by side. The code is in `src/payment_lanes`. It is new, it has had no outside review, and the live test node (`vernam-rs testnet`) does not use it yet.

## The idea

Two payments only get in each other's way when they spend from the same account. So the nodes don't need one order for everything. They need one order for each account.

1. **Every node leads a lane.** Account 5 in a cluster of four belongs to lane 1, because 5 divided by 4 leaves 1. Everything the account spends goes through that lane, in order. The four lanes run at the same time.
2. **Three of four nodes must agree on every batch.** The lane's node sends each batch to the others. Each node checks all of it, saves it, and votes in two rounds. This is Bracha's reliable broadcast. Two different batches can never both win the same place, so nobody can spend the same money twice, even with the help of one dishonest node.
3. **A sender signs many payments at once.** One run holds up to 65,536 payments and has one secret tag for each node. No node can forge a tag that another node accepts.
4. **One pass over the bytes.** One BLAKE3 digest is what the sender signs, what the nodes vote on, and what protects the log. Many short runs are hashed side by side.
5. **Balances without locks.** Each lane adds to its own column of credits. A balance is the sum of the columns minus what was spent, so the lanes never wait for each other to write.
6. **The log is the send buffer.** A node saves a batch before it sends it. On Linux, the kernel then sends it to the other nodes straight from the file's memory.

## What it guarantees

With four nodes, one of them may be dishonest or switched off:

- Honest nodes never apply different batches.
- Money moves only if at least one honest node checked the sender's tag itself. Then it moves on all honest nodes.
- An answer of "applied" means the payment is final. At least two honest nodes have written it to their logs and synced them.
- If one node stops, the other three lanes go on. When it returns, it catches up by itself.
- If two nodes stop, nothing is decided until one of them is back.

## What it does not do yet

- **A stopped lane waits.** Accounts of a stopped node can receive money but not spend it until the node is back.
- **A dishonest node can lock money in its own lane.** It can't take it, but it can stop its lane, or order a payment that the sender never signed. That payment never happens, but the amount stays reserved.
- **Accounts belong to whoever opens them first.** Only accounts in the genesis list have a fixed owner. Open your account before anyone pays you.
- **Session keys need a private connection.** A client gives each node its own key without encryption. Use a private network or a tunnel.
- **Client connections are not limited.** Keep the port behind a firewall or a proxy.
- **Logs keep growing.** There are no snapshots yet, and a node reads its whole log when it starts.
- **Fees are only counted.** 20% is burned. The rest is kept apart for the nodes, but not paid out.
- There are 65,536 accounts, and up to 16 nodes.

## Try it

Four node processes on this computer, with a client that pays as fast as it can:

```bash
./target/release/vernam-rs lanes bench
```

To run a cluster yourself, make the keys once and give each node only its own file:

```bash
./target/release/vernam-rs lanes keygen --nodes 4 --out ./lane-keys
```

The genesis file has one line for each account, with its number, its owner's address and its amount. It must be the same on every node. Then start each node with its own index:

```bash
./target/release/vernam-rs lanes node --node 0 --bind 10.0.0.1:9400 --peers 10.0.0.1:9400,10.0.0.2:9400,10.0.0.3:9400,10.0.0.4:9400 --link-keys ./node0.keys --genesis ./genesis.txt --data-dir ./lanes
```

There is no wallet command for lanes yet. Programs use `LaneClient` from the Rust library.

## How it was tested

- A simulation runs 60,000 random orders of votes with a dishonest node.
- Real clusters run with a dishonest node that sends different batches to different nodes, makes up payments, overdraws accounts, holds its clock back, withholds its votes, or sends rubbish.
- Real node processes are killed in the middle of traffic, one at a time and all at once.
- Random traffic with restarts must end with the same balances as a simple list.
- Ten checks were removed from the code on purpose, one at a time. Each time, at least one test failed.
