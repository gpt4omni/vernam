# Commands

Build everything first:

```bash
cargo build --workspace --release --offline
```

Each program has a full list of options under `help`, for example `./target/release/vernam-rs help`.

## Wallet

A wallet is created offline and needs a passphrase. Put it in a file that only you can read:

```bash
mkdir -p ~/.vernam
(umask 077; head -c 24 /dev/urandom | base64 > ~/.vernam/alice.pass)
./target/release/vernam-rs wallet keygen --name alice --network testnet \
  --passphrase-file ~/.vernam/alice.pass
```

This prints your address. Back up both the wallet folder and the passphrase file, because nobody can recover them for you.

To send a payment, prepare it on a connected computer, sign it offline, then send it:

```bash
./target/release/vernam-rs wallet prepare-tx --from alice --to <address> --amount 500 --out unsigned.json
./target/release/vernam-rs wallet sign-offline --name alice --in unsigned.json --out signed.json \
  --passphrase-file ~/.vernam/alice.pass
./target/release/vernam-rs wallet broadcast --in signed.json
```

Signing uses up a one-time key, so the wallet asks you to type `YES` first.

## Mining

With a node running, mine to your address:

```bash
./target/release/vernam-rs miner --cores 4 --node http://127.0.0.1:8080 --payout <address>
```

## Tokens, subnets and agents

```bash
# Create a token and check it
./target/release/vernam-kit asset create --network testnet --name "AgentUSD" --symbol AUSD \
  --decimals 6 --supply 1000000000 --policy fixed-cap --out ausd.json
./target/release/vernam-kit asset verify ausd.json

# Create a subnet for agents and check it
./target/release/vernam-kit subnet init --network testnet --name "ai-swarm" \
  --preset ai-agent-swarm --x402 --mcp --out swarm.json
./target/release/vernam-kit subnet verify swarm.json

# Watch an agent pay for tool calls, and get stopped at its spending limit
./target/release/vernam-kit x402-demo
```

## Demos

```bash
./target/release/vernam-rs hyperscale-demo   # the parts of the billion goal
./target/release/vernam-rs agi-demo          # agent wallets and programs
./target/release/vernam-kit vm-bench         # the small virtual machine
```

## Checks

```bash
./target/release/vernam-rs security-check
./target/release/vernam-rs genesis verify genesis/mainnet.json
./target/release/vernam-bench fuzz --seconds 15 --threads 8
./target/release/vernam-bench localnet-chaos
./target/release/vernam-bench wan-sol
```

`localnet-chaos` breaks nodes on purpose to see if the rest recover. `wan-sol` tests agreement with 100 ms of added delay.

The strict test run used before a release:

```bash
RUSTFLAGS="-D warnings" VRNM_STRICT_SPEC_CONSTANTS=1 VRNM_STRICT_DASHES=1 cargo test --workspace --release
```

## Payment lanes

```bash
# Four node processes that agree on payments, on this computer
./target/release/vernam-rs lanes bench
```

To run the nodes yourself, or to pay from a wallet, see [Payment lanes](PAYMENT_LANES.md).

## Mainnet build

`--features mainnet` leaves out the test node and the demos. The test node only accepts connections from your own computer unless you start it with `--hardened` and your own validator keys. See [Deploy on a server](../deploy/DEPLOY_VPS.md) and the [mainnet runbook](MAINNET_RUNBOOK.md).
