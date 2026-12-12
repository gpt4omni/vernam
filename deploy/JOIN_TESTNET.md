# Joining the Decentralized Vernam (`VRNM`) P2P Network

Vernam (`VRNM`) runs a **zero-dependency, 100% information-theoretically secure** peer-to-peer mesh. Point a new node or wallet at **any single seed peer**, and `/p2p/peers` gossip automatically discovers the rest of the network transitively.

---

## Prerequisites (Build `vrnm` in ~15 Seconds, Offline)

Vernam has **zero external crates** (`std` only) and compiles cleanly on any Linux/macOS host or small VPS (1 vCPU, 512 MB RAM, Rust >= 1.94):

```bash
git clone https://github.com/gpt4omni/vernam.git
cd vernam
cargo build --release --offline --no-default-features --features mainnet,simd
sudo install -m 0755 target/release/vernam-rs /usr/local/bin/vrnm
```

*(Prefer a bare-metal Ubuntu/Debian systemd installer? See [DEPLOY_VPS.md](./DEPLOY_VPS.md).)*

---

## 1. Launch Your Own Seed Node on a VPS

Hardened non-loopback `vrnm node` instances require an explicit operator validator key registry (`--validator-keys /etc/vernam/validators.json` containing 4+ distinct validator public keys) and should be fronted by TLS (see `deploy/Caddyfile`) for external RPC/wallet access:

```bash
# Start P2P seed validator #0 (bound to loopback behind TLS reverse proxy or private mesh IP)
vrnm node \
  --id 0 \
  --data-dir "$HOME/.vernam/node-0" \
  --validator-keys /etc/vernam/validators.json \
  --bind 127.0.0.1:8080 \
  --advertise <YOUR_NODE_ADDRESS>:8080
```

> **Local Loopback Devnet Mode (Non-Mainnet Builds Only):** For local single-machine testing on loopback only, build without `--features mainnet` and run:
> ```bash
> vrnm testnet --bind 127.0.0.1:8080
> ```

Verify health and live status locally (or via your HTTPS reverse proxy):

```bash
curl -fsS http://127.0.0.1:8080/health
curl -fsS http://127.0.0.1:8080/status
```

---

## 2. Join an Existing Network With Just ONE Seed Peer

Operators join an existing mesh by supplying their shared `--validator-keys` file and **one** `--seed` peer:

```bash
# Validator #1 joins via Seed Node #0
vrnm node \
  --id 1 \
  --data-dir "$HOME/.vernam/node-1" \
  --validator-keys /etc/vernam/validators.json \
  --bind 127.0.0.1:8080 \
  --advertise <NODE_1_ADDRESS>:8080 \
  --seed <SEED_NODE_ADDRESS>:8080
```

A third operator can connect ONLY via Validator #1 and still discover Seed Node #0 automatically via `/p2p/peers` gossip:

```bash
# Validator #2 joins ONLY via Node #1 - automatically discovers Node #0!
vrnm node \
  --id 2 \
  --data-dir "$HOME/.vernam/node-2" \
  --validator-keys /etc/vernam/validators.json \
  --bind 127.0.0.1:8080 \
  --advertise <NODE_2_ADDRESS>:8080 \
  --seed <NODE_1_ADDRESS>:8080
```

### How Transitive Auto-Discovery Works

```text
  [Node 3] --seed--> [Node 2] --seed--> [Node 1] --seed--> [Node 0 (Seed)]
     |                                                            ^
     +---------- automatically discovers Node 1 & Node 0 via -----+
                        periodic /p2p/peers gossip!
```

Verify that every node discovered the full mesh and inspect live finality status:

```bash
# Inspect auto-discovered peer mesh (over HTTPS or local loopback)
curl -fsS https://<YOUR_NODE_DOMAIN>/p2p/peers
curl -fsS https://<YOUR_NODE_DOMAIN>/status
```

To participate in Proof-of-Pad (`PoP`) entropy mining with an authenticated WOTS+ validator keystore and hardware ETSI GS QKD 014 KME, use the interactive `vrnm miner` CLI (the legacy single-shot `POST /pop/mine` route is disabled).

---

## 3. Run the 4-Container Decentralized Mesh (Loopback-Bound)

Place your 4+ validator `validators.json` inside `deploy/config/validators.json`, then test a 4-validator multi-container P2P cluster locally:

```bash
mkdir -p deploy/config
cp /path/to/validators.json deploy/config/validators.json
docker compose -f deploy/docker-compose.multi-node.yml up -d --build
```

This launches 4 isolated, hardened validator containers bound strictly to `127.0.0.1:8080..8083`:

| Container | Host Port | Seed Flag | What It Auto-Discovers |
| :--- | :--- | :--- | :--- |
| `vrnm-node-0` | `http://127.0.0.1:8080` | *(genesis seed)* | `node-1`, `node-2`, `node-3` |
| `vrnm-node-1` | `http://127.0.0.1:8081` | `--seed vrnm-node-0:8080` | `node-0`, `node-2`, `node-3` |
| `vrnm-node-2` | `http://127.0.0.1:8082` | `--seed vrnm-node-1:8080` | `node-0` *(transitive!)*, `node-1`, `node-3` |
| `vrnm-node-3` | `http://127.0.0.1:8083` | `--seed vrnm-node-2:8080` | `node-0` & `node-1` *(transitive!)*, `node-2` |

### Inspect the Live Mesh

```bash
# Confirm vrnm-node-3 discovered node-0 and node-1 despite only seeding with node-2:
curl -fsS http://127.0.0.1:8083/p2p/peers

# Stream logs from all 4 validators
docker compose -f deploy/docker-compose.multi-node.yml logs -f

# Stop and clean up containers + ephemeral volumes
docker compose -f deploy/docker-compose.multi-node.yml down -v
```

---

## 4. Connect `vrnm wallet` Over HTTPS (Air-Gapped Offline-First Flow)

Always connect to remote nodes over **HTTPS** (`https://<YOUR_NODE_DOMAIN>`) or an SSH/TLS tunnel to `http://127.0.0.1:8080`:

```bash
export VRNM_NODE="https://<YOUR_NODE_DOMAIN>"

# 1. Generate air-gapped offline OTS/Hybrid wallets (encrypted at rest)
vrnm wallet keygen --name alice --passphrase-file ~/.vernam/alice.pass
vrnm wallet keygen --name bob   --passphrase-file ~/.vernam/bob.pass

# 2. Prepare unsigned transaction online using watch_only.json
vrnm wallet prepare-tx --from ~/.vernam/wallets/alice/watch_only.json \
  --to <BOB_VRNM1_ADDRESS> --amount 500000 --out unsigned_tx.json --node "$VRNM_NODE"

# 3. Sign offline on the air-gapped wallet and broadcast online
vrnm wallet sign-offline --name alice --in unsigned_tx.json --out signed_tx.json \
  --passphrase-file ~/.vernam/alice.pass
vrnm wallet broadcast --in signed_tx.json --node "$VRNM_NODE"

# 4. Check node & discovered mesh status
vrnm wallet status --node "$VRNM_NODE"
```

### Automatic Peer Discovery & Failover

When `vrnm wallet` talks to `VRNM_NODE`, it queries `GET /p2p/peers` to learn other healthy validators in the mesh. If your primary node goes offline, restarts, or drops packets, `vrnm wallet` fails over across validated public peers (with SSRF protection blocking private/loopback/metadata redirections).

You can test failover live with the 4-container loopback mesh:

```bash
# 1. Start interacting through node-0 (port 8080)
export VRNM_NODE="http://127.0.0.1:8080"
vrnm wallet status --node "$VRNM_NODE"

# 2. Take node-0 offline to simulate a VPS outage
docker compose -f deploy/docker-compose.multi-node.yml stop vrnm-node-0

# 3. Query again - wallet fails over seamlessly to discovered peers (8081..8083)!
vrnm wallet status --node "$VRNM_NODE"

# 4. Bring node-0 back online
docker compose -f deploy/docker-compose.multi-node.yml start vrnm-node-0
```

---

## Security & OTP/OTS Pad Hygiene (Critical)

- **Never clone or share keystore/pad volumes across nodes:** Every validator container in `docker-compose.multi-node.yml` mounts its own isolated data volume (`vrnm-node-0-data` .. `vrnm-node-3-data`). Cloning a burned `WalPadBook` or WOTS+/USS WAL volume onto another machine causes **two-time pad/leaf reuse**, breaking security.
- **No VM snapshots of burned pads:** Exclude `/var/lib/vernam` from VM rollback snapshots. On disk loss, start with fresh OS/QKD entropy pads and resync from healthy peers.
- **HTTPS for all remote endpoints:** Always front port `8080` with Caddy TLS (see `--profile https` in [DEPLOY_VPS.md](./DEPLOY_VPS.md)) before connecting external wallets.
