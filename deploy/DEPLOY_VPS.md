# Deploying the Vernam (`VRNM`) Node on a VPS

Vernam is written in **zero-dependency Rust**, so it compiles cleanly offline and runs comfortably on an entry-level VPS (1 vCPU, 512 MB RAM, Ubuntu 22.04+/Debian 12+).

Choose **Option A** for a direct bare-metal `systemd` install or **Option B** for Docker Compose (with automatic Let's Encrypt HTTPS via Caddy).

---

## Option A: Verified Bare-Metal Ubuntu/Debian VPS Setup

Never pipe an unverified remote script directly into `sudo bash`. Clone the repository, check out a verified release tag or commit, inspect `deploy/vps-setup.sh`, provision `/etc/vernam/validators.json`, and then run the script:

```bash
git clone https://github.com/gpt4omni/vernam.git
cd vernam
# Pin to a verified release tag or audited commit SHA before inspecting:
git checkout <VERIFIED_TAG_OR_COMMIT>
less deploy/vps-setup.sh

# Provision your operator validator public-key registry first (4+ distinct keys):
sudo install -d -m 0755 /etc/vernam
sudo install -m 0644 /path/to/your/validators.json /etc/vernam/validators.json

# Run the inspected provisioning script:
sudo bash deploy/vps-setup.sh
```

What `vps-setup.sh` does (idempotently):
1. Installs `build-essential`, `curl`, and `git` if missing.
2. Verifies an existing Rust >= 1.94 toolchain (refuses unverified remote `curl|sh` installers).
3. Compiles `cargo build --release --offline --no-default-features --features mainnet,simd` and installs `/usr/local/bin/vrnm` (plus `/usr/local/bin/vernam-rs`).
4. Creates a dedicated non-login system user `vernam` and `/var/lib/vernam` (`0700`).
5. Verifies `/etc/vernam/validators.json` exists and installs the hardened `vernam-testnet.service` (`ProtectSystem=strict`, `ReadWritePaths=${VRNM_DATA_DIR}`, `NoNewPrivileges=true`, `PrivateTmp=true`, `ProtectHome=true`, `UMask=0077`) bound to `127.0.0.1:8080` by default.
6. Keeps plaintext `8080/tcp` closed on UFW by default, verifies `http://127.0.0.1:8080/health`, and prints next steps to front port `8080` with HTTPS (Caddy).

### Managing the Bare-Metal Service

```bash
sudo systemctl status vernam-testnet.service
sudo journalctl -fu vernam-testnet.service
sudo systemctl restart vernam-testnet.service
```

You can override defaults before running the installer:

```bash
VRNM_BIND=127.0.0.1:9090 VRNM_DATA_DIR=/srv/vernam sudo -E bash deploy/vps-setup.sh
```

---

## Option B: Docker Compose (with Automatic HTTPS via Caddy)

### 1. Provision Validator Keys & Start Loopback Node

Place your operator `validators.json` file (4+ distinct validator public keys) inside `deploy/config/validators.json`, then start from the repository root:

```bash
mkdir -p deploy/config
cp /path/to/your/validators.json deploy/config/validators.json
docker compose -f deploy/docker-compose.yml up -d --build
```

Verify the node is healthy on loopback:

```bash
curl -fsS http://127.0.0.1:8080/health
```

### 2. Automatic Let's Encrypt HTTPS (Caddy Reverse Proxy)

Point an `A` / `AAAA` DNS record (e.g. `testnet.yourdomain.com`) at your VPS, ensure ports `80` and `443` are open, and launch with the `https` profile:

```bash
VRNM_DOMAIN=testnet.yourdomain.com \
VRNM_PORT=127.0.0.1:8080 \
  docker compose -f deploy/docker-compose.yml --profile https up -d --build
```

Setting `VRNM_PORT=127.0.0.1:8080` keeps port `8080` bound only to loopback so all external traffic enters through Caddy over HTTPS (`https://testnet.yourdomain.com`).

Container hardening included by default:
- Multi-stage offline Rust build with pinned image tags (and digest-pinning `ARG` support)
- Non-root `vernam` user (UID/GID `10001`) and `0700` persistent volume (`vernam-data:/var/lib/vernam`)
- `read_only: true` root filesystem with `noexec,nosuid` `/tmp` tmpfs
- `cap_drop: ALL`, `no-new-privileges:true`, and `HEALTHCHECK` on `/health`

### Updating / Viewing Logs

```bash
docker compose -f deploy/docker-compose.yml logs -f vernam-testnet
docker compose -f deploy/docker-compose.yml up -d --build
```

---

## Connecting Your Local `vrnm` CLI Wallet Over HTTPS

Install `vrnm` locally (`cargo build --release --offline --no-default-features --features mainnet,simd` -> `target/release/vernam-rs`, or symlink to `vrnm`), generate an air-gapped OTS/Hybrid wallet, and connect over HTTPS (or an SSH/TLS tunnel to `127.0.0.1:8080`):

```bash
export VRNM_NODE="https://testnet.yourdomain.com"

# 1. Generate an offline-first OTS wallet + watch_only.json
vrnm wallet keygen --name alice --passphrase-file ~/.vernam/alice.pass

# 2. Prepare unsigned tx online using watch_only.json, sign offline, and broadcast
vrnm wallet prepare-tx --from ~/.vernam/wallets/alice/watch_only.json \
  --to <RECIPIENT_VRNM1_ADDRESS> --amount 100000 --out unsigned_tx.json --node "$VRNM_NODE"
vrnm wallet sign-offline --name alice --in unsigned_tx.json --out signed_tx.json \
  --passphrase-file ~/.vernam/alice.pass
vrnm wallet broadcast --in signed_tx.json --node "$VRNM_NODE"
```

---

## Security Checklist

- **Firewall**: Allow only SSH (`22/tcp`) and TLS ports (`80/tcp` + `443/tcp` when using Caddy). Keep `8080` bound to `127.0.0.1` and closed on external interfaces.
- **HTTPS / TLS & Edge Limits**: Always terminate TLS (e.g. Caddy `--profile https`) and enforce edge per-client connection/rate limits before exposing an endpoint to external wallets or browsers.
- **Strict State Permissions**: Keep `/var/lib/vernam` owned by `vernam:vernam` with mode `0700` (and OTP/OTS/USS keystore files at `0600`). Do not run the node as `root`.
- **CRITICAL - WAL & OTP Pad Backup Warning**:
  > **NEVER snapshot, clone, or restore an old backup of burned One-Time Pad (`WalPadBook`) or WOTS+/USS WAL files!**
  >
  > Vernam's information-theoretic security depends on **strict single-use** of every OTP page, USS polynomial slot, and Carter-Wegman MAC key. Rolling back a disk snapshot or restoring a backup containing previously burned pads causes **two-time pad reuse**, which catastrophically leaks plaintext XORs and MAC keys.
  >
  > Exclude OTP pad books and WAL burn logs from VM snapshots and automated restore jobs. If a node disk fails, provision **fresh OTP pads** and re-sync the chain instead of restoring old pad state.

## Persistent peers for the testnet HTTP daemon

Build the default-feature binary with `cargo build --locked --offline --release -p vernam-rs --bin vernam-rs`. These flags apply to `testnet`. The separate `node` command uses seed discovery.

Give each daemon its own data directory, a unique registered validator ID and a reachable advertised address. Use the same validator public-key registry on all hosts. On a four-node network, configure each node with the other three IDs. This example shows node 0 with documentation IPs. Replace them with the actual addresses.

```bash
VRNM_ADVERTISE=192.0.2.10:8080 vrnm testnet --hardened \
  --bind 0.0.0.0:8080 --data-dir /var/lib/vernam \
  --validator-keys /etc/vernam/validators.json --validator-id 0 \
  --mining-peer 1@192.0.2.11:8080 --mining-peer 2@192.0.2.12:8080 \
  --mining-peer 3@192.0.2.13:8080 \
  --lanes-bind 10.0.0.10:9400 \
  --lanes-peers 10.0.0.10:9400,10.0.0.11:9400,10.0.0.12:9400,10.0.0.13:9400 \
  --lanes-keys /etc/vernam/lanes.keys --lanes-genesis /etc/vernam/lanes.genesis
```

* Include these arguments in the service definition so they survive a restart. Restrict inbound access to intended peers and clients. Allow peer HTTP requests for the advertised IP in your proxy configuration if applicable.
* `--mining-peer ID@IP:PORT` accepts literal addresses and enforces hardened address restrictions. Each configured peer is probed for its chain and node ID before appearing as verified. Public announcements remain temporary. Nodes retain up to 256 recent public mining proofs in `mining_history.bin`, starting with blocks accepted after upgrade. A lagging node requests up to eight missing proofs per configured peer per cycle and validates each through the normal block handler. This cannot resolve forks or recover older history.
* The `--lanes-*` settings let the nodes agree on payments. Make the keys once with `vrnm lanes keygen --nodes 4 --out ./lane-keys`, and give each node only its own file as `/etc/vernam/lanes.keys`. The genesis file must be the same on every node. Use an encrypted private network such as WireGuard for the lane addresses, and don't open port 9400 to the internet. If one node is down, the others go on, and it catches up when it returns. See [Payment lanes](../docs/PAYMENT_LANES.md).
* Never restore an old copy of the `lanes` folder in the data directory. The node would forget votes it already gave.
* Check `/p2p/peers` for one local entry and three distinct remote IDs and `/metrics` for `vernam_peers_verified 3`. Compare `/p2p/tip` heights and hashes, `/mine/work` challenges, and the supplies and the `state_digest` of the lanes in `/status` on all four hosts. `vernam_lane_nodes_online` in `/metrics` should be 4. A peer count alone cannot demonstrate convergence. A proof is available via `GET /p2p/mined_block/<zero-based-height>` while cached.
