# Vernam Mainnet Validator Runbook

This runbook covers validator build verification, genesis verification, host setup, key management, monitoring, Emergency Safety Freeze recovery, and upgrades.

Note: Do not run real financial value on mainnet until an independent third-party human audit, a public bug bounty, and physical QKD/distributed Beaver infrastructure are in place (see `SECURITY.md`).

## 1. Reproducible Build and Genesis Verification

Build the production binary offline from a pinned commit or tag using `--features mainnet,simd` (which excludes `testnet-http`, `bench-sim`, and dev/demo routes):

```bash
git checkout <VERIFIED_TAG_OR_COMMIT>
./scripts/reproducible-build.sh --verify-determinism
./scripts/reproducible-build.sh
```

Verify the locked kernel digests and canonical genesis checksums before starting any node:

```bash
./formal/scripts/check_kernel_digests.sh --verify
sha256sum -c genesis/GENESIS_SHA256SUMS.txt
```

Confirm `genesis/mainnet.json` matches the expected `chain_id` (`1`), `address_hrp` (`vrnm`), `prime_p`, `max_supply_vern` (`2100000000000000`), `tail_emission_vern` (`50000000`), `fee_burn_bps` (`2000`), `min_validators` (`4`), and `formal_spec_version` (`111-theorems-41-digests`).

## 2. Host Clock Synchronization (NTP / chrony)

Peer handshakes enforce a strict `+/- 120s` timestamp freshness window. Run `chrony` on every validator and sentry host:

```bash
sudo apt-get update && sudo apt-get install -y chrony
sudo systemctl enable --now chrony
chronyc tracking
chronyc sources -v
```

Confirm system clock offset stays under `100 ms`. Do not run a validator if `chronyc tracking` reports unsynchronized time or repeated large step jumps.

## 3. Sentry Node Topology

Never expose a signing validator directly to the public internet.

- **Validator host:** Bind RPC/metrics to `127.0.0.1` only. Allow P2P traffic strictly from your private sentry node IPs over WireGuard or a private VLAN.
- **Sentry / Gateway hosts:** Run stateless `vrnm gateway --upstream <validator-private-ip:port> --bind 127.0.0.1:8081` fronted by Caddy or Nginx for TLS termination and edge rate limits. Stateless gateways hold zero spend or validator signing keys and run an embedded 1-of-N `LightClient`.
- **Host permissions:** Run under a dedicated non-root `vernam` user with data directory mode `0700` and keystore/WAL files mode `0600`. See `deploy/vernam-testnet.service` for the baseline `systemd` sandboxing flags.

## 4. Offline WOTS+ Keygen and WAL Backup Policy

Generate operator and treasury keys on an air-gapped machine:

```bash
vrnm wallet keygen --name validator-0 --network mainnet --passphrase-file /secure/pass
```

Sign governance or treasury transactions offline using `vrnm wallet prepare-tx` (online, using `watch_only.json`), `vrnm wallet sign-offline` (air-gapped), and `vrnm wallet broadcast` (online).

**CRITICAL WAL AND OTP PAD RULE:**

- **NEVER snapshot, clone, copy while running, or restore an old backup of `nest_ots_wal.bin`, `nest_ots_hwm.bin`, `ots_state.wal`, or `WalPadBook` OTP pad files.**
- WOTS+ leaves and Carter-Wegman / OTP pads are strictly single-use. Rolling back a VM snapshot or restoring an older WAL causes leaf reuse (forging risk) or two-time pad reuse (plaintext/MAC key compromise).
- Exclude `/var/lib/vernam` WAL and pad files from automated VM snapshots and backup restores.
- Back up only the encrypted cold seed material (stored offline). If a validator disk fails, provision fresh keys/pads and re-sync chain state from peers rather than restoring stale WAL state.

## 5. Health Checks, Prometheus Metrics, and Alerting

Nodes expose local monitoring routes for ops automation:

- `/health` or `/healthz`: liveness probe (process alive).
- `/ready`: readiness probe (boot sync complete and node not safety-frozen).
- `/metrics`: node metrics for Prometheus scraping (bind strictly to loopback or a private monitoring VLAN).

Example `prometheus.yml` scrape job:

```yaml
scrape_configs:
  - job_name: vernam
    scrape_interval: 15s
    static_configs:
      - targets: ["127.0.0.1:8090"]
```

Load `deploy/prometheus-alerts.yml` in Prometheus `rule_files` and route alerts to Alertmanager:

- `VernamSafetyFrozen` (critical): `vernam_safety_frozen == 1` triggers immediately.
- `VernamChainStalled` (critical): a five-minute window with no height change persists for `5m`.
- `VernamLowPeerCount` (warning): fewer than `3` tracked P2P peers or verified testnet peers for `5m`. The minimal node has no peer metric.
- `VernamBootSyncStuck` (warning): `vernam_boot_sync_pending == 1` for `10m`.
- `VernamNodeDown` (critical): scrape target unreachable for `1m`.

## 6. Emergency Safety Freeze and Glass-Break Recovery

If `> 1/3` Byzantine validators equivocate or sign an invalid state transition, honest nodes persist `SafetyFreezeState::Frozen` to `MANIFEST.current`, halt finality, and reject untrusted read queries (`503`).

When `VernamSafetyFrozen` fires:

1. **Do not delete `MANIFEST.current`, `MANIFEST.anchor`, or force-restart to clear the freeze.** The freeze is durable by design to protect funds.
2. **Collect and verify fraud evidence offline:** Export the triggering `UniversalFraudCert` (`EQP2`, `SDFM`, or state-validity proof) from logs or peers and independently verify it against the pinned committee pubkeys.
3. **Slash offenders and compute the reconstituted committee:** Run the deterministic Glass-Break plan with the verified `UniversalFraudCert` set. Confirm `100%` bond burn of offending validators and verify the reconstituted honest committee pubkey set matches out-of-band across honest operators.
4. **Apply `RecoveryGenesisHeader`:** Pin the agreed `RecoveryCommitteePlan` on nodes and `LightClient` gateways, apply the signed `RecoveryGenesisHeader`, and verify `vernam_safety_frozen == 0` and block height progression resumes with zero supply discrepancy.

## 7. Safe Upgrade and Rollback Steps

### Upgrading

1. Build and verify the new release with `./scripts/reproducible-build.sh --verify-determinism` and `./formal/scripts/check_kernel_digests.sh --verify`.
2. Confirm all operators agree on the exact binary SHA-256 and target activation height.
3. Stop the validator cleanly (`sudo systemctl stop vernam-mainnet.service`) so `MANIFEST.current`, `MANIFEST.anchor`, and `nest_ots_wal.bin` flush cleanly without partial writes.
4. Replace `/usr/local/bin/vrnm`, start the service, and verify `/healthz`, `/ready`, peer count, and height progression in logs and Prometheus.

### Rollback

1. Binary rollback is safe only between versions sharing the exact same on-disk manifest format (`VRNMMNF3`) and consensus rules prior to a hard-fork activation height.
2. Stop the node cleanly, restore the previous verified binary, and start the node against the **existing** intact data directory.
3. **Never restore an older snapshot of the data directory or OTS WAL during rollback.** If on-disk manifest format changed irreversibly, wipe only chain state (never restoring an old OTS WAL) and re-sync from genesis or verified checkpoints using fresh signing leaves.
