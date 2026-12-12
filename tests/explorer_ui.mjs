// Run with node --test tests/explorer_ui.mjs. Execute the embedded client without a network or DOM dependency.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { runInNewContext } from 'node:vm';

const source = readFileSync(new URL('../src/explorer_ui.rs', import.meta.url), 'utf8');
const script = source.split('<script>')[1].split('bindExplorerEvents();')[0];

function explorer() {
  const elements = Object.fromEntries(Array.from(source.matchAll(/<[^>]*\bid="([\w-]+)"[^>]*>/g), ([tag, id]) => [
    id, {
      valueAsNumber: Number(tag.match(/value="(\d+)"/)?.[1]),
      labels: [{ textContent: id }], validity: { valid: true }, style: {},
      classList: { add() {}, remove() {} },
    },
  ]));
  const routes = {};
  let now = 0;
  const ui = {
    document: { getElementById: id => elements[id] },
    window: { location: new URL('http://127.0.0.1:8123') },
    Date: { now: () => now },
    fetch: async path => {
      if (!(path in routes)) throw new Error('Unavailable ' + path);
      const data = await routes[path];
      return { ok: true, text: async () => JSON.stringify(data) };
    },
  };
  runInNewContext(script, ui);
  return { ui, elements, routes, advance: ms => { now += ms; } };
}

test('live TPS ignores the first lifetime count and counter resets, with frozen fallback when work fails', async () => {
  const { ui, elements, routes, advance } = explorer();
  const status = routes['/status'] = {
    hardened_mode: true, blocks_finalized: 100, express_txs: 93,
    public_mining_enabled: false, public_mining_difficulty: 9, network_difficulty: 1,
  };
  await ui.refreshStatus();
  assert.equal(elements['k-tps'].textContent, 'Live TPS: --');
  assert.equal(elements['btn-express'].disabled, true);
  assert.equal(elements['btn-faucet'].disabled, true);
  assert.equal(elements['pub-mine-status'].textContent, 'SAFETY FROZEN');
  assert.equal(elements['pub-mine-diff'].textContent, 'diff: 9');
  advance(3000);
  status.express_txs += 15;
  await ui.refreshStatus();
  assert.equal(elements['k-tps'].textContent, 'Live TPS: 5.0/s');
  advance(3000);
  status.express_txs = 0;
  await ui.refreshStatus();
  assert.equal(elements['k-tps'].textContent, 'Live TPS: --');
});

test('single-node testnet shows validators and multi-node discovery marks self', async () => {
  const { ui, elements, routes } = explorer();
  routes['/status'] = { blocks_finalized: 0, hardened_mode: false, validators: [{ id: 0, online: true }] };
  routes['/p2p/peers'] = [{ node_id: 0, addr: 'local:8080' }];
  await ui.refreshStatus();
  await ui.refreshPeers();
  assert.match(elements['peer-tbody'].innerHTML, /local-bft-cluster/);
  routes['/p2p/peers'].push({ node_id: 1, addr: 'remote:8080' });
  await ui.refreshPeers();
  assert.match(elements['peer-tbody'].innerHTML, /SELF.*?[\s\S]*remote:8080/);
});

test('P2P and stateless gateway schemas display real heights, balances and missing metrics', async () => {
  const { ui, elements, routes } = explorer();
  routes['/status'] = { node_id: 0, height: 14, tx_count: 10, allow_dev_faucet: true };
  routes['/balance/1'] = { account_id: 1, balance: 500, height: 14 };
  await ui.refreshStatus();
  await ui.loadBalance();
  assert.equal(elements['k-blocks'].textContent, 14);
  assert.equal(elements['k-express'].textContent, 10);
  assert.equal(elements['b-exp'].textContent, 500);
  assert.equal(elements['b-ep'].textContent, '--');
  routes['/status'] = { mode: 'stateless-rpc-gateway', verified_tip_height: 25, safety_frozen: true };
  await ui.refreshStatus();
  assert.equal(elements['k-blocks'].textContent, 25);
  assert.equal(elements['aud-qber'].textContent, 'PENDING');
  assert.equal(elements['pub-mine-status'].textContent, 'UNAVAILABLE');
  assert.match(elements['node-mode'].textContent, /SAFETY FROZEN/);
});

test('invalid or self-directed Express transfers leave auth keys available', async () => {
  const { ui, elements, routes } = explorer();
  routes['/account/register'] = { keys: [{ pad_id: 1, r: '0x02', s: '0x03' }] };
  await ui.registerAccountAuthKeys();
  for (const value of [NaN, 2.5, Number.MAX_SAFE_INTEGER + 1, 1]) {
    elements['e-to'].valueAsNumber = value;
    await ui.doExpress();
    assert.match(elements['auth-keys-pill'].textContent, /^1 KEYS/);
  }
});

test('clearing keys redacts the inspector immediately and discards delayed private responses', async () => {
  const { ui, elements, routes } = explorer();
  routes['/account/register'] = { keys: [1, 2].map(pad_id => ({ pad_id, r: '0x02', s: '0x03' })) };
  routes['/balance/private'] = { account_id: 1, shielded_balance: 1234 };
  await ui.registerAccountAuthKeys();
  await ui.unlockPrivateBalance();
  assert.equal(elements['b-sh'].textContent, '1234');
  const delayed = ui.unlockPrivateBalance();
  ui.clearSessionAuthKeys();
  await delayed;
  assert.equal(elements['b-sh'].textContent, 'REDACTED');
  assert.doesNotMatch(elements['bal-out'].textContent, /1234/);
});

test('an older public balance request cannot replace a new account', async () => {
  const { ui, elements, routes } = explorer();
  let complete;
  routes['/balance/1'] = new Promise(resolve => { complete = resolve; });
  const slow = ui.loadBalance();
  elements['i-acct'].valueAsNumber = 2;
  routes['/balance/2'] = { express_balance: 2 };
  await ui.loadBalance(true);
  complete({ express_balance: 1 });
  await slow;
  assert.equal(elements['b-exp'].textContent, 2);
});

test('explicit faucet policy overrides devnet defaults and freezes disable every write', async () => {
  const { ui, elements, routes } = explorer();
  const status = routes['/status'] = { blocks_finalized: 0, hardened_mode: false, allow_dev_faucet: false };
  await ui.refreshStatus();
  assert.equal(elements['btn-faucet'].disabled, true);
  assert.equal(elements['btn-express'].disabled, false);
  status.allow_dev_faucet = true;
  status.safety_frozen = true;
  await ui.refreshStatus();
  for (const id of ['faucet', 'reg-keys', 'express', 'shielded', 'unlock-bal']) {
    assert.equal(elements['btn-' + id].disabled, true);
  }
});
