// Run with node --test tests/explorer_ui.mjs. Execute the explorer's client without a network or DOM dependency.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { runInNewContext } from 'node:vm';

const read = name => readFileSync(new URL('../src/explorer/' + name, import.meta.url), 'utf8');
const source = read('page.html');
const script = read('app.js');

function explorer() {
  const elements = Object.fromEntries(Array.from(source.matchAll(/<[^>]*\bid="([\w-]+)"[^>]*>/g), ([tag, id]) => [
    id, {
      textContent: '', innerHTML: '',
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
  const calls = ui.calls = [];
  const { fetch } = ui;
  ui.fetch = (path, opts) => { calls.push([path, opts.body && JSON.parse(opts.body)]); return fetch(path); };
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
  assert.equal(elements['k-tps'].textContent, '');
  assert.equal(elements['btn-express'].disabled, true);
  assert.equal(elements['btn-faucet'].disabled, true);
  assert.equal(elements['pub-mine-status'].textContent, 'Paused for safety');
  assert.equal(elements['pub-mine-diff'].textContent, '9');
  advance(3000);
  status.express_txs += 15;
  await ui.refreshStatus();
  assert.equal(elements['k-tps'].textContent, ', 5.0 a second right now');
  advance(3000);
  status.express_txs = 0;
  await ui.refreshStatus();
  assert.equal(elements['k-tps'].textContent, '');
});

test('single-node testnet shows validators and multi-node discovery marks self', async () => {
  const { ui, elements, routes } = explorer();
  routes['/status'] = { blocks_finalized: 0, hardened_mode: false, validators: [{ id: 0, online: true }] };
  routes['/p2p/peers'] = [{ node_id: 0, addr: 'local:8080' }];
  await ui.refreshStatus();
  await ui.refreshPeers();
  assert.match(elements['peer-tbody'].innerHTML, /Validator 0<.*Inside this node/);
  routes['/p2p/peers'].push({ node_id: 1, addr: 'remote:8080' });
  await ui.refreshPeers();
  assert.match(elements['peer-tbody'].innerHTML, /this node<.*remote:8080/);
});

test('P2P and stateless gateway schemas display real heights, balances and missing metrics', async () => {
  const { ui, elements, routes } = explorer();
  routes['/status'] = { node_id: 0, height: 14, tx_count: 10, allow_dev_faucet: true };
  routes['/balance/1'] = { account_id: 1, balance: 500, height: 14 };
  await ui.refreshStatus();
  await ui.loadBalance();
  assert.equal(elements['k-blocks'].textContent, '14');
  assert.equal(elements['k-express'].textContent, '10');
  assert.equal(elements['b-exp'].textContent, '500 vern');
  assert.equal(elements['t-epoch'].textContent, 'Not reported');
  assert.equal(elements['row-shielded'].hidden, true);
  assert.equal(elements['mine'].hidden, true);
  assert.equal(elements['send-form'].hidden, true);
  assert.equal(elements['go-send'].textContent, 'Look up a balance');
  routes['/status'] = { mode: 'stateless-rpc-gateway', verified_tip_height: 25, safety_frozen: true };
  await ui.refreshStatus();
  assert.equal(elements['k-blocks'].textContent, '25');
  assert.equal(elements['t-qber'].textContent, 'Not reported');
  assert.equal(elements['pub-mine-status'].textContent, 'Not available here');
  assert.match(elements['node-mode'].textContent, /gateway.*stopped confirming payments/);
});

test('invalid or self-directed Express transfers leave auth keys available', async () => {
  const { ui, elements, routes } = explorer();
  routes['/account/register'] = { keys: [{ pad_id: 1, r: '0x02', s: '0x03' }] };
  await ui.registerAccountAuthKeys(1);
  for (const value of [NaN, 2.5, Number.MAX_SAFE_INTEGER + 1, 1]) {
    elements['e-to'].valueAsNumber = value;
    await ui.doExpress();
    assert.match(elements['auth-keys-pill'].textContent, /^1 one-time key /);
  }
});

test('clearing keys redacts the inspector immediately and discards delayed private responses', async () => {
  const { ui, elements, routes } = explorer();
  routes['/account/register'] = { keys: [1, 2].map(pad_id => ({ pad_id, r: '0x02', s: '0x03' })) };
  routes['/balance/private'] = { account_id: 1, shielded_balance: 1234 };
  await ui.registerAccountAuthKeys(1);
  await ui.unlockPrivateBalance();
  assert.equal(elements['b-sh'].textContent, '1,234 vern');
  const delayed = ui.unlockPrivateBalance();
  ui.clearSessionAuthKeys();
  await delayed;
  assert.equal(elements['b-sh'].textContent, 'Hidden');
  assert.doesNotMatch(elements['send-out'].textContent, /1,?234/);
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
  assert.equal(elements['b-exp'].textContent, '2 vern');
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
  for (const id of ['faucet', 'express', 'shielded', 'unlock-bal']) {
    assert.equal(elements['btn-' + id].disabled, true);
  }
});

test('a payment signs with one key, never reuses it, and refills with the last one', async () => {
  const { ui, elements, routes } = explorer();
  let pad = 0;
  Object.defineProperty(routes, '/account/register', { enumerable: true, get: () => ({ keys: [1, 2, 3].map(() => ({ pad_id: ++pad, r: '0x02', s: '0x03' })) }) });
  routes['/status'] = { blocks_finalized: 3, hardened_mode: false };
  routes['/tx/express'] = { block_height: 4 };
  await ui.refreshStatus();
  for (let i = 0; i < 3; i++) await ui.doExpress();
  assert.match(elements['send-out'].textContent, /^Sent 50 vern to account 2 in block 4/);
  const pads = ui.calls.filter(([path, body]) => body && body.auth_pad_id).map(([, body]) => body.auth_pad_id);
  assert.equal(new Set(pads).size, pads.length);
  const registrations = ui.calls.filter(([path]) => path === '/account/register').map(([, body]) => body);
  assert.equal(registrations.length, 2);
  assert.equal(registrations[0].auth_tag, undefined);
  assert.match(registrations[1].auth_tag, /^[0-9a-f]{32}$/);
});

test('activity is written in plain words and cannot inject markup', async () => {
  const { ui, elements, routes } = explorer();
  const show = async event => {
    routes['/status'] = { blocks_finalized: 1, recent_events: [event] };
    await ui.refreshStatus();
    const [, text, detail] = elements['event-list'].innerHTML.match(/^<li title="[^"]*"><span>(.*)<\/span><span>(.*)<\/span><\/li>$/);
    return detail ? `${text} | ${detail}` : text;
  };
  // One line of every kind that testnet_server.rs and p2p_node.rs write.
  for (const [event, text] of [
    ['EXPRESS BFT Block #4: #1 -> #2 (50 VRNM) | burned 2000 vern', 'Account 1 paid account 2 | 50 vern'],
    ['COMMIT Block #3: 7 -> 9 (1200 VRNM, page=1)', 'Account 7 paid account 9 | 1,200 vern'],
    ['SIGNED TX (Hybrid) Block #5: tvrnm1aaaaaaaaaaaaaaaaaaaa -> 9 (75 vern, burned 2 vern)', 'tvrnm1aaaa\u2026aaaaaa paid account 9 | 75 vern'],
    ['SIGNED TX (Hybrid) H#5: 8 -> 9 (75 vern, burned 2 vern)', 'Account 8 paid account 9 | 75 vern'],
    ['FAUCET -> Acct #1: +100000 express, +500 shielded (BFT block #2)', 'Test coins sent to account 1'],
    ['COMMIT Block #1: FAUCET -> 20 (100000 VRNM, page=1)', 'Test coins sent to account 20'],
    ['SHIELDED MPC: Acct #1 -> Bucket #0 (recipient & amount blinded, 132 triples) | burned 50000 vern', 'Account 1 sent a private transfer | Amount hidden'],
    ['PUBLIC MINE: height #0 mined by 12 (+1000000000 vern, diff=16)', 'Block mined by account 12 | 10 VRNM'],
    ['P2P MINED BLOCK: height #1 synced for 12 (+1000000000 vern, diff=16)', 'Block mined by account 12 | 10 VRNM'],
    ['POP SUBMIT VERIFIED: V2 (counterparty V1) epoch #1 (3/3) | subsidy=9 vern', 'Validator 2 submitted a mining result | Accepted'],
    ['POP SUBMIT STAGED: V2 (counterparty V1) epoch #1 (1/3) awaiting quorum', 'Validator 2 submitted a mining result | Waiting for others'],
    ['POP SLASH: V3 rejected in epoch #1 (bad) | slashed=5 vern', 'Validator 3 lost coins for a rejected mining result'],
    ["POP HIJACK SLASH: V3 stole V1's pads in epoch #1 | slashed=5 vern", "Validator 3 lost coins for using another validator's keys"],
    ['EQUIVOCATION PROVEN: V3 at height 9 | slashed=5 vern', 'Validator 3 was caught signing two different blocks'],
    ['FRAUD PROOF (equivocation) VERIFIED for V3 at height 9', 'Validator 3 was caught signing two different blocks'],
    ['APPLY Block #6 from node 1 (2 tx(s), tag=ab..)', 'Block 6 arrived from node 1'],
    ['PEER DISCOVERED: 127.0.0.1:18101', 'Found another node | 127.0.0.1:18101'],
    ['PEER BANNED (BadFrame): 127.0.0.1:18101', 'Blocked a misbehaving node | 127.0.0.1:18101'],
    ['P2P PEER JOINED (unverified): node #4 (10.0.0.4:8080)', 'A new node joined'],
    ['EPOCH REFRESH: PSS -> Epoch #2 | PoP Epoch #1 settled', 'Validators renewed their secret shares'],
    ['GENESIS: 4-validator BFT (V0..V3)', 'The test network started'],
    ['RECOVERED: restored crash-safe snapshot (height=4)', 'The node restarted and restored its data'],
    ['BOOT: node_id=0 addr=127.0.0.1:18100', 'This node started'],
    ['BOOT_CATCHUP: unlocked DurableKernel at height 4 with 3 verified peer acks', 'This node caught up with the network'],
    ['CRITICAL: DurableKernel latch_safety_freeze failed', 'CRITICAL: DurableKernel latch_safety_freeze failed'],
    ['<img src=x onerror=alert(1)>', '&lt;img src=x onerror=alert(1)&gt;'],
  ]) assert.equal(await show(event), text);
});

test('an unreachable node never looks like a node with no activity', async () => {
  const { ui, elements } = explorer();
  await ui.refreshStatus();
  await ui.refreshPeers();
  assert.equal(elements['k-label'].textContent, 'No connection');
  assert.equal(elements['k-express'].textContent, '');
  assert.equal(elements['mesh-mode-pill'].textContent, '');
});
