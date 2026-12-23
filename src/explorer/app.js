const VERN_PER_VRNM = 1e8;
const POLL_MS = 3000;
const KEY_BATCH = 8;

// Canonical Carter-Wegman MAC over F_(2^127 - 1) matching Rust bit-for-bit.
const PRIME_P = (1n << 127n) - 1n;
const AUTH_DOMAIN_EXPRESS = 1;
const AUTH_DOMAIN_SHIELDED = 2;
const AUTH_DOMAIN_BALANCE = 3;
const AUTH_DOMAIN_REGISTER = 4;

// One-time keys by account. They live only in this page's memory.
const sessionAuthKeys = {};

let previousSample = null;
let latestStatus = null;
let unlockedPrivateCache = null;
let statusRequest = 0;
let balanceRequest = 0;
let selectionVersion = 0;
let keyVersion = 0;

const $ = id => document.getElementById(id);

function setText(id, text) {
  const el = $(id);
  if (el.textContent !== text) el.textContent = text;
}

function fmt(n) {
  return n == null ? 'Not reported' : Number(n).toLocaleString('en-US', { maximumFractionDigits: 8 });
}

function fmtVrnm(vern) {
  return vern == null ? 'Not reported' : fmt(vern / VERN_PER_VRNM) + ' VRNM';
}

function shortAddress(a) {
  return a.length > 20 ? a.slice(0, 10) + '\u2026' + a.slice(-6) : a;
}

function esc(s) {
  return String(s == null ? '' : s)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function readInteger(id) {
  const input = $(id);
  const value = input.valueAsNumber;
  if (!Number.isSafeInteger(value) || !input.validity.valid) {
    throw new Error(`Enter a whole number in range for "${input.labels[0].textContent}".`);
  }
  return value;
}

function setOut(msg, kind) {
  const el = $('send-out');
  el.textContent = msg;
  el.classList.remove('ok', 'err');
  if (kind) el.classList.add(kind);
}

async function api(path, method = 'GET', body = null) {
  const opts = { method, headers: {} };
  if (body !== null) {
    opts.headers['Content-Type'] = 'application/json';
    opts.body = JSON.stringify(body);
  }
  const res = await fetch(path, opts).catch(() => { throw new Error("This page can't reach its node."); });
  const text = await res.text();
  let data;
  try { data = JSON.parse(text); } catch (_) {
    if (res.ok) throw new Error('Invalid JSON from ' + path);
  }
  if (!res.ok) {
    const err = new Error(data?.error || ('HTTP ' + res.status));
    err.status = res.status;
    throw err;
  }
  if (!data || typeof data !== 'object') throw new Error('Unexpected response from ' + path);
  return data;
}

/* What this node allows */

function isFrozen(s) {
  return s.safety_frozen === true || s.public_mining_enabled === false;
}

function canUseSessionKeys() {
  return latestStatus?.hardened_mode === false && !isFrozen(latestStatus);
}

function canDrip() {
  return !!latestStatus && (latestStatus.allow_dev_faucet ?? latestStatus.hardened_mode === false) && !isFrozen(latestStatus);
}

function updateButtons(busy) {
  const canSign = canUseSessionKeys();
  for (const id of ['btn-express', 'btn-shielded', 'btn-unlock-bal']) $(id).disabled = busy || !canSign;
  $('btn-faucet').disabled = busy || !canDrip();
}

function updateOperationMode(s) {
  const canSign = canUseSessionKeys();
  const frozen = isFrozen(s);
  updateButtons(false);
  $('send-form').hidden = !canSign;
  $('row-private').hidden = !canSign;
  $('btn-faucet').hidden = !canDrip();
  $('fee-note').hidden = !canSign;
  setText('send-title', canSign ? 'Send a test payment.' : 'Look up a balance.');
  setText('go-send', canSign ? 'Send a test payment' : 'Look up a balance');
  setText('nav-send', canSign ? 'Send' : 'Balance');
  setText('acct-label', canSign ? 'Your account' : 'Account');
  setText('send-note', canSign
    ? 'Pick an account, get some free coins, and send them to another account.'
    : frozen ? 'This node has paused all payments for safety.' : 'This node takes payments from wallets, not from this page.');

  const kind = s.mode === 'stateless-rpc-gateway' ? 'This is a gateway. It passes on data from other nodes.'
    : s.node_id != null ? `This is node ${s.node_id} in a network of nodes.`
    : s.hardened_mode === false ? 'This is a test node for one computer.'
    : 'This is a public test node.';
  setText('node-mode', kind + (frozen ? ' It has stopped confirming payments for safety.' : ''));

  // Only some kinds of node offer open mining or keep a list of recent activity.
  for (const id of ['mine', 'nav-mine', 'go-mine']) $(id).hidden = s.public_mining_enabled == null;
  $('latest').hidden = s.recent_events == null;

  const maxAccount = (balancesInLanes() ? 65536 : s.max_accounts ?? 4294967296) - 1;
  $('i-acct').max = maxAccount;
  $('e-to').max = maxAccount;
}

/* One-time keys */

function parseFieldScalar(val) {
  if (typeof val === 'bigint') return ((val % PRIME_P) + PRIME_P) % PRIME_P;
  if (typeof val === 'number') return BigInt(val) % PRIME_P;
  const s = String(val || '').trim();
  if (/^0x[0-9a-fA-F]+$/.test(s)) {
    return BigInt(s) % PRIME_P;
  }
  if (/^[0-9a-fA-F]{32}$/.test(s)) {
    let acc = 0n;
    for (let i = 15; i >= 0; i--) {
      acc = (acc << 8n) | BigInt(parseInt(s.slice(i * 2, i * 2 + 2), 16));
    }
    return acc % PRIME_P;
  }
  return BigInt(s) % PRIME_P;
}

function computeAuthTagHex(domain, acct, a1, a2, a3, padId, rBig, sBig) {
  const r = rBig % PRIME_P;
  let acc = (BigInt(domain) * r) % PRIME_P;
  acc = ((acc + BigInt(acct)) * r) % PRIME_P;
  acc = ((acc + BigInt(a1)) * r) % PRIME_P;
  acc = ((acc + BigInt(a2)) * r) % PRIME_P;
  acc = ((acc + BigInt(a3)) * r) % PRIME_P;
  acc = ((acc + BigInt(padId)) * r) % PRIME_P;
  const tag = (acc + (sBig % PRIME_P)) % PRIME_P;
  let hex = '';
  for (let i = 0; i < 16; i++) hex += Number((tag >> BigInt(i * 8)) & 0xffn).toString(16).padStart(2, '0');
  return hex;
}

function burnKeyMaterial(key) {
  if (!key) return;
  key.r = 0n;
  key.s = 0n;
}

function consumeOneTimeAuthKey(acctId) {
  const list = sessionAuthKeys[acctId];
  if (!list || list.length === 0) throw new Error(`Account ${acctId} has no keys in this page.`);
  const key = list.shift();
  updateSessionKeySummary();
  return key;
}

// Take one key, sign one request with it, and wipe it.
function signOnce(domain, acct, a1, a2, a3) {
  const key = consumeOneTimeAuthKey(acct);
  try {
    return { pad_id: key.pad_id, auth_pad_id: key.pad_id, auth_tag: computeAuthTagHex(domain, acct, a1, a2, a3, key.pad_id, key.r, key.s) };
  } finally {
    burnKeyMaterial(key);
  }
}

function updateSessionKeySummary() {
  const total = Object.values(sessionAuthKeys).reduce((n, list) => n + list.length, 0);
  setText('auth-keys-pill', `${total} one-time key${total === 1 ? '' : 's'} in this page`);
  $('row-keys').hidden = total === 0;
}

// The first batch of keys is free to claim. Later batches must be signed with a key from the one before.
async function registerAccountAuthKeys(acctId) {
  const version = keyVersion;
  const payload = { account_id: acctId, count: KEY_BATCH };
  if (sessionAuthKeys[acctId]?.length) {
    const auth = signOnce(AUTH_DOMAIN_REGISTER, acctId, KEY_BATCH, 0, 0);
    payload.auth_pad_id = auth.auth_pad_id;
    payload.auth_tag = auth.auth_tag;
  }
  let res;
  try {
    res = await api('/account/register', 'POST', payload);
  } catch (err) {
    if (/already registered/.test(err.message)) {
      throw new Error(`Account ${acctId} already has an owner. Pick another account number.`);
    }
    throw err;
  }
  if (version !== keyVersion) return;
  const list = sessionAuthKeys[acctId] ??= [];
  for (const k of Array.isArray(res.keys) ? res.keys : []) {
    list.push({ pad_id: Number(k.pad_id), r: parseFieldScalar(k.r_hex ?? k.r), s: parseFieldScalar(k.s_hex ?? k.s) });
  }
  updateSessionKeySummary();
}

// Keep one key spare, because the next batch has to be signed with it.
async function ensureKeys(acctId) {
  if ((sessionAuthKeys[acctId]?.length ?? 0) < 2) await registerAccountAuthKeys(acctId);
}

function clearSessionAuthKeys() {
  keyVersion++;
  for (const acct of Object.keys(sessionAuthKeys)) {
    for (const k of sessionAuthKeys[acct]) burnKeyMaterial(k);
    delete sessionAuthKeys[acct];
  }
  updateSessionKeySummary();
  setOut('Keys wiped. Pick a new account to keep sending.');
  loadBalance(true);
}

/* Live numbers */

function setConn(isLive) {
  if (isLive) {
    setText('conn-label', 'This node is live. The picture is encrypted again with each new block.');
    setText('k-label', 'Block');
  } else {
    setText('conn-label', "This page can't reach its node. It tries again every 3 seconds.");
    if (!latestStatus) setText('k-label', 'No connection');
  }
  window.vernamPicture?.live(isLive);
}

function who(id) {
  return /^\d+$/.test(id) ? 'account ' + id : shortAddress(id);
}

// Nodes report activity as log lines. Say the common ones in plain words, and show the rest as they are.
function describeEvent(e) {
  const [text, detail = ''] = plainEvent(e) ?? [e];
  // Start with a capital, but leave addresses alone.
  return [text.replace(/^[a-z]+ /, w => w[0].toUpperCase() + w.slice(1)), detail];
}

function plainEvent(e) {
  let m;
  if ((m = e.match(/^(?:FAUCET -> Acct #|COMMIT Block #\d+: FAUCET -> )(\w+)/))) return [`test coins sent to ${who(m[1])}`];
  if ((m = e.match(/^EXPRESS BFT Block #\d+: #(\d+) -> #(\d+) \((\d+)/)) ||
      (m = e.match(/^COMMIT Block #\d+: (\S+) -> (\S+) \((\d+)/)) ||
      (m = e.match(/^SIGNED TX \(.*?\) (?:Block |H)#\d+: (\S+) -> (\S+) \((\d+) vern/))) return [`${who(m[1])} paid ${who(m[2])}`, fmt(m[3]) + ' vern'];
  if ((m = e.match(/^SHIELDED MPC: Acct #(\d+)/))) return [`account ${m[1]} sent a private transfer`, 'Amount hidden'];
  if ((m = e.match(/^(?:PUBLIC MINE|P2P MINED BLOCK): height #\d+ (?:mined by|synced for) (\S+) \(\+(\d+)/))) return [`block mined by ${who(m[1])}`, fmtVrnm(m[2])];
  if ((m = e.match(/^POP SUBMIT (VERIFIED|STAGED): V(\d+)/))) return [`validator ${m[2]} submitted a mining result`, m[1] === 'VERIFIED' ? 'Accepted' : 'Waiting for others'];
  if ((m = e.match(/^POP SLASH: V(\d+)/))) return [`validator ${m[1]} lost coins for a rejected mining result`];
  if ((m = e.match(/^POP HIJACK SLASH: V(\d+)/))) return [`validator ${m[1]} lost coins for using another validator's keys`];
  if ((m = e.match(/^(?:EQUIVOCATION PROVEN: |FRAUD PROOF \(equivocation\) VERIFIED for )V(\d+)/))) return [`validator ${m[1]} was caught signing two different blocks`];
  if ((m = e.match(/^APPLY Block #(\d+) from node (\S+)/))) return [`block ${m[1]} arrived from node ${m[2]}`];
  if ((m = e.match(/^PEER DISCOVERED: (.+)/))) return ['found another node', m[1]];
  if ((m = e.match(/^PEER BANNED .*?: (.+)/))) return ['blocked a misbehaving node', m[1]];
  if ((m = e.match(/^LANES STOPPED: (.+)/))) return ['this node stopped taking payments', m[1]];
  if (e.startsWith('P2P PEER JOINED')) return ['a new node joined'];
  if (e.startsWith('EPOCH REFRESH')) return ['validators renewed their secret shares'];
  if (e.startsWith('GENESIS')) return ['the test network started'];
  if (e.startsWith('RECOVERED')) return ['the node restarted and restored its data'];
  if (e.startsWith('BOOT_CATCHUP')) return ['this node caught up with the network'];
  if (e.startsWith('BOOT:')) return ['this node started'];
  return null;
}

function renderEvents(list) {
  const rows = (list || []).slice(-8).reverse().map(e => {
    const [text, detail] = describeEvent(String(e));
    return `<li title="${esc(e)}"><span>${esc(text)}</span><span>${esc(detail)}</span></li>`;
  });
  const html = rows.join('') || '<li><span>Nothing has happened yet.</span></li>';
  const el = $('event-list');
  if (el.innerHTML !== html) el.innerHTML = html;
}

function renderMining(s, work) {
  const enabled = s?.public_mining_enabled == null ? null : !isFrozen(s) && (work?.mining_enabled ?? true);
  setText('pub-mine-status', enabled == null ? 'Not available here' : enabled ? 'Open to everyone' : 'Paused for safety');
  const reward = work?.reward_vern ?? s?.public_mining_reward_vern;
  setText('pub-mine-reward', fmtVrnm(reward));
  setText('pub-mine-height', fmt(work?.height ?? s?.public_mining_height));
  setText('pub-mine-diff', fmt(work?.network_difficulty ?? s?.public_mining_difficulty));
}

async function refreshStatus() {
  const request = ++statusRequest;
  try {
    const s = await api('/status');
    if (request !== statusRequest) return;
    const height = s.blocks_finalized ?? s.height ?? s.verified_tip_height;
    if (height == null) throw new Error('Unknown node status');
    const modeFields = ['mode', 'node_id', 'hardened_mode', 'allow_dev_faucet', 'safety_frozen', 'public_mining_enabled', 'max_accounts', 'num_buckets', 'bucket_size'];
    const modeChanged = !latestStatus || modeFields.some(k => s[k] !== latestStatus[k]);
    latestStatus = s;
    if (modeChanged) {
      updateOperationMode(s);
      initQuickConnect();
    }
    setConn(true);

    const now = Date.now();
    const direct = s.express_txs ?? s.tx_count;
    const count = s.lanes ? (direct ?? 0) + s.lanes.payments : direct;
    let tps = null;
    if (!modeChanged && previousSample && count >= previousSample.count && now > previousSample.time) {
      tps = (count - previousSample.count) * 1000 / (now - previousSample.time);
    }
    previousSample = count == null ? null : { count, time: now };

    setText('k-blocks', fmt(height));
    $('row-express').hidden = count == null;
    setText('k-express', fmt(count));
    setText('k-tps', tps ? `, ${tps.toFixed(1)} a second right now` : '');
    $('row-shielded').hidden = s.shielded_txs == null;
    setText('k-shielded', fmt(s.shielded_txs));
    $('row-burned').hidden = s.total_burned_vern == null;
    setText('k-burned', fmt((s.total_burned_vern ?? 0) / VERN_PER_VRNM));

    setText('t-circ', fmtVrnm(s.circulating_supply_vern));
    setText('t-minted', fmtVrnm(s.total_minted_vern));
    setText('t-epoch', fmt(s.pss_epoch));
    setText('t-mine-epoch', fmt(s.tokenomics_epoch));
    setText('t-pool', fmt(s.beaver_pool_remaining));
    setText('t-qber', s.last_qber == null ? 'Not reported' : (s.last_qber * 100).toFixed(2) + '%');

    renderEvents(s.recent_events);
    renderLanes(s.lanes);
    window.vernamPicture?.block(height, tps ?? 0);
    renderMining(s);
    if (s.public_mining_enabled != null) {
      const work = await api('/mine/work').catch(() => null);
      if (request === statusRequest) renderMining(s, work);
    }
  } catch (err) {
    if (request !== statusRequest) return;
    previousSample = null;
    setText('k-tps', '');
    renderMining(null);
    setConn(false);
  }
}

/* Payment lanes */

// On a network, the accounts that wallets pay from are in the lanes.
function balancesInLanes() {
  return latestStatus?.lanes != null && !canUseSessionKeys();
}

function renderLanes(lanes) {
  $('lanes').hidden = !lanes;
  if (!lanes) return;
  const nodes = lanes.lanes.length;
  const needed = Math.floor((nodes + Math.floor((nodes - 1) / 3)) / 2) + 1;
  setText('lanes-note', lanes.running
    ? `Each node leads one lane, and all lanes run at the same time. A payment counts once ${needed} of ${nodes} nodes agree.`
    : `This node has stopped taking part: ${lanes.stopped}.`);
  const html = lanes.lanes.map((lane, id) => {
    const state = !lanes.running ? 'Stopped' : !lanes.online[id] ? 'Waits for its node' : 'Open';
    return `<tr><td>Node ${id}${id === lanes.node ? ' <small>this node</small>' : ''}</td><td>${esc(fmt(lane.batches))}</td>` +
      `<td>${esc(fmt(lane.payments))}</td><td>${state}</td></tr>`;
  }).join('');
  const el = $('lane-tbody');
  if (el.innerHTML !== html) el.innerHTML = html;
}

/* Nodes */

function renderPeers(rows, summary) {
  setText('mesh-mode-pill', summary);
  const html = rows.map(p => {
    const label = p.label ?? ('Node ' + (p.node_id ?? p.id ?? '?'));
    const addr = p.advertise_addr || p.addr || p.address || p.endpoint || p.url || 'Not reported';
    const state = String(p.status || '').toLowerCase();
    const online = p.healthy === true || p.online === true || state === 'active' || state === 'healthy';
    return `<tr><td>${esc(label)}${p.is_self ? ' <small>this node</small>' : ''}</td><td>${esc(addr)}</td>` +
      `<td>${esc(fmt(p.height ?? p.block_height))}</td><td>${online ? 'Online' : 'Offline'}</td></tr>`;
  }).join('');
  const el = $('peer-tbody');
  if (el.innerHTML !== html) el.innerHTML = html;
}

async function refreshPeers() {
  try {
    const data = await api('/p2p/peers');
    const list = [];
    const selfNode = data.self_node || data.self || data.local_node || null;
    const peers = Array.isArray(data) ? data : (data.peers || data.nodes || []);
    if (selfNode && typeof selfNode === 'object') list.push({ is_self: true, healthy: true, ...selfNode });
    for (const p of peers) {
      if (!p || typeof p !== 'object') continue;
      const pAddr = p.advertise_addr || p.addr || p.address || p.endpoint || '';
      const pId = p.node_id ?? p.id;
      const dup = list.some(x =>
        (pAddr && (x.advertise_addr || x.addr || x.address || x.endpoint) === pAddr) ||
        (pId != null && (x.node_id ?? x.id) === pId && pAddr === '')
      );
      if (!dup) list.push(p);
    }
    // Testnet and P2P nodes both advertise themselves first. A gateway proxies an upstream list.
    if (Array.isArray(data) && list.length && latestStatus?.mode !== 'stateless-rpc-gateway') list[0].is_self = true;
    const localOnly = list.length === 1 && list[0].is_self && latestStatus?.validators?.length;
    if (list.length > 0 && !localOnly) {
      renderPeers(list, list.length === 1 ? 'One node is connected.' : `${list.length} nodes are connected.`);
      return;
    }
  } catch (_) {
    // Fall back to the validators from GET /status.
  }
  const validators = latestStatus?.validators;
  if (Array.isArray(validators)) {
    renderPeers(validators.map(v => ({ label: 'Validator ' + v.id, addr: 'Inside this node', height: v.height, online: v.online })),
      `${validators.length} validators run inside this node. No other nodes are connected.`);
  } else {
    renderPeers([], latestStatus ? "This node didn't report any others." : '');
  }
}

/* Balances */

function renderPrivateBalance(id) {
  const open = unlockedPrivateCache?.account_id === id;
  setText('b-sh', open ? fmt(unlockedPrivateCache.shielded_balance) + ' vern' : 'Hidden');
  $('btn-unlock-bal').hidden = open;
}

function resetBalance() {
  selectionVersion++;
  balanceRequest++;
  unlockedPrivateCache = null;
  renderPrivateBalance(null);
  setText('b-exp', '');
}

function renderPublicBalance(id, b) {
  setText('b-exp', fmt(b.balance_vern ?? b.express_balance ?? b.balance) + ' vern');
  renderPrivateBalance(id);
}

async function loadBalance(resetPrivate = false) {
  if (resetPrivate) resetBalance();
  const request = ++balanceRequest;
  try {
    const id = readInteger('i-acct');
    const b = await api((balancesInLanes() ? '/lanes/account/' : '/balance/') + id);
    if (request === balanceRequest) renderPublicBalance(id, b);
  } catch (err) {
    if (request === balanceRequest) setText('b-exp', 'Not available');
  }
}

async function unlockPrivateBalance() {
  const selection = selectionVersion;
  updateButtons(true);
  try {
    const id = readInteger('i-acct');
    await ensureKeys(id);
    const auth = signOnce(AUTH_DOMAIN_BALANCE, id, 0, 0, 0);
    const res = await api('/balance/private', 'POST', { account_id: id, ...auth });
    if (selection !== selectionVersion) return;
    if (res.account_id !== id || res.shielded_balance == null) throw new Error('The node sent an invalid balance.');
    unlockedPrivateCache = { account_id: id, shielded_balance: res.shielded_balance };
    balanceRequest++;
    renderPublicBalance(id, res);
  } catch (err) {
    if (selection === selectionVersion) setOut(err.message, 'err');
  } finally {
    updateButtons(false);
  }
}

/* Payments */

async function act(run) {
  updateButtons(true);
  try {
    setOut(await run(), 'ok');
    unlockedPrivateCache = null;
    await Promise.all([refreshStatus(), refreshPeers(), loadBalance()]);
  } catch (err) {
    setOut(/^insufficient .*balance/.test(err.message)
      ? 'This account needs more coins to cover the amount and the fee. Get test coins first.' : err.message, 'err');
  } finally {
    updateButtons(false);
  }
}

function doFaucet() {
  return act(async () => {
    const id = readInteger('i-acct');
    const canSign = canUseSessionKeys();
    if (canSign) await ensureKeys(id);
    // A private transfer costs more than one gift covers, so claim three. P2P nodes hold public balances only.
    const gifts = canSign ? 3 : 1;
    let res;
    for (let i = 0; i < gifts; i++) {
      res = await api('/faucet', 'POST', { account_id: id, express: 100000, shielded: latestStatus?.node_id == null ? 500 : 0 });
    }
    return `Account ${id} now has ${fmt(res.express_balance ?? res.balance)} vern.`;
  });
}

function doExpress() {
  return act(async () => {
    const sender = readInteger('i-acct');
    const recipient = readInteger('e-to');
    const amount = readInteger('e-amt');
    if (sender === recipient) throw new Error('Pick a different account to send to.');
    await ensureKeys(sender);
    const auth = signOnce(AUTH_DOMAIN_EXPRESS, sender, recipient, amount, 0);
    const res = await api('/tx/express', 'POST', { sender, recipient, amount, ...auth });
    return `Sent ${fmt(amount)} vern to account ${recipient} in block ${fmt(res.block_height)}.`;
  });
}

function doShielded() {
  return act(async () => {
    const sender = readInteger('i-acct');
    const recipient = readInteger('e-to');
    const amount = readInteger('e-amt');
    if (sender === recipient) throw new Error('Pick a different account to send to.');
    if (amount > 65535) throw new Error('A private transfer can be at most 65,535 vern.');
    const size = latestStatus?.bucket_size ?? 16;
    const recipient_bucket = Math.floor(recipient / size);
    const recipient_slot = recipient % size;
    await ensureKeys(sender);
    const auth = signOnce(AUTH_DOMAIN_SHIELDED, sender, recipient_bucket, recipient_slot, amount);
    await api('/tx/shielded', 'POST', { sender, recipient_bucket, recipient_slot, amount, ...auth });
    return `Sent privately to account ${recipient}. The public record doesn't show the amount or who got it.`;
  });
}

/* Commands to copy */

function initQuickConnect() {
  const defaultSeed = 'seed.vernam.network:8080';
  const proto = window.location.protocol === 'https:' ? 'https:' : 'http:';
  const origin = window.location.origin && window.location.origin !== 'null'
    ? window.location.origin
    : (proto + '//' + defaultSeed);
  const tlsProto = 'https:';
  const bin = './target/release/vernam-rs';
  const node = proto === 'https:'
    ? '# Configure a local HTTP-to-TLS tunnel to this node first.\nexport VRNM_NODE="${VRNM_TUNNEL:?Set VRNM_TUNNEL to the local HTTP endpoint}"'
    : `export VRNM_NODE="${origin}"`;
  const local = proto === 'http:' && ['localhost', '127.0.0.1', '[::1]'].includes(window.location.hostname);
  const demo = local && latestStatus?.hardened_mode === false ? origin : 'http:' + '//127.0.0.1:8080';

  setText('cmd-pop-miner',
    `${node}\n${bin} miner --cores 1 --payout "\${VRNM_PAYOUT:?Set VRNM_PAYOUT to your wallet address}" --node "$VRNM_NODE"`);

  setText('cmd-install',
    `git clone ${tlsProto}//github.com/gpt4omni/vernam.git\n` +
    `cd vernam && cargo build --release --offline\n${node}\n` +
    `${bin} wallet status --node "$VRNM_NODE"`);

  const wallet = `${bin} wallet`;
  const pass = '--passphrase-file "${VRNM_PASS_FILE:?Set VRNM_PASS_FILE to your mode 0600 passphrase file}"';
  setText('cmd-wallet',
    `# Start a test node in another terminal first: ${bin} testnet\n` +
    `export VRNM_DEV="${demo}"\n` +
    `${wallet} create --name alice --node "$VRNM_DEV" ${pass} &&\n` +
    `for drip in 1 2 3; do\n  ${wallet} faucet --name alice --express 100000 --shielded 500 --node "$VRNM_DEV" ${pass} || break\ndone\n` +
    `${wallet} balance --name alice --node "$VRNM_DEV" ${pass}`);

  setText('cmd-shielded',
    `export VRNM_DEV="${demo}"\n` +
    `${wallet} create --name bob --node "$VRNM_DEV" ${pass} &&\n` +
    `${wallet} send-private --from alice --to bob --amount 25 --node "$VRNM_DEV" ${pass} &&\n` +
    `${wallet} balance --name bob --node "$VRNM_DEV" ${pass}`);

  setText('cmd-node',
    `# Join with the network's validator public keys and one of its nodes.\n` +
    `${bin} node --bind 0.0.0.0:8080 --advertise "\${VRNM_ADVERTISE:?Set public IP:port}" --seed "\${VRNM_SEED:?Set P2P host:port}" --data-dir ./node-data --validator-keys "\${VRNM_VALIDATOR_KEYS_FILE:?Set validator public key file}"\n` +
    `# Or mine as a validator (POST /pop/commit, then POST /pop/submit).\n# Open mining uses GET /mine/work and POST /mine/submit instead.\n${node}\n` +
    `${bin} miner --cores 1 --validator-keystore "\${VRNM_KEYSTORE:?Set validator keystore path}" --node "$VRNM_NODE"`);
}

async function copySnippet(id, btn) {
  const pre = $(id);
  let label = 'Copied';
  try {
    // Browsers only offer the clipboard on HTTPS and localhost.
    await navigator.clipboard.writeText(pre.textContent);
  } catch (_) {
    getSelection().selectAllChildren(pre);
    label = document.execCommand('copy') ? 'Copied' : 'Selected';
  }
  btn.textContent = label;
  setTimeout(() => { btn.textContent = 'Copy'; }, 1600);
}

async function tick() {
  await refreshStatus();
  await Promise.all([refreshPeers(), loadBalance()]);
}

function bindExplorerEvents() {
  $('btn-clear-keys').addEventListener('click', clearSessionAuthKeys);
  $('btn-faucet').addEventListener('click', doFaucet);
  $('btn-express').addEventListener('click', doExpress);
  $('btn-shielded').addEventListener('click', doShielded);
  $('btn-unlock-bal').addEventListener('click', unlockPrivateBalance);
  $('i-acct').addEventListener('input', () => { setOut(''); loadBalance(true); });
  document.querySelectorAll('.copy-btn').forEach(btn => {
    btn.addEventListener('click', () => copySnippet(btn.dataset.copyTarget, btn));
  });
}
