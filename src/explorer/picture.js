/* The moving pictures. The first one is encrypted again with each new block, and
   stays encrypted while the node can't be reached. */
(function () {
  'use strict';

  var $ = function (q) { return document.querySelector(q); };
  var title = $('h1'), about = $('.about'), brand = $('.brand'), toggle = $('#motion');
  var still = matchMedia('(prefers-reduced-motion: reduce)');
  var paused = still.matches, frame = 0, last = 0, stages = [];
  var live = false, block = null, speed = 0;

  // One canvas of square grain cells that fills its parent.
  function stage(canvas, setup, paint) {
    var ctx = canvas.getContext('2d', { alpha: false }), img, px;
    var st = { s: { t: 0 }, seen: false, w: 0, h: 0, cell: 2 };
    st.size = function () {
      var dpr = window.devicePixelRatio || 1, w = document.documentElement.clientWidth, h = canvas.parentNode.clientHeight;
      // Whole device pixels per cell, so the grain stays even on every screen.
      var base = w < 600 ? 1.5 : Math.max(2, Math.round(Math.max(w, window.innerHeight) / 1000));
      var cell = Math.max(1, Math.round(base * dpr)) / dpr, s = st.s;
      st.w = w; st.h = h; st.cell = cell;
      s.cols = Math.ceil(w / cell); s.rows = Math.ceil(h / cell);
      canvas.width = s.cols; canvas.height = s.rows;
      canvas.style.width = s.cols * cell + 'px';
      canvas.style.height = s.rows * cell + 'px';
      img = ctx.createImageData(s.cols, s.rows);
      px = new Uint32Array(img.data.buffer);
      setup(w, h, cell);
      if (st.seen) st.draw();
    };
    st.draw = function () { paint(px, st.s); ctx.putImageData(img, 0, 0); };
    st.changed = function () {
      return document.documentElement.clientWidth !== st.w || Math.abs(canvas.parentNode.clientHeight - st.h) > 1;
    };
    new IntersectionObserver(function (e) {
      var now = e[e.length - 1].isIntersecting;
      if (now && !st.seen) { st.seen = true; st.draw(); }
      st.seen = now;
    }, { rootMargin: '80px' }).observe(canvas.parentNode);
    stages.push(st);
    return st;
  }

  /* Two spheres, XOR, and static */

  var art = $('#art'), bits, hot = 0, padAge = 1, prev = null;
  var hero = stage(art, function (w, h, cell) {
    bits = new Uint8Array(s.cols * s.rows);
    s.heat = new Float32Array(s.cols * s.rows);
    place(w, h, cell);
  }, function (px) { VernamArt.paint(px, bits, s); });
  var s = hero.s;
  s.load = 0; s.pad = new Uint8Array(65536);
  hero.step = function (dt) {
    s.load = live ? s.load + dt : 0;
    padAge += dt;
    cool(dt);
    if (padAge > 0.09 && (s.load < 4 || hot > 0)) newPad();
  };

  function newPad() { crypto.getRandomValues(s.pad); padAge = 0; }

  // Give the large sphere the best free spot: as big as fits, close to the centre.
  function place(w, h, cell) {
    var up = window.scrollY, best = -Infinity, R, cx, cy;
    var boxes = [title, about, brand, toggle, $('header nav')].map(function (el) {
      var r = el.getBoundingClientRect();
      return { x0: r.left, x1: r.right, y0: r.top + up, y1: r.bottom + up };
    }).filter(function (b) { return b.x1 > b.x0; }); // the menu is hidden on phones
    function room(x, y) {
      return Math.min.apply(null, boxes.map(function (b, i) {
        return Math.hypot(Math.max(b.x0 - x, 0, x - b.x1), Math.max(b.y0 - y, 0, y - b.y1)) - (i < 2 ? 28 : 12);
      }));
    }
    for (var i = 0; i <= 24; i++) for (var j = 0; j <= 40; j++) {
      var x = w * (0.26 + 0.01 * i), y = h * (0.1 + 0.015 * j);
      var r = Math.min(room(x, y), y - 16, h * 0.4, w * 0.44);
      var score = r - Math.abs(x - w / 2) * 0.6 - Math.abs(y - h * 0.42) * 0.15;
      if (score > best) { best = score; R = r; cx = x; cy = y; }
    }
    R = Math.max(R, 48);
    s.R = R / cell; s.cx = cx / cell; s.cy = cy / cell;
    s.text = boxes.map(function (b) {
      return { x0: b.x0 / cell, x1: b.x1 / cell, y0: b.y0 / cell, y1: b.y1 / cell };
    });
  }

  function cool(dt) {
    if (hot <= 0) return;
    hot -= dt;
    var h = s.heat, f = Math.exp(-dt * 1.9), i;
    if (hot <= 0) { h.fill(0); return; }
    for (i = 0; i < h.length; i++) h[i] *= f;
  }

  function brush(x, y) {
    var r = s.R * 0.3, x0 = Math.max(0, x - r | 0), x1 = Math.min(s.cols - 1, x + r | 0);
    var y0 = Math.max(0, y - r | 0), y1 = Math.min(s.rows - 1, y + r | 0);
    for (var j = y0; j <= y1; j++) for (var i = x0; i <= x1; i++) {
      var d = 1 - ((i - x) * (i - x) + (j - y) * (j - y)) / (r * r);
      if (d > 0) { var k = j * s.cols + i, v = Math.min(1, d * 1.7); if (v > s.heat[k]) s.heat[k] = v; }
    }
    hot = 3.5;
  }

  addEventListener('pointermove', function (e) {
    if (paused || !hero.seen) return;
    var x = e.pageX / hero.cell, y = e.pageY / hero.cell;
    if (prev) {
      var n = Math.min(24, Math.ceil(Math.hypot(x - prev.x, y - prev.y) / (s.R * 0.12)));
      for (var i = 1; i < n; i++) brush(prev.x + (x - prev.x) * i / n, prev.y + (y - prev.y) * i / n);
    }
    brush(x, y);
    prev = { x: x, y: y };
  }, { passive: true });
  document.addEventListener('pointerleave', function () { prev = null; });
  addEventListener('pointerup', function (e) { if (e.pointerType !== 'mouse') prev = null; });

  /* A sphere at speed. It moves faster while payments are coming in. */

  var comet = stage($('#comet'), function (w, h, cell) {
    var c = comet.s;
    c.R = Math.min(h * 0.43, w * 0.27) / cell; c.cx = w * 0.7 / cell; c.cy = h * 0.5 / cell;
  }, VernamArt.comet);
  comet.s.t = 3;
  // step() runs after the shared clock has already moved on by dt.
  comet.step = function (dt) { comet.s.t += dt * (Math.min(1.5, Math.log10(1 + speed) / 2) - 0.6); };

  /* News from the node */

  function settle() {
    s.load = live ? Infinity : 0;
    s.heat.fill(0); hot = 0;
    if (hero.seen) hero.draw();
  }

  window.vernamPicture = {
    live: function (now) {
      if (now === live) return;
      live = now;
      if (paused) settle(); else newPad();
    },
    block: function (height, tps) {
      speed = tps;
      // When blocks come quickly, let the picture clear before the next one.
      if (block !== null && height !== block && s.load > 2.5 && !paused) { newPad(); s.load = 0; }
      block = height;
    }
  };

  /* Running */

  function tick(now) {
    var dt = Math.min(0.3, (now - last) / 1000 || 0);
    last = now;
    stages.forEach(function (st) {
      if (!st.seen) return;
      st.s.t += dt;
      if (st.step) st.step(dt);
      st.draw();
    });
    frame = requestAnimationFrame(tick);
  }

  function run() {
    cancelAnimationFrame(frame);
    toggle.textContent = paused ? 'Play motion' : 'Pause motion';
    if (paused) settle();
    else { last = performance.now(); frame = requestAnimationFrame(tick); }
  }

  function sizeAll() { stages.forEach(function (st) { st.size(); }); }

  toggle.addEventListener('click', function () { paused = !paused; run(); });
  still.addEventListener('change', function (e) { paused = e.matches; run(); });
  addEventListener('resize', function () {
    if (stages.some(function (st) { return st.changed(); })) sizeAll();
  });

  toggle.hidden = false;
  newPad();
  sizeAll();
  run();

  // The node's security headers block font files, so the font comes in as bytes. License: src/explorer/JOST-OFL.txt
  var bytes = Uint8Array.from(atob(JOST), function (c) { return c.charCodeAt(0); });
  new FontFace('Jost', bytes.buffer, { weight: '300 600' }).load().then(function (face) {
    document.fonts.add(face);
    sizeAll(); // the art is placed around the text
  }).catch(function () {});
  // The title also changes width when the block number arrives.
  new ResizeObserver(function () { if (hero.w) place(hero.w, hero.h, hero.cell); }).observe(title);
})();

// Start on a random account, so visitors don't all claim the same one.
$('i-acct').value = 3 + Math.floor(Math.random() * 60);
bindExplorerEvents();
initQuickConnect();
updateSessionKeySummary();
tick();
setInterval(tick, POLL_MS);
