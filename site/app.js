"use strict";
// Reconstruction Fleet: canvas map of the ledger (snapshot from main) + live overlay (relay SSE).
// The page is a view. Truth is the ledger on main, checked by CI.

const params = new URLSearchParams(location.search);
const RELAY = params.get("relay") || "https://recon.knownhosts.org";
const REPO = "debe/recon_conjecture";
const LOADED_AT = Date.now();
const STATUSES = ["proposed", "frozen", "reduced", "checked", "refuted", "withdrawn"];

const S = {
  programs: [], steps: new Map(), leases: new Map(), pending: new Map(), agents: new Map(), stopped: new Set(), fidelity: new Map(),
  seen: new Map(), ci: [], graveyard: [], ticker: [], fx: [], lastSeq: 0, snapshotAt: 0,
  live: false, ledgerEvents: [],
  snapLeases: null,   // leases on origin when the snapshot was built; null until it loads
};

// A lease event older than the snapshot, for a step the snapshot shows unleased, was released
// since (or never backed by a ref): the relay replays history, the snapshot read the refs.
function staleLease(sid, t) {
  return S.snapLeases !== null && t < S.snapshotAt && !(sid in S.snapLeases);
}

// A live status change shows until main catches up with it; an older event replayed for a
// step that main has since moved past is history, not news.
const RANK = { proposed: 0, frozen: 1, reduced: 2, checked: 3, refuted: 3, withdrawn: 3 };
function ahead(live, main) { return !!live && (RANK[live] ?? -1) > (RANK[main] ?? -1); }
let L = { nodes: new Map(), regions: [], w: 600, h: 400, graveY: 0 };
const view = { x: 24, y: 24, k: 1, fitted: false };
const canvas = document.getElementById("map");
const ctx = canvas.getContext("2d");
const $ = id => document.getElementById(id);
const cssVar = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
const color = s => cssVar("--" + (STATUSES.includes(s) ? s : "proposed"));
const who = actor => (actor || "?").split("/")[0];

// ------------------------------------------------------------------ layout
// A left-to-right tree: one row per visible leaf, one column per depth. Programs are the
// first column. Each step is labelled by its own slug (the part after the last "__"); the
// full id is in the tooltip and the drawer. Branches whose every step is closed fold into one
// node with a count, so the open frontier stays in view. A heat halo shows where the work went.

const NR = 6, ROW = 26, COL = 196, PAD = 22, PGAP = 14, LABEL = 26;
const CLOSED = new Set(["checked", "refuted", "withdrawn"]);
const METRICS = { steps: "steps", notes: "paper notes (KB)", lean: "Lean lines", activity: "ledger events" };
const store = {
  get(k, d) { try { return localStorage.getItem(k) ?? d; } catch (_) { return d; } },
  set(k, v) { try { localStorage.setItem(k, v); } catch (_) { /* private mode */ } },
};
let metric = METRICS[store.get("recon.metric", "steps")] ? store.get("recon.metric", "steps") : "steps";
let mode = store.get("recon.view", "flow") === "tree" ? "tree" : "flow";   // flow: branch thickness = weight
const collapsed = new Set();
let onlyOpen = false;   // show only the paths that lead to open (frozen) steps
const shown = id => (onlyOpen && !id.startsWith("prog:") ? kids(id).filter(c => statusOf(c) === "frozen" || openCount(c) > 0) : kids(id));
let collapseInit = false;

const tail = id => id.startsWith("prog:") ? id.slice(5) : id.split("__").pop();
function kids(id) {
  if (id.startsWith("prog:")) {
    const p = id.slice(5);
    return [...S.steps.values()].filter(s => s.program === p && (!s.parent || !S.steps.has(s.parent)))
      .map(s => s.id).sort();
  }
  const s = S.steps.get(id);
  if (!s) return [];
  const set = new Set(s.children || []);
  (s.reductions || []).forEach(r => r.children.forEach(c => set.add(c)));
  return [...set].filter(c => S.steps.has(c)).sort();
}
const statusOf = id => id.startsWith("prog:") ? null : (S.steps.get(id) || {}).status;
const own = id => id.startsWith("prog:") || id === "root" ? 0
  : metric === "steps" ? 1 : (((S.steps.get(id) || {}).weight || {})[metric] || 0);
function subtree(id, f) { return kids(id).reduce((a, c) => a + subtree(c, f), f(id)); }
function allClosed(id) { return kids(id).every(c => CLOSED.has(statusOf(c)) && allClosed(c)); }
const openCount = id => subtree(id, x => (statusOf(x) === "frozen" ? 1 : 0));
const stepCount = id => subtree(id, x => (x.startsWith("prog:") ? 0 : 1)) - (id.startsWith("prog:") ? 0 : 1);

function computeLayout() {
  if (mode === "flow") return computeFlow();
  const nodes = new Map(), regions = [];
  const progs = S.programs.length ? S.programs
    : [...new Set([...S.steps.values()].map(s => s.program))].map(id => ({ id, title: id }));
  if (!collapseInit && S.steps.size) {   // fold finished branches once; the user's toggles win after that
    collapseInit = true;
    const fold = id => {
      const k = kids(id);
      if (k.length && allClosed(id) && (id.startsWith("prog:") || CLOSED.has(statusOf(id)))) collapsed.add(id);
      else k.forEach(fold);
    };
    progs.forEach(p => fold("prog:" + p.id));
  }
  let row = 0, maxD = 0;
  const colW = [];   // each column is as wide as its longest label needs
  const ext = new Map();   // how far right each node's label and chips reach
  ctx.font = `600 12px ${cssVar("--font")}`;
  const place = (id, d) => {
    maxD = Math.max(maxD, d);
    const k = collapsed.has(id) ? [] : (id.startsWith("prog:") && onlyOpen ? kids(id).filter(c => statusOf(c) === "frozen" || openCount(c) > 0) : shown(id));
    let y;
    if (id.startsWith("prog:")) {   // a program is the header row of its band; its roots start in column 0
      y = PAD + (row++) * ROW + ROW / 2;
      k.forEach(c => place(c, 0));
      nodes.set(id, { x: 0, y, d: -1, hasKids: kids(id).length > 0, open: false });
      return y;
    }
    if (!k.length) y = PAD + (row++) * ROW + ROW / 2;
    else { const ys = k.map(c => place(c, d + 1)); y = (ys[0] + ys[ys.length - 1]) / 2; }
    nodes.set(id, { x: 0, y, d, hasKids: kids(id).length > 0, open: k.length > 0, hidden: collapsed.has(id) ? 0 : kids(id).length - k.length });
    // a column is as wide as its widest label plus chips, so nothing crosses the next column's bus
    const hidden = collapsed.has(id) ? 0 : kids(id).length - k.length;
    let lw = ctx.measureText(clip(tail(id), LABEL)).width;
    if (collapsed.has(id)) lw += 70;
    if (hidden) lw += 66;
    colW[d] = Math.max(colW[d] || 0, lw + NR + 46);
    const lease = S.leases.get(id);
    ext.set(id, lw + NR + 14 + (lease && Date.parse(lease.expires) > Date.now() ? 190 : 0));
    return y;
  };
  for (const p of progs) {
    const top = PAD + row * ROW;
    place("prog:" + p.id, 0);
    regions.push({ p, y: top - 4, h: PAD + row * ROW - top + 8 });
    row += PGAP / ROW;
  }
  const xs = [PAD + 20];
  for (let d = 1; d <= maxD; d++) xs[d] = xs[d - 1] + Math.max(90, colW[d - 1] || 90);
  for (const n of nodes.values()) n.x = n.d < 0 ? PAD + 20 : xs[n.d];
  let w = 640;
  for (const [id, n] of nodes) w = Math.max(w, n.x + (ext.get(id) || 360) + 12);
  regions.forEach(r => (r.w = w));
  let hmax = 1;
  for (const id of nodes.keys()) if (!id.startsWith("prog:")) hmax = Math.max(hmax, collapsed.has(id) ? subtree(id, own) : own(id));
  L = { nodes, regions, w, h: PAD + row * ROW + PAD, hmax };
  if (!view.fitted) fit();
}

// ------------------------------------------------------------------ flow view
// One trunk, from the conjecture down through programs and reductions. Every branch is as
// thick as the weight it carries (steps, paper notes, Lean lines or ledger activity), so the
// heavy parts of the work read at a glance. Siblings split off their parent's bottom edge
// side by side, in proportion, like a Sankey diagram; colour runs from the parent's status to
// the child's. Horizontal room is shared out by weight and by leaf count, so thin twigs keep
// enough space for their labels.

const F = { TOP: 70, DY: 112, KH: 10, TW: 2300, TRUNK: 230, ALPHA: 0.55 };

function flowKids(id) {
  if (id === "root") {
    const progs = S.programs.length ? S.programs.map(p => p.id)
      : [...new Set([...S.steps.values()].map(s => s.program))];
    return progs.map(p => "prog:" + p).filter(p => kids(p).length);
  }
  return id.startsWith("prog:") && onlyOpen ? kids(id).filter(c => statusOf(c) === "frozen" || openCount(c) > 0) : shown(id);
}

function computeFlow() {
  const W = new Map(), LC = new Map();
  let total = 0;
  for (const s of S.steps.values()) total += own(s.id);
  const floor = metric === "steps" ? 0 : Math.max(1, total * 0.006);   // a zero-weight step still shows as a twig
  const weigh = id => {
    const k = flowKids(id);
    const ws = k.map(weigh);
    const w = (id === "root" || id.startsWith("prog:") ? 0 : own(id) + floor) + ws.reduce((a, b) => a + b, 0);
    W.set(id, w); LC.set(id, k.length ? k.reduce((a, c) => a + LC.get(c), 0) : 1);
    return w;
  };
  weigh("root");
  const wr = W.get("root") || 1, lr = LC.get("root") || 1;
  const terr = id => F.TW * ((1 - F.ALPHA) * W.get(id) / wr + F.ALPHA * LC.get(id) / lr);
  const scale = F.TRUNK / wr;
  const nodes = new Map();
  let maxD = 0;
  const place = (id, x0, d) => {
    maxD = Math.max(maxD, d);
    const k = flowKids(id);
    const w = Math.max(1.6, W.get(id) * scale);
    nodes.set(id, { x: x0 + terr(id) / 2, y: F.TOP + d * F.DY, w, d, kids: k, leaf: !k.length, weight: W.get(id) });
    let x = x0;
    for (const c of k) { place(c, x, d + 1); x += terr(c); }
  };
  place("root", 0, 0);
  // slice each node's bottom edge among its children, in order, by weight
  for (const n of nodes.values()) {
    let x = n.x - n.w / 2;
    n.slices = n.kids.map(c => { const cw = nodes.get(c).w; const sl = [x, x + cw]; x += cw; return sl; });
    const used = x - (n.x - n.w / 2);   // centre the children's slices when the node keeps some weight itself
    const shift = (n.w - used) / 2;
    n.slices.forEach(sl => { sl[0] += shift; sl[1] += shift; });
  }
  L = { nodes, regions: [], w: F.TW, h: F.TOP + maxD * F.DY + 190, hmax: 1, flow: true };
  if (!view.fitted) fit();
}

const flowColor = id => (id === "root" || id.startsWith("prog:")) ? cssVar("--trunk") : color(statusOf(id));

function ribbon(a0, a1, ya, b0, b1, yb, ca, cb) {
  const ym = (ya + yb) / 2;
  const g = ctx.createLinearGradient(0, ya, 0, yb);
  g.addColorStop(0, ca); g.addColorStop(1, cb);
  ctx.fillStyle = g;
  ctx.beginPath();
  ctx.moveTo(a0, ya); ctx.bezierCurveTo(a0, ym, b0, ym, b0, yb);
  ctx.lineTo(b1, yb); ctx.bezierCurveTo(b1, ym, a1, ym, a1, ya);
  ctx.closePath(); ctx.fill();
}

function drawFlow(t, now, ink, muted, font) {
  const N = L.nodes;
  // branches
  for (const [id, n] of N) {
    n.kids.forEach((c, i) => {
      const b = N.get(c);
      const [a0, a1] = n.slices[i];
      ctx.globalAlpha = hover && hover !== id && hover !== c ? 0.9 : 1;
      ribbon(a0, a1, n.y + F.KH / 2, b.x - b.w / 2, b.x + b.w / 2, b.y - F.KH / 2, flowColor(id), flowColor(c));
    });
  }
  ctx.globalAlpha = 1;
  // knots, labels, overlays
  for (const [id, n] of N) {
    const isStep = id !== "root" && !id.startsWith("prog:");
    const s = isStep ? S.steps.get(id) : null;
    const st = s ? s.status : null;
    ctx.fillStyle = flowColor(id);
    roundRect(n.x - n.w / 2, n.y - F.KH / 2 - 0.5, n.w, F.KH + 1, Math.min(5, n.w / 2)); ctx.fill();
    if (st === "frozen") {   // open work: a ring that breathes
      const r = 7 + n.w / 2 + 1.5 * Math.sin(t / 380);
      ctx.strokeStyle = color("frozen"); ctx.lineWidth = 2.5;
      ctx.beginPath(); ctx.ellipse(n.x, n.y, r, 9 + 1.5 * Math.sin(t / 380), 0, 0, 2 * Math.PI); ctx.stroke();
    }
    const pend = S.pending.get(id);
    if (isStep && ahead(pend, st)) {
      ctx.strokeStyle = color(pend); ctx.lineWidth = 2; ctx.setLineDash([3, 3]);
      ctx.beginPath(); ctx.ellipse(n.x, n.y, n.w / 2 + 10, 12, 0, 0, 2 * Math.PI); ctx.stroke(); ctx.setLineDash([]);
    }
    // label: inside a thick branch, beside a thin one, hanging below a leaf
    const name = id === "root" ? "Kelly–Ulam conjecture" : tail(id);
    const hot = hover === id;
    if (id === "root") {   // the crown: dark title above the trunk
      ctx.font = `700 20px ${font}`; ctx.textAlign = "center"; ctx.fillStyle = ink;
      ctx.fillText(name, n.x, n.y - F.KH / 2 - 14); ctx.textAlign = "left";
    } else if (n.w >= 46 && !n.leaf) {   // thick branch: white text inside the ribbon, just below the knot
      const fs = Math.max(11, Math.min(20, n.w / 9));
      let txt = name;
      ctx.font = `700 ${fs}px ${font}`;
      while (txt.length > 4 && ctx.measureText(txt).width > n.w - 10) txt = txt.slice(0, -2);
      if (txt !== name) txt = txt.slice(0, -1) + "…";
      ctx.textAlign = "center"; ctx.fillStyle = "#fff";
      ctx.shadowColor = "rgba(0,0,0,0.35)"; ctx.shadowBlur = 3;
      ctx.fillText(txt, n.x, n.y + F.KH / 2 + fs + 3);
      ctx.shadowBlur = 0; ctx.textAlign = "left";
    } else if (n.leaf) {
      ctx.save(); ctx.translate(n.x + 3.5, n.y + F.KH / 2 + 6); ctx.rotate(Math.PI / 2);
      ctx.fillStyle = st === "frozen" || hot ? ink : cssVar("--ink-soft");
      ctx.font = `${st === "frozen" || hot ? 700 : 500} 11px ${font}`;
      ctx.fillText(clip(name, LABEL), 0, 0); ctx.restore();
    } else {
      ctx.fillStyle = hot || st === "frozen" ? ink : cssVar("--ink-soft");
      ctx.font = `${hot || st === "frozen" ? 700 : 600} 11px ${font}`;
      ctx.fillText(clip(name, LABEL), n.x + n.w / 2 + 6, n.y - 3);
    }
    if (hot && isStep) {
      const w = n.weight;
      ctx.fillStyle = muted; ctx.font = `11px ${font}`;
      ctx.fillText(`${Math.round(w)} ${METRICS[metric]} in this branch`, n.x + n.w / 2 + 6, n.y + 12);
    }
    // agents: breathing dots just above the knot
    if (isStep) {
      const crew = agentsOn(id);
      crew.forEach((a, i) => {
        const ax = n.x - (crew.length - 1) * 5 + i * 10, ay = n.y - F.KH / 2 - 8;
        ctx.fillStyle = roleColor(a.role); ctx.strokeStyle = cssVar("--surface"); ctx.lineWidth = 1;
        ctx.beginPath(); ctx.arc(ax, ay, 3 + 0.6 * Math.sin(t / 420 + i * 1.7), 0, 2 * Math.PI); ctx.fill(); ctx.stroke();
      });
      const lease = S.leases.get(id);
      if (lease && Date.parse(lease.expires) > now) {
        const txt = clip(`${who(lease.holder)}${lease.note ? " · " + lease.note : ""}`, 34);
        ctx.font = `600 10.5px ${font}`;
        const w = ctx.measureText(txt).width + 12, lx = n.x + n.w / 2 + 12, ly = n.y - 20;
        ctx.fillStyle = cssVar("--lease"); roundRect(lx, ly, w, 16, 8); ctx.fill();
        ctx.fillStyle = "#1d1f24"; ctx.fillText(txt, lx + 6, ly + 11.5);
      }
    }
  }
}

function flowHit(wx, wy) {
  let best = null, bd = 1e9;
  for (const [id, n] of L.nodes) {
    if (id === "root") continue;
    const dx = Math.max(0, Math.abs(wx - n.x) - n.w / 2), dy = Math.abs(wy - n.y);
    let d = dx + dy;
    if (n.leaf && wx > n.x - 6 && wx < n.x + 12 && wy > n.y && wy < n.y + 170) d = Math.min(d, Math.abs(wx - n.x) * 0.5);
    if (d < bd) { bd = d; best = id; }
  }
  if (bd > 14) return null;
  return { id: best, chevron: false };
}

function fit(whole) {
  const cw = canvas.clientWidth || 800, ch = canvas.clientHeight || 600;
  const top = ($("mapbar").offsetHeight || 36) + 18;
  const kw = (cw - 24) / L.w, kh = (ch - top - 28) / L.h;
  if (L.flow) { view.k = Math.min(1.2, Math.max(0.25, Math.min(kw, kh))); view.x = (cw - L.w * view.k) / 2; view.y = top - 30 * view.k; view.fitted = true; return; }
  // the fit button shows everything; the automatic fit keeps text readable (pan for the rest)
  view.k = Math.min(1.25, Math.max(whole ? 0.35 : 0.62, Math.min(kw, kh)));
  view.x = 8; view.y = top; view.fitted = true;   // below the legend and toolbar
}

// ------------------------------------------------------------------ drawing

function roundRect(x, y, w, h, r) {
  ctx.beginPath();
  ctx.moveTo(x + r, y); ctx.arcTo(x + w, y, x + w, y + h, r); ctx.arcTo(x + w, y + h, x, y + h, r);
  ctx.arcTo(x, y + h, x, y, r); ctx.arcTo(x, y, x + w, y, r); ctx.closePath();
}
function clip(text, max) { return text.length > max ? text.slice(0, max - 1) + "…" : text; }

function draw() {
  const dpr = window.devicePixelRatio || 1;
  const cw = canvas.clientWidth, ch = canvas.clientHeight;
  if (canvas.width !== Math.round(cw * dpr) || canvas.height !== Math.round(ch * dpr)) {
    canvas.width = Math.round(cw * dpr); canvas.height = Math.round(ch * dpr);
  }
  ctx.setTransform(1, 0, 0, 1, 0, 0);
  ctx.clearRect(0, 0, canvas.width, canvas.height);
  ctx.setTransform(dpr * view.k, 0, 0, dpr * view.k, dpr * view.x, dpr * view.y);
  const now = Date.now(), t = performance.now();
  const ink = cssVar("--ink"), muted = cssVar("--muted"), line = cssVar("--line");
  const font = cssVar("--font");

  if (mode === "flow") drawFlow(t, now, ink, muted, font);
  else {
  // program bands
  for (const r of L.regions) {
    ctx.fillStyle = cssVar("--region");
    roundRect(2, r.y, r.w - 4, r.h, 10); ctx.fill();
  }

  // elbow edges, coloured by the parent's status; a dead reduction is dashed
  ctx.lineWidth = 1.25;
  for (const [id, a] of L.nodes) {
    if (collapsed.has(id) || id.startsWith("prog:")) continue;
    const s = S.steps.get(id);
    const dead = new Set();
    (s && s.reductions || []).forEach(r => r.status === "dead" && r.children.forEach(c => dead.add(c)));
    for (const c of kids(id)) {
      const b = L.nodes.get(c);
      if (!b) continue;
      const mx = b.x - 30, end = b.x - (b.hasKids ? 19 : NR + 3);
      ctx.strokeStyle = s ? (dead.has(c) ? line : color(s.status)) : line;
      ctx.globalAlpha = s ? 0.75 : 0.9;
      ctx.setLineDash(dead.has(c) ? [4, 4] : []);
      ctx.beginPath(); ctx.moveTo(a.x + NR, a.y); ctx.lineTo(mx - 6, a.y);
      ctx.quadraticCurveTo(mx, a.y, mx, a.y + Math.sign(b.y - a.y) * Math.min(6, Math.abs(b.y - a.y)));
      ctx.lineTo(mx, b.y - Math.sign(b.y - a.y) * Math.min(6, Math.abs(b.y - a.y)));
      ctx.quadraticCurveTo(mx, b.y, mx + 6, b.y); ctx.lineTo(end, b.y); ctx.stroke();
    }
  }
  ctx.setLineDash([]); ctx.globalAlpha = 1;

  // heat halos underneath the nodes: own weight, or the whole folded branch for a folded node
  if (metric !== "steps") {
    const heat = cssVar("--heat");
    for (const [id, p] of L.nodes) {
      if (id.startsWith("prog:")) continue;
      const w = collapsed.has(id) ? subtree(id, own) : own(id);
      if (!w) continue;
      const rr = NR + 2 + 20 * Math.sqrt(w / L.hmax);
      const g = ctx.createRadialGradient(p.x, p.y, NR, p.x, p.y, rr);
      g.addColorStop(0, heat); g.addColorStop(1, "transparent");
      ctx.globalAlpha = 0.55; ctx.fillStyle = g;
      ctx.beginPath(); ctx.arc(p.x, p.y, rr, 0, 2 * Math.PI); ctx.fill();
    }
    ctx.globalAlpha = 1;
  }

  for (const [id, p] of L.nodes) {
    const isProg = id.startsWith("prog:");
    const s = isProg ? null : S.steps.get(id);
    const fold = collapsed.has(id);
    // chevron for nodes with children
    if (p.hasKids) {
      ctx.fillStyle = muted; ctx.beginPath();
      if (fold) { ctx.moveTo(p.x - 16, p.y - 4); ctx.lineTo(p.x - 11, p.y); ctx.lineTo(p.x - 16, p.y + 4); }
      else { ctx.moveTo(p.x - 17, p.y - 2.5); ctx.lineTo(p.x - 9, p.y - 2.5); ctx.lineTo(p.x - 13, p.y + 2.5); }
      ctx.fill();
    }
    let lx = p.x + NR + 7;
    const ly = p.open ? p.y - 6 : p.y + 4;   // an expanded node's label rides above its outgoing edge
    if (isProg) {
      const prog = (L.regions.find(r => "prog:" + r.p.id === id) || {}).p || {};
      const n = stepCount(id), open = openCount(id);
      const done = subtree(id, x => (CLOSED.has(statusOf(x)) ? 1 : 0));
      lx = p.x - 4;
      ctx.fillStyle = ink; ctx.font = `700 13px ${font}`; ctx.fillText(prog.id || tail(id), lx, ly);
      lx += ctx.measureText(prog.id || tail(id)).width + 8;
      ctx.fillStyle = muted; ctx.font = `12px ${font}`;
      const txt = `${clip(prog.title || "", 48)} · ` + (n ? `${done}/${n} closed` : "no steps yet");
      ctx.fillText(txt, lx, ly); lx += ctx.measureText(txt).width + 8;
      if (open) {
        const o = `${open} open`; ctx.font = `600 10.5px ${font}`;
        const w = ctx.measureText(o).width + 10;
        ctx.fillStyle = color("frozen"); roundRect(lx, ly - 12, w, 16, 8); ctx.fill();
        ctx.fillStyle = "#fff"; ctx.fillText(o, lx + 5, ly - 0.5);
      }
      continue;
    }
    const pend = S.pending.get(id);
    const st = s.status;
    if (st === "frozen") {   // the open frontier: ring it
      ctx.strokeStyle = color("frozen"); ctx.lineWidth = 2;
      ctx.beginPath(); ctx.arc(p.x, p.y, NR + 3.5, 0, 2 * Math.PI); ctx.stroke();
    }
    ctx.fillStyle = color(st);
    ctx.beginPath(); ctx.arc(p.x, p.y, NR, 0, 2 * Math.PI); ctx.fill();
    if (ahead(pend, st)) {
      ctx.strokeStyle = color(pend); ctx.lineWidth = 2; ctx.setLineDash([3, 3]);
      const a0 = (t / 900) % (2 * Math.PI);
      ctx.beginPath(); ctx.arc(p.x, p.y, NR + 6, a0, a0 + 2 * Math.PI); ctx.stroke(); ctx.setLineDash([]);
    }
    const hot = hover === id;
    ctx.fillStyle = st === "frozen" || hot ? ink : cssVar("--ink-soft");
    ctx.font = `${st === "frozen" ? 700 : 500} 12px ${font}`;
    const label = clip(tail(id), LABEL) + (ahead(pend, st) ? ` · ${pend}, unmerged` : "");
    ctx.fillText(label, lx, ly);
    lx += ctx.measureText(label).width + 6;
    if (fold) {   // folded branch: how much is inside
      const n = stepCount(id), open = openCount(id);
      const txt = open ? `+${n} · ${open} open` : `+${n} ✓`;
      ctx.font = `600 10.5px ${font}`;
      const w = ctx.measureText(txt).width + 10;
      ctx.fillStyle = open ? color("frozen") : cssVar("--chip");
      roundRect(lx, ly - 12, w, 16, 8); ctx.fill();
      ctx.fillStyle = open ? "#fff" : muted; ctx.fillText(txt, lx + 5, ly - 0.5);
      lx += w + 6;
    }
    if (p.hidden > 0) {   // closed children hidden by the open-work filter
      const txt = `+${p.hidden} closed`;
      ctx.font = `600 10.5px ${font}`;
      const w = ctx.measureText(txt).width + 10;
      ctx.fillStyle = cssVar("--chip"); roundRect(lx, ly - 12, w, 16, 8); ctx.fill();
      ctx.fillStyle = muted; ctx.fillText(txt, lx + 5, ly - 0.5);
      lx += w + 6;
    }
    if (metric !== "steps" && hot) {
      const w = fold ? subtree(id, own) : own(id);
      ctx.fillStyle = muted; ctx.font = `11px ${font}`;
      const txt = `${w} ${METRICS[metric]}`; ctx.fillText(txt, lx, ly); lx += ctx.measureText(txt).width + 6;
    }

    // agents on this step: small breathing dots on an arc above the node
    const crew = agentsOn(id);
    const spread = Math.min(Math.PI * 0.9, crew.length * 0.5);
    crew.forEach((a, i) => {
      const ang = -Math.PI / 2 + (crew.length > 1 ? -spread / 2 + spread * i / (crew.length - 1) : 0);
      const ax = p.x + Math.cos(ang) * (NR + 7), ay = p.y + Math.sin(ang) * (NR + 7);
      const r = 2.8 + 0.6 * Math.sin(t / 420 + i * 1.7);
      ctx.fillStyle = roleColor(a.role); ctx.strokeStyle = cssVar("--surface"); ctx.lineWidth = 1;
      ctx.beginPath(); ctx.arc(ax, ay, r, 0, 2 * Math.PI); ctx.fill(); ctx.stroke();
    });

    const lease = S.leases.get(id);
    if (lease && Date.parse(lease.expires) > now) {
      const since = now - (lease.beat || now - 1e9);
      if (since < 2500) {
        const k = since / 2500;
        ctx.strokeStyle = cssVar("--lease"); ctx.globalAlpha = 1 - k; ctx.lineWidth = 2.5;
        ctx.beginPath(); ctx.arc(p.x, p.y, NR + 4 + k * 22, 0, 2 * Math.PI); ctx.stroke();
        ctx.globalAlpha = 1;
      }
      const txt = clip(`${who(lease.holder)}${lease.note ? " · " + lease.note : ""}`, 34);
      ctx.font = `600 10.5px ${font}`;
      const w = ctx.measureText(txt).width + 12;
      ctx.fillStyle = cssVar("--lease");
      roundRect(lx, ly - 12, w, 16, 8); ctx.fill();
      ctx.fillStyle = "#1d1f24"; ctx.fillText(txt, lx + 6, ly - 0.5);
    }
  }

  }
  S.fx = S.fx.filter(f => t - f.t0 < 1600);
  for (const f of S.fx) {
    const p = visibleNode(f.step);
    if (!p) continue;
    const k = (t - f.t0) / 1600;
    if (f.type === "burst") {
      ctx.strokeStyle = color("checked"); ctx.lineWidth = 3 * (1 - k); ctx.globalAlpha = 1 - k;
      for (let i = 0; i < 3; i++) {
        ctx.beginPath(); ctx.arc(p.x, p.y, NR + 5 + k * (26 + i * 12), 0, 2 * Math.PI); ctx.stroke();
      }
    } else if (f.type === "bad") {
      ctx.globalAlpha = Math.abs(Math.sin(k * Math.PI * 5)) * (1 - k);
      ctx.fillStyle = color("refuted");
      ctx.beginPath(); ctx.arc(p.x, p.y, NR + 3, 0, 2 * Math.PI); ctx.fill();
    } else {
      ctx.strokeStyle = color("frozen"); ctx.lineWidth = 2; ctx.globalAlpha = 1 - k;
      ctx.beginPath(); ctx.arc(p.x, p.y, NR + 4 + k * 12, 0, 2 * Math.PI); ctx.stroke();
    }
    ctx.globalAlpha = 1;
  }

  requestAnimationFrame(draw);
}

// A step that only exists below a folded branch is shown at its nearest visible ancestor.
function visibleNode(id) {
  let cur = id;
  while (cur && !L.nodes.has(cur)) {
    const s = S.steps.get(cur);
    cur = s && s.parent ? s.parent : (s ? "prog:" + s.program : null);
  }
  return cur ? L.nodes.get(cur) : null;
}

// ------------------------------------------------------------------ interaction

const pointers = new Map();
let drag = null, pinch = null, moved = false;
canvas.addEventListener("pointerdown", e => {
  tip.hidden = true;
  canvas.setPointerCapture(e.pointerId);
  pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
  moved = false;
  if (pointers.size === 1) drag = { x: e.clientX, y: e.clientY, vx: view.x, vy: view.y };
  if (pointers.size === 2) {
    const [a, b] = [...pointers.values()];
    pinch = { d: Math.hypot(a.x - b.x, a.y - b.y), k: view.k };
  }
  canvas.classList.add("dragging");
});
let hover = null;
const tip = $("tip");
function hit(e) {
  const r = canvas.getBoundingClientRect();
  const wx = (e.clientX - r.left - view.x) / view.k, wy = (e.clientY - r.top - view.y) / view.k;
  if (mode === "flow") return flowHit(wx, wy);
  for (const [id, p] of L.nodes) {
    if (p.hasKids && Math.hypot(p.x - 13 - wx, p.y - wy) <= 8) return { id, chevron: true };
    if (Math.abs(p.y - wy) <= ROW / 2 - 1 && wx >= p.x - NR - 4 && wx <= p.x + NR + 8 + LABEL * 7) return { id, chevron: false };
  }
  return null;
}
function showTip(e, id) {
  if (!id || id === "root" || id.startsWith("prog:")) { tip.hidden = true; return; }
  const s = S.steps.get(id), w = s.weight || {};
  const fold = collapsed.has(id);
  const agg = f => subtree(id, x => (((S.steps.get(x) || {}).weight || {})[f] || 0));
  tip.replaceChildren(...[
    el("div", { class: "tt" }, s.title || tail(id)),
    el("div", { class: "tid" }, id),
    el("div", {}, el("span", { class: "pill", style: `background:${color(s.status)}` }, s.status),
      fold ? `  folded: ${stepCount(id)} steps below, ${openCount(id)} open` : ""),
    el("div", { class: "tw" }, `this step: ${w.notes || 0} KB notes · ${w.lean || 0} Lean lines · ${w.activity || 0} events`),
    kids(id).length ? el("div", { class: "tw" }, `with its branch: ${agg("notes")} KB · ${agg("lean")} lines · ${agg("activity")} events`) : null,
  ].filter(Boolean));
  tip.hidden = false;
  const r = canvas.getBoundingClientRect();
  const x = e.clientX - r.left + 14, y = e.clientY - r.top + 14;
  tip.style.left = Math.min(x, r.width - tip.offsetWidth - 8) + "px";
  tip.style.top = Math.min(y, r.height - tip.offsetHeight - 8) + "px";
}
canvas.addEventListener("pointerleave", () => { hover = null; tip.hidden = true; });
canvas.addEventListener("pointermove", e => {
  if (!pointers.size && e.pointerType === "mouse") {
    const h = hit(e);
    hover = h ? h.id : null;
    canvas.style.cursor = h ? "pointer" : "";
    showTip(e, h && !h.chevron ? h.id : null);
  }
  if (!pointers.has(e.pointerId)) return;
  tip.hidden = true;
  pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
  if (pinch && pointers.size === 2) {
    const [a, b] = [...pointers.values()];
    zoomAt((a.x + b.x) / 2, (a.y + b.y) / 2, pinch.k * Math.hypot(a.x - b.x, a.y - b.y) / pinch.d / view.k);
    moved = true;
  } else if (drag) {
    const dx = e.clientX - drag.x, dy = e.clientY - drag.y;
    if (Math.abs(dx) + Math.abs(dy) > 3) moved = true;
    view.x = drag.vx + dx; view.y = drag.vy + dy; view.moved = true;
  }
});
const up = e => {
  pointers.delete(e.pointerId);
  if (pointers.size < 2) pinch = null;
  if (!pointers.size) {
    canvas.classList.remove("dragging");
    if (!moved) pick(e);
    drag = null;
  }
};
canvas.addEventListener("pointerup", up);
canvas.addEventListener("pointercancel", up);
canvas.addEventListener("wheel", e => {
  e.preventDefault();
  zoomAt(e.clientX, e.clientY, Math.exp(-e.deltaY * 0.0015));
}, { passive: false });

function zoomAt(cx, cy, factor) {
  const r = canvas.getBoundingClientRect();
  const k = Math.min(3, Math.max(0.2, view.k * factor));
  const x = cx - r.left, y = cy - r.top;
  view.x = x - (x - view.x) * (k / view.k);
  view.y = y - (y - view.y) * (k / view.k);
  view.k = k;
}

function toggle(id) {
  if (collapsed.has(id)) collapsed.delete(id); else collapsed.add(id);
  computeLayout();
}
function pick(e) {
  const h = hit(e);
  if (!h) return;
  if (h.id.startsWith("prog:")) { if (mode === "tree") toggle(h.id); return; }
  if (h.chevron) toggle(h.id); else openDrawer(h.id);
}

// toolbar: fit, expand / fold, heat metric
function setMetric(m) {
  metric = m; store.set("recon.metric", m);
  document.querySelectorAll("#metric button").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.m === m)));
  computeLayout();
}
$("metric").replaceChildren(...Object.keys(METRICS).map(m =>
  el("button", { "data-m": m, "aria-pressed": String(m === metric), title: `weight: ${METRICS[m]}` }, m)));
function setMode(m) {
  mode = m; store.set("recon.view", m); view.fitted = false; view.moved = false;
  document.querySelectorAll("#viewmode button").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.v === m)));
  document.body.dataset.view = m;
  computeLayout();
}
$("viewmode").replaceChildren(...["flow", "tree"].map(v => el("button", { "data-v": v, "aria-pressed": String(v === mode) }, v)));
$("viewmode").addEventListener("click", e => { const b = e.target.closest("button"); if (b) setMode(b.dataset.v); });
document.body.dataset.view = mode;
$("metric").addEventListener("click", e => { const b = e.target.closest("button"); if (b) setMetric(b.dataset.m); });
$("btn-fit").addEventListener("click", () => { view.moved = false; fit(true); });
$("btn-expand").addEventListener("click", () => { collapsed.clear(); view.fitted = false; computeLayout(); });
$("btn-fold").addEventListener("click", () => { collapsed.clear(); collapseInit = false; view.fitted = false; computeLayout(); });
$("btn-open").addEventListener("click", () => {
  // keep only the paths that lead to open work; closed side branches become a count on their parent
  onlyOpen = !onlyOpen;
  $("btn-open").setAttribute("aria-pressed", String(onlyOpen));
  view.fitted = false; computeLayout();
});

function el(tag, attrs = {}, ...children) {
  const n = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k === "class") n.className = v; else if (k === "style") n.style.cssText = v; else n.setAttribute(k, v);
  }
  for (const c of children) if (c != null) n.append(c instanceof Node ? c : document.createTextNode(String(c)));
  return n;
}
const gh = path => `https://github.com/${REPO}/blob/main/${path}`;

function openDrawer(id) {
  const s = S.steps.get(id);
  const body = $("drawer-body");
  body.replaceChildren();
  const lease = S.leases.get(id);
  // a step seen only in live events (proposed on someone's machine) has no record on main yet
  const liveOnly = !s.statement_file;
  body.append(...[
    el("h3", {}, s.title || id),
    el("div", { class: "meta" },
      el("span", { class: "pill", style: `background:${color(s.status)}` }, s.status), "  ",
      id, s.parent ? ` · child of ${s.parent}` : " · root",
      s.approved_by ? ` · approved by ${s.approved_by}` : "",
      ` · fidelity passes ${Math.max(s.fidelity_passes ?? 0, (S.fidelity.get(id) || new Set()).size)}`),
    lease && Date.parse(lease.expires) > Date.now()
      ? el("p", {}, `Leased by ${lease.holder} until ${new Date(lease.expires).toLocaleTimeString()}`
        + (lease.note ? ` — ${lease.note}` : "")) : null,
    ahead(S.pending.get(id), s.status)
      ? el("p", {}, `Live: ${S.pending.get(id)} on someone's machine. It counts once a pull request with it passes CI and merges into main.`) : null,
    liveOnly ? el("p", { class: "empty" }, "Proposed on someone's machine. The statement shows here once its pull request merges into main.") : null,
    s.weight ? el("p", { class: "weights" },
      `Work here: ${s.weight.notes} KB of paper notes · ${s.weight.lean} Lean lines · ${s.weight.activity} ledger events`,
      kids(id).length ? ` · branch below: ${stepCount(id)} steps, ${openCount(id)} open` : "") : null,
    kids(id).length ? el("p", {}, el("button", { class: "linkish", id: "drawer-fold" }, collapsed.has(id) ? "unfold this branch" : "fold this branch")) : null,
    s.statement_en ? el("p", {}, s.statement_en) : null,
    s.statement_lean ? el("pre", {}, s.statement_lean) : null,
    liveOnly ? null : el("p", {}, el("a", { href: gh(s.statement_file), target: "_blank", rel: "noopener" }, s.status === "proposed" ? "statement" : "frozen statement"),
      s.checked ? " · " : "", s.checked ? el("a", { href: gh(s.checked.file), target: "_blank", rel: "noopener" }, "checked proof") : null,
      s.refuted ? " · " : "", s.refuted ? el("a", { href: gh(s.refuted.file), target: "_blank", rel: "noopener" }, "refutation") : null),
    (s.dead_ends || []).length ? el("p", {}, `Dead ends (${s.dead_ends.length}): `
      + s.dead_ends.slice(-3).map(d => `${d.reason}: ${d.approach}`).join(" · ")) : null,
    agentsOn(id).length ? el("p", {}, `Agents on it now: ${agentsOn(id).map(agentName).join(", ")}`) : null,
  ].filter(x => x != null));
  $("drawer").hidden = false;
  const fb = $("drawer-fold");
  if (fb) fb.addEventListener("click", () => { toggle(id); openDrawer(id); });
}
$("drawer-close").addEventListener("click", () => ($("drawer").hidden = true));
document.addEventListener("keydown", e => { if (e.key === "Escape") $("drawer").hidden = true; });

// ------------------------------------------------------------------ panels

const hhmm = ms => {
  const d = new Date(ms);
  return Date.now() - ms > 864e5 ? d.toLocaleDateString([], { month: "short", day: "numeric" })
    : d.toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" });
};

function describe(e) {
  const k = e.kind;
  if (k === "verdict") return `${e.verdict} ${e.target || ""}`;
  if (k === "precheck") return e.ok ? "precheck passed" : `precheck failed: ${e.reason || ""}`;
  if (k === "released") return `released (${e.reason})${e.note ? ": " + e.note : ""}`;
  if (k === "beat" || k === "leased") return `${k}${e.note ? ": " + e.note : ""}`;
  if (k === "ci_verdict") return `CI ${e.result} on PR #${e.pr ?? "?"}`;
  if (k === "agent_start" || k === "agent_stop") return `${k.replace("_", " ")} ${e.agent_type || ""}`;
  return k;
}
function kindClass(e) {
  if ((e.kind === "verdict" && e.verdict === "ACCEPTED") || e.kind === "checked" || (e.kind === "precheck" && e.ok)
    || (e.kind === "ci_verdict" && e.result === "success")) return "ok";
  if (e.kind === "verdict" || e.kind === "precheck" || e.kind === "refuted"
    || (e.kind === "ci_verdict" && e.result !== "success")) return "bad";
  if (e.kind === "leased" || e.kind === "beat") return "lease";
  return "";
}

let panelsDirty = true;
function renderPanels() {
  if (!panelsDirty) return;
  panelsDirty = false;
  const items = S.live ? S.ticker : S.ledgerEvents;
  $("ticker").replaceChildren(...(items.length ? items.slice(0, 150).map(x => el("li", { class: x.fresh ? "fresh" : "" },
    el("span", { class: "t" }, hhmm(x.t)),
    el("span", {}, el("span", { class: "k " + kindClass(x.e) }, x.e.step || ""), " ",
      describe(x.e), " ", el("span", { class: "t" }, x.e.actor || ""))))
    : [el("li", { class: "empty" }, "no events yet")]));
  const cutoff = Date.now() - 15 * 60e3;
  const people = new Map();
  for (const [h, v] of S.seen) if (v.t > cutoff) people.set(h, { ...v, leases: 0, agents: 0 });
  for (const l of S.leases.values()) {
    if (Date.parse(l.expires) < Date.now()) continue;
    const h = who(l.holder);
    if (!people.has(h)) people.set(h, { t: l.beat || 0, what: l.note || "", leases: 0, agents: 0 });
    people.get(h).leases++;
  }
  for (const a of liveAgents()) {
    const h = who(a.actor);
    if (!people.has(h)) people.set(h, { t: a.t, what: "", leases: 0, agents: 0 });
    people.get(h).agents++;
  }
  $("presence").replaceChildren(...(people.size ? [...people].map(([h, v]) => el("li", {},
    el("span", { class: "who" }, h),
    el("span", { class: "what" }, `${v.leases} lease${v.leases === 1 ? "" : "s"} · ${v.agents} agent${v.agents === 1 ? "" : "s"}${v.what ? " · " + v.what : ""}`)))
    : [el("li", { class: "empty" }, "nobody is working right now")]));
  $("ci").replaceChildren(...(S.ci.length ? S.ci.slice(0, 6).map(c => el("li", {},
    el("span", { class: "t" }, hhmm(c.t)),
    el("span", {}, el("span", { class: "k " + (c.result === "success" ? "ok" : "bad") }, c.result || "?"), " ",
      c.url ? el("a", { href: c.url, target: "_blank", rel: "noopener" }, `PR #${c.pr ?? "?"}`) : `PR #${c.pr ?? "?"}`,
      c.sha ? ` · ${String(c.sha).slice(0, 7)}` : ""))) : [el("li", { class: "empty" }, "no CI runs seen yet")]));
  renderFleet();
  $("grave").replaceChildren(...(S.graveyard.length ? S.graveyard.slice(0, 40).map(g => el("li", {},
    el("span", { class: "t" }, g.t ? hhmm(g.t) : ""),
    el("span", {},
      el("span", { class: "k step", "data-step": g.step || "" }, g.step ? tail(g.step) : "?"), " ",
      el("span", { class: "reason" }, g.reason || "dead end"),
      g.note ? el("div", { class: "note", title: g.note }, g.note) : null)))
    : [el("li", { class: "empty" }, "nothing has died yet")]));
  const steps = [...S.steps.values()];
  const n = st => steps.filter(s => s.status === st).length;
  $("counts").textContent = `${n("checked")} checked · ${n("refuted")} refuted · ${n("frozen")} open · ${steps.length} steps`;
}
setInterval(() => { panelsDirty = true; renderPanels(); }, 15000);

function legend() {
  $("legend").replaceChildren(...STATUSES.map(s => el("span", {}, el("i", { style: `background:${color(s)}` }), s)),
    el("span", {}, el("i", { style: `background:${cssVar("--lease")}` }), "leased"),
    el("span", {}, el("i", { class: "heat" }), "heat / thickness = weight"),
    el("span", { class: "sep" }, "|"),
    ...ROLES.map(r => el("span", { class: "role" }, el("i", { style: `background:${roleColor(r)}` }), r)));
}

// ------------------------------------------------------------------ data

function fx(step, type) { S.fx.push({ step, type, t0: performance.now() }); }

// ------------------------------------------------------------------ agents
// The hook sends agent_start/agent_stop with the workflow label (`builder:<step>:b1`,
// `fid-testing:<step>`, or a free description). Desk and gate events carry the actor
// `<handle>/<label>`: matching that label and the step to a running agent shows what it is doing.

const AGENT_TTL = 4 * 3600e3;   // an agent with no stop event after this long is presumed gone
const ROLES = ["builder", "thinker", "red-team", "fidelity-reviewer", "librarian", "strategist"];
const roleColor = r => cssVar("--role-" + (ROLES.includes(r) ? r : "other"));
const segs = a => a.label.split(":").filter(x => x && x !== a.step);
const agentName = a => segs(a).join(" · ") || a.role;
const liveAgents = () => [...S.agents.values()].filter(a => Date.now() - a.t < AGENT_TTL);
const agentsOn = id => liveAgents().filter(a => a.step === id);

function attribute(e, t) {
  if (!e.actor || !e.step) return;
  const [h, lab] = e.actor.split("/");
  const mine = liveAgents().filter(a => a.step === e.step && who(a.actor) === h);
  const hit = mine.filter(a => segs(a).includes(lab));
  const a = hit.length ? hit[0] : mine.length === 1 ? mine[0] : null;
  if (a && t >= a.t) { a.act = describe(e); a.actT = t; }
}

const ago = ms => {
  const m = Math.max(0, Math.round((Date.now() - ms) / 60e3));
  return m < 60 ? `${m} min` : `${Math.floor(m / 60)} h ${m % 60} min`;
};

function renderFleet() {
  const agents = liveAgents().sort((a, b) => a.t - b.t);
  $("fleet-count").textContent = agents.length ? `· ${agents.length}` : "";
  $("fleet").replaceChildren(...(agents.length ? agents.map(a => el("li", { class: "agent" },
    el("i", { class: "role", style: `background:${roleColor(a.role)}` }),
    el("div", { class: "body" },
      el("div", { class: "top" },
        el("span", { class: "name", title: a.label }, agentName(a)),
        el("span", { class: "t" }, ago(a.t))),
      el("div", { class: "t" }, `${who(a.actor)} · ${a.role}${a.phase ? " · " + a.phase : ""}`),
      el("div", { class: "doing" },
        a.step ? el("span", { class: "k step", "data-step": a.step }, a.step) : null,
        a.step && a.act ? " · " : "",
        a.act || (a.step ? "" : "working"))))) : [el("li", { class: "empty" }, "no agents running")]));
}
document.addEventListener("click", ev => {
  const s = ev.target.closest && ev.target.closest("[data-step]");
  if (s && S.steps.has(s.dataset.step)) openDrawer(s.dataset.step);
});

function apply(env) {
  if (!env || !env.event || env.seq <= S.lastSeq) return;
  S.lastSeq = env.seq;
  const e = env.event, step = e.step;
  const t = Date.parse(e.ts) || env.received_ms;
  const fresh = env.received_ms > LOADED_AT - 1500;
  switch (e.kind) {
    case "leased": case "beat":
      if (step && !staleLease(step, t)) S.leases.set(step, {
        holder: e.actor, note: e.note || (S.leases.get(step) || {}).note, t,
        expires: e.expires || new Date(t + (e.minutes || 120) * 60e3).toISOString(), beat: fresh ? Date.now() : 0,
      });
      break;
    case "released":
      S.leases.delete(step);
      S.graveyard.unshift({ step, actor: e.actor, reason: e.reason, note: e.note, t });
      break;
    case "dead_end":
      S.graveyard.unshift({ step, actor: e.actor, reason: e.reason, note: e.approach, t });
      break;
    case "precheck":
      if (fresh) fx(step, e.ok ? "ok" : "bad");
      if (S.leases.has(step)) S.leases.get(step).note = e.ok ? "precheck passed" : "precheck: " + (e.reason || "failed");
      break;
    case "verdict":
      if (fresh) fx(step, e.verdict === "ACCEPTED" ? "burst" : "bad");
      break;
    case "proposed": case "frozen": case "checked": case "refuted": case "reduced":
      if (step) {
        if (!S.steps.has(step) && e.kind === "proposed") {
          S.steps.set(step, { id: step, program: step.split("_")[0], title: e.title || step, status: "proposed", children: [], reductions: [] });
          computeLayout();
        }
        S.pending.set(step, e.kind);
      }
      if (e.kind === "checked" || e.kind === "refuted") S.leases.delete(step);
      break;
    case "agent_start": {
      const id = e.agent_id || `${e.actor}#${t}`;
      if (S.stopped.has(id) || Date.now() - t > AGENT_TTL) break;
      S.agents.set(id, { id, actor: e.actor, role: e.agent_type || "agent", label: e.label || "",
        step: step || null, phase: e.phase || "", t, act: "", actT: 0 });
      break;
    }
    case "agent_stop": S.stopped.add(e.agent_id); S.agents.delete(e.agent_id); break;
    case "fidelity":   // distinct reviewers that passed it, until main's record catches up
      if (step && e.verdict === "pass") {
        if (!S.fidelity.has(step)) S.fidelity.set(step, new Set());
        S.fidelity.get(step).add(e.actor);
      }
      break;
    case "ci_verdict": S.ci.unshift({ pr: e.pr, result: e.result, sha: e.sha, url: e.url, t }); break;
    case "merged": setTimeout(loadSnapshot, 90e3); break;
  }
  if (!e.kind.startsWith("agent_")) attribute(e, t);
  if (e.actor && who(e.actor) !== "ci" && env.principal !== "ci") S.seen.set(who(e.actor), { t, what: `${describe(e)}${step ? " · " + step : ""}` });
  S.ticker.unshift({ e, t, fresh });
  if (S.ticker.length > 300) S.ticker.length = 300;
  panelsDirty = true;
}

async function loadSnapshot() {
  try {
    const r = await fetch(`state.json?t=${Date.now()}`, { cache: "no-store" });
    const d = await r.json();
    S.programs = d.programs || [];
    S.steps = new Map((d.steps || []).map(s => [s.id, s]));
    S.snapshotAt = Date.parse(d.generated_at) || 0;
    for (const [sid, st] of [...S.pending]) {
      const s = S.steps.get(sid);
      if (s && !ahead(st, s.status)) S.pending.delete(sid);
    }
    S.snapLeases = d.leases || {};
    for (const [sid, l] of [...S.leases]) if (staleLease(sid, l.t || 0)) S.leases.delete(sid);
    for (const [sid, l] of Object.entries(S.snapLeases)) {
      if (!S.leases.has(sid) && Date.parse(l.expires) > Date.now()) S.leases.set(sid, { ...l, t: S.snapshotAt, beat: 0 });
    }
    S.ledgerEvents = (d.events || []).slice(-150).reverse().map(e => ({ e, t: Date.parse(e.ts) || 0 }));
    if (!S.graveyard.length) {
      S.graveyard = (d.events || []).filter(e => e.kind === "released" || e.kind === "dead_end").reverse()
        .map(e => ({ step: e.step, actor: e.actor, reason: e.reason, note: e.note || e.approach, t: Date.parse(e.ts) }));
    }
    $("snapshot-info").textContent = `ledger snapshot ${new Date(S.snapshotAt).toLocaleString()}`
      + (d.commit ? ` (${d.commit.slice(0, 7)})` : "");
    computeLayout();
    panelsDirty = true;
    renderPanels();
  } catch (err) {
    $("snapshot-info").textContent = "snapshot unavailable";
  }
}

function setConn(on, label) {
  $("conn").className = "dot " + (on ? "on" : "off");
  $("conn-label").textContent = label || (on ? "live" : "relay offline · showing the ledger snapshot");
}

function connect() {
  if (!window.EventSource) { setConn(false, "no live updates in this browser"); return; }
  const es = new EventSource(`${RELAY}/stream`);
  es.onopen = () => { S.live = true; setConn(true); panelsDirty = true; };
  es.onmessage = m => { try { apply(JSON.parse(m.data)); } catch (_) { /* ignore malformed */ } };
  es.addEventListener("resync", async () => {
    try {
      const r = await fetch(`${RELAY}/recent?limit=1000`);
      (await r.json()).forEach(apply);
    } catch (_) { /* next reconnect replays */ }
  });
  es.onerror = () => { S.live = S.ticker.length > 0; setConn(false); };
}

legend();
matchMedia("(prefers-color-scheme: dark)").addEventListener("change", legend);
loadSnapshot().then(connect);
setInterval(loadSnapshot, 5 * 60e3);
setInterval(renderPanels, 500);
window.addEventListener("resize", () => { if (!view.moved) view.fitted = false; computeLayout(); });
requestAnimationFrame(draw);
