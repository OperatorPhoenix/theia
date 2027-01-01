(function () {
  "use strict";

  const $ = (id) => document.getElementById(id);
  const SVG_NS = ["http:", "", "www.w3.org", "2000", "svg"].join("/");
  const IS_READOUTS_VIEW = new URLSearchParams(window.location.search).get("view") === "readouts";
  const syncChan = typeof BroadcastChannel !== "undefined" ? new BroadcastChannel("theia_studio_sync_v1") : null;

  const TRACE_PALETTE = ["#ff8c2b", "#8ec07c", "#e9c46a", "#e05a47", "#7da699", "#d4a853", "#d3869b", "#b8bb26"];
  const BASIN_FILL = [
    "rgba(22, 24, 20, 0.85)",
    "rgba(142, 192, 124, 0.28)",
    "rgba(255, 140, 43, 0.28)",
    "rgba(233, 196, 106, 0.34)",
    "rgba(224, 90, 71, 0.28)",
  ];

  const STARTER_TEMPLATES = {
    blank_1n: {
      id: "tpl_blank_1n",
      category: "Starter Template",
      title: "1-Node Blank Sandbox",
      law_summary: "Start from a single node. Double-click empty canvas to add nodes, press W to wire, drag left/right rails for z & u.",
      nodes: [{ label: "Z0", role: "memory", x: 460, y: 230, z: "0", u: "0", theta: 0.5 }],
      edges: [],
      probes: [],
    },
    team_review_queue: {
      id: "tpl_team_review_queue",
      category: "Build Your Own · Team Flow",
      title: "Team Throughput & Bottleneck Review Queue",
      law_summary: "Incoming work feeds Builders; Reviewers clear output, while Queue Overload acts as an orange divisive brake on shipping.",
      nodes: [
        { label: "Incoming_Work", role: "sensory", x: 170, y: 220, z: "0.60", u: "1.2", theta: 0.5 },
        { label: "Builders", role: "relay", x: 390, y: 150, z: "0.50", u: "0", theta: 0.5 },
        { label: "Queue_Strain", role: "context", x: 390, y: 310, z: "0.20", u: "0", theta: 0.5 },
        { label: "Shipped_Value", role: "action", x: 640, y: 220, z: "0.45", u: "0", theta: 0.45 },
      ],
      edges: [
        { target: 1, sign: 1, mult: 5, factors: [0] },
        { target: 2, sign: 1, mult: 4, factors: [0, 1] },
        { target: 3, sign: 1, mult: 6, factors: [1] },
        { target: 3, sign: 0, mult: 7, factors: [2] },
      ],
      probes: [
        { label: "Calm Flow (u=1.0)", u: ["1.0", "0", "0", "0"], steps: 6 },
        { label: "Overload Surge (u=3.0)", u: ["3.0", "0", "0.8", "0"], steps: 6 },
      ],
    },
    fast_vs_slow_stock: {
      id: "tpl_fast_vs_slow_stock",
      category: "Build Your Own · Two Timescales",
      title: "Fast Surface Metric vs. Slow Foundation Stock",
      law_summary: "Pushing short-term urgency boosts today's fast metric while quietly draining the slow foundation latch underneath.",
      nodes: [
        { label: "Urgency_Push", role: "sensory", x: 180, y: 230, z: "0", u: "1.0", theta: 0.5 },
        { label: "Slow_Trust_Stock", role: "memory", x: 420, y: 145, z: "0.76", u: "0", theta: 0.5 },
        { label: "Fast_Output_KPI", role: "action", x: 660, y: 230, z: "0.55", u: "0", theta: 0.45 },
      ],
      edges: [
        { target: 1, sign: 1, mult: 8, factors: [1, 1] },
        { target: 1, sign: 0, mult: 6, factors: [0] },
        { target: 2, sign: 1, mult: 5, factors: [1] },
        { target: 2, sign: 1, mult: 3, factors: [0] },
      ],
      probes: [
        { label: "Healthy Pace (u=0.3)", u: ["0.3", "0", "0"], steps: 8 },
        { label: "Crunch Burnout (u=2.2)", u: ["2.2", "0", "0"], steps: 8 },
      ],
    },
    two_choice_fork: {
      id: "tpl_two_choice_fork",
      category: "Build Your Own · Competition",
      title: "Two-Choice Mutual-Brake Decision Fork",
      law_summary: "Option A and Option B reinforce themselves (^2) while braking each other (0 shunt) so one clean winner emerges.",
      nodes: [
        { label: "Option_A", role: "action", x: 350, y: 165, z: "0.52", u: "0", theta: 0.5 },
        { label: "Option_B", role: "action", x: 570, y: 295, z: "0.46", u: "0", theta: 0.5 },
      ],
      edges: [
        { target: 0, sign: 1, mult: 8, factors: [0, 0] },
        { target: 1, sign: 1, mult: 8, factors: [1, 1] },
        { target: 0, sign: 0, mult: 6, factors: [1] },
        { target: 1, sign: 0, mult: 6, factors: [0] },
      ],
      probes: [
        { label: "A Slightly Ahead", z: ["0.55", "0.45"], steps: 8 },
        { label: "Exact Tie Fizzle", z: ["0.50", "0.50"], steps: 8 },
      ],
    },
    latch_with_brake: {
      id: "tpl_latch_with_brake",
      category: "Build Your Own · Clean Memory",
      title: "Self-Sustaining Memory Latch + Clean Reset Brake",
      law_summary: "Tap Memory above 0.24 and it holds at 0.76 in the dark; pulse Reset_Brake to divide it smoothly back to 0 without negative wires.",
      nodes: [
        { label: "Memory_Latch", role: "memory", x: 360, y: 230, z: "0", u: "0", theta: 0.5 },
        { label: "Reset_Brake", role: "context", x: 600, y: 230, z: "0", u: "0", theta: 0.5 },
      ],
      edges: [
        { target: 0, sign: 1, mult: 8, factors: [0, 0] },
        { target: 0, sign: 0, mult: 6, factors: [1] },
      ],
      probes: [
        { label: "1. Write Memory & Let Go", u: ["1.2", "0"], steps: 3, clear_u_after: true },
        { label: "2. Pulse Reset Brake", u: ["0", "2.0"], steps: 4, clear_u_after: true },
      ],
    },
  };

  const state = {
    presets: [],
    basics: [],
    findings: [],
    ecosystem: [],
    activeDomain: "all",
    activePreset: null,
    activePresetId: null,
    guideStepIdx: 0,
    guideTab: "walk",
    nodes: [],
    edges: [],
    mutedEdges: new Set(),
    selectedNode: 0,
    tick: 0,
    history: [],
    undoStack: [],
    redoStack: [],
    lastStep: null,
    lastInspect: null,
    lastReturnMap: null,
    lastPhase: null,
    lastInvSol: null,
    crtMode: "return",
    phaseY: 1,
    cam: { x: 0, y: 0, k: 1.0 },
    panning: null,
    draggingNode: null,
    draggingHandle: null,
    wireMode: false,
    wireFactors: [],
    mouseWorld: { x: 480, y: 240 },
    ghostEdits: null,
    curtainOverlay: false,
    running: false,
    runTimer: null,
    morphCache: null,
  };

  let readoutsWin = null;
  let suppressSync = false;
  let crtTimer = null;

  function escHtml(s) {
    return String(s ?? "")
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function renderReceiptDetails(obj, summaryLabel) {
    const label = escHtml(summaryLabel || "View Exact Technical Receipt (JSON)");
    const raw = escHtml(JSON.stringify(obj, null, 2));
    return `<details class="math-details"><summary>${label}</summary><pre class="receipt-pre">${raw}</pre></details>`;
  }

  function toast(msg) {
    const el = $("toastBox");
    if (!el) return;
    el.textContent = msg;
    el.classList.add("show");
    clearTimeout(el._t);
    el._t = setTimeout(() => el.classList.remove("show"), 2500);
  }

  async function postJson(url, body) {
    const res = await fetch(url, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(body || {}),
    });
    const data = await res.json();
    if (!res.ok || data.status === "ERROR") {
      throw new Error(data.error || ("HTTP " + res.status));
    }
    return data;
  }

  function parseNum(s) {
    if (typeof s === "number") return s;
    const t = String(s ?? "0").trim();
    if (t.includes("/")) {
      const parts = t.split("/");
      const v = Number(parts[0]) / Number(parts[1]);
      return Number.isFinite(v) ? v : 0;
    }
    const v = Number(t);
    return Number.isFinite(v) ? v : 0;
  }

  function graphPayload(extra) {
    return Object.assign(
      {
        nodes: state.nodes,
        edges: state.edges,
        g: ($("inpG") && $("inpG").value.trim()) || "11/32",
        g_l: ($("inpGL") && $("inpGL").value.trim()) || "1/2",
        tau: ($("inpTau") && $("inpTau").value.trim()) || "1/1048576",
        rate: ($("rngRate") && $("rngRate").value) || "1.00",
        schedule: ($("selSched") && $("selSched").value) || "jacobi",
        p_fire: Number(($("rngPFire") && $("rngPFire").value) || 1.0),
        mismatch_eps: Number(($("rngMismatch") && $("rngMismatch").value) || 0.0),
        muted_edge_indices: Array.from(state.mutedEdges),
        selected_node: state.selectedNode,
      },
      extra || {}
    );
  }

  function snapshot() {
    return {
      nodes: JSON.parse(JSON.stringify(state.nodes)),
      edges: JSON.parse(JSON.stringify(state.edges)),
      muted: Array.from(state.mutedEdges),
      tick: state.tick,
      history: state.history.slice(-100),
    };
  }

  function pushUndo() {
    state.undoStack.push(snapshot());
    if (state.undoStack.length > 45) state.undoStack.shift();
    state.redoStack = [];
  }

  function restoreSnap(s) {
    state.nodes = s.nodes || [];
    state.edges = s.edges || [];
    state.mutedEdges = new Set(s.muted || []);
    state.tick = s.tick || 0;
    state.history = s.history || [];
    refreshSelectors();
    renderAll();
    refreshCRTPhysics();
  }

  function svgEl(tag, attrs) {
    const el = document.createElementNS(SVG_NS, tag);
    for (const [k, v] of Object.entries(attrs || {})) {
      if (v !== "" && v !== null && v !== undefined) el.setAttribute(k, String(v));
    }
    return el;
  }

  function screenToWorld(clientX, clientY) {
    const rect = $("graphSvg").getBoundingClientRect();
    return {
      x: (clientX - rect.left - state.cam.x) / state.cam.k,
      y: (clientY - rect.top - state.cam.y) / state.cam.k,
    };
  }

  function applyCamera() {
    const vp = $("viewport");
    if (vp) {
      vp.setAttribute("transform", `translate(${state.cam.x.toFixed(1)},${state.cam.y.toFixed(1)}) scale(${state.cam.k.toFixed(3)})`);
    }
  }

  function fitCamera() {
    if (!state.nodes.length || IS_READOUTS_VIEW) return;
    const svg = $("graphSvg");
    if (!svg) return;
    const rect = svg.getBoundingClientRect();
    if (rect.width < 20 || rect.height < 20) return;
    let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
    state.nodes.forEach((nd) => {
      minX = Math.min(minX, Number(nd.x || 0) - 95);
      maxX = Math.max(maxX, Number(nd.x || 0) + 95);
      minY = Math.min(minY, Number(nd.y || 0) - 95);
      maxY = Math.max(maxY, Number(nd.y || 0) + 95);
    });
    const bw = Math.max(280, maxX - minX);
    const bh = Math.max(220, maxY - minY);
    const k = Math.min(1.32, Math.max(0.42, Math.min((rect.width - 44) / bw, (rect.height - 74) / bh)));
    state.cam.k = k;
    state.cam.x = (rect.width - (minX + maxX) * k) / 2;
    state.cam.y = (rect.height - (minY + maxY) * k) / 2 - 6;
    applyCamera();
  }

  function autoLayeredLayout() {
    const n = state.nodes.length;
    if (!n) return;
    if (n === 1) {
      state.nodes[0].x = 460;
      state.nodes[0].y = 225;
      fitCamera();
      renderGraph();
      return;
    }
    if (n > 64) {
      fitCamera();
      renderGraph();
      return;
    }
    const rank = new Array(n).fill(0);
    for (let pass = 0; pass < n; pass++) {
      state.edges.forEach((e) => {
        (e.factors || []).forEach((f) => {
          if (f !== e.target && rank[e.target] <= rank[f] && rank[f] < n - 1) {
            rank[e.target] = Math.min(6, rank[f] + 1);
          }
        });
      });
    }
    const cols = new Map();
    rank.forEach((r, i) => {
      if (!cols.has(r)) cols.set(r, []);
      cols.get(r).push(i);
    });
    const sortedR = Array.from(cols.keys()).sort((a, b) => a - b);
    const xSpan = Math.max(480, sortedR.length * 185);
    sortedR.forEach((r, ci) => {
      const grp = cols.get(r);
      const x = 140 + (sortedR.length <= 1 ? 320 : (ci / (sortedR.length - 1)) * xSpan);
      const ySpan = Math.max(120, (grp.length - 1) * 112);
      grp.forEach((ni, ri) => {
        state.nodes[ni].x = x;
        state.nodes[ni].y = 235 - ySpan / 2 + (grp.length <= 1 ? 0 : (ri / (grp.length - 1)) * ySpan);
      });
    });
    fitCamera();
    renderGraph();
  }

  // WIRE MODE
  function enterWireMode() {
    state.wireMode = true;
    state.wireFactors = [];
    $("btnWireMode").classList.add("active-toggle");
    $("wireBar").classList.add("show");
    updateWirePrompt();
    renderGraph();
  }

  function exitWireMode() {
    state.wireMode = false;
    state.wireFactors = [];
    $("btnWireMode").classList.remove("active-toggle");
    $("wireBar").classList.remove("show");
    renderGraph();
  }

  function updateWirePrompt() {
    const f = state.wireFactors;
    $("btnWireCommit").disabled = f.length === 0;
    if (f.length === 0) {
      $("wirePrompt").textContent = "WIRE: Click 1–3 source nodes (repeat a node for ^2 or ^3)";
    } else {
      const names = f.map((i) => `[${i}]`).join(" x ");
      $("wirePrompt").textContent = `Inputs: ${names} — click more (max 3), double-click target, or Commit -> [${state.selectedNode}]`;
    }
  }

  function commitWireTo(targetIdx) {
    if (!state.wireFactors.length) return;
    pushUndo();
    const s = Number($("wireSign").value);
    const m = Math.max(1, Number($("wireMult").value) || 1);
    const facs = state.wireFactors.slice(0, 3);
    state.edges.push({ target: targetIdx, sign: s, mult: m, factors: facs });
    exitWireMode();
    renderAll();
    runInspect();
    refreshCRTPhysics();
    toast(`Connected (${s > 0 ? "+1" : s}, m=${m}, (${facs.join(",")})) -> [${targetIdx}]`);
  }

  // TACTILE SVG SCHEMATIC RENDERER
  function renderGraph() {
    if (IS_READOUTS_VIEW) return;
    const edgeLayer = $("layerEdges");
    const ghostLayer = $("layerGhost");
    const nodeLayer = $("layerNodes");
    const handleLayer = $("layerHandles");
    if (!edgeLayer || !nodeLayer) return;
    edgeLayer.innerHTML = "";
    ghostLayer.innerHTML = "";
    nodeLayer.innerHTML = "";
    handleLayer.innerHTML = "";

    const edgeTel = state.lastStep ? (state.lastStep.edge_telemetry || []) : [];
    const coreSet = new Set(
      state.lastInspect && state.lastInspect.dark_cores ? (state.lastInspect.dark_cores.persistent_coords || []) : []
    );
    const R = 29;

    // Optional Zone Frames (e.g., Twin A vs Twin B side-by-side overlay)
    const zoneBuckets = new Map();
    state.nodes.forEach((nd) => {
      if (!nd.zone) return;
      if (!zoneBuckets.has(nd.zone)) zoneBuckets.set(nd.zone, []);
      zoneBuckets.get(nd.zone).push(nd);
    });
    zoneBuckets.forEach((nds, zname) => {
      const minX = Math.min(...nds.map((b) => Number(b.x))) - 68;
      const maxX = Math.max(...nds.map((b) => Number(b.x))) + 68;
      const minY = Math.min(...nds.map((b) => Number(b.y))) - 52;
      const maxY = Math.max(...nds.map((b) => Number(b.y))) + 50;
      edgeLayer.appendChild(
        svgEl("rect", {
          x: minX,
          y: minY,
          width: Math.max(140, maxX - minX),
          height: Math.max(96, maxY - minY),
          rx: 6,
          fill: "rgba(201,162,89,0.03)",
          stroke: "rgba(201,162,89,0.18)",
          "stroke-width": 1,
          "stroke-dasharray": "4,4",
        })
      );
      const zt = svgEl("text", {
        x: minX + 10,
        y: minY + 14,
        fill: "rgba(201,162,89,0.8)",
        "font-size": 10,
        "font-family": "monospace",
        "font-weight": "700",
      });
      zt.textContent = String(zname).toUpperCase();
      edgeLayer.appendChild(zt);
    });

    // 1. Hyperedges & Brass AND-Diamonds
    state.edges.forEach((e, idx) => {
      const tgt = state.nodes[e.target];
      if (!tgt) return;
      const facs = (e.factors || []).map((f) => state.nodes[f]).filter(Boolean);
      if (!facs.length) return;

      const color = e.sign > 0 ? "#8ec07c" : (e.sign < 0 ? "#e05a47" : "#ff9429");
      const marker = e.sign > 0 ? "url(#arrPos)" : (e.sign < 0 ? "url(#arrNeg)" : "url(#arrShunt)");
      const isMuted = state.mutedEdges.has(idx);
      const tel = edgeTel[idx];
      const flux = tel ? Number(tel.flux_abs || 0) : 0;
      const dense = state.edges.length >= 30;
      const touchesSel = e.target === state.selectedNode || (e.factors || []).includes(state.selectedNode);
      const showBadge = !dense || touchesSel || flux > 0.04;
      const strokeW = isMuted ? 1.2 : Math.min(5.0, (dense && !touchesSel && flux <= 0.02 ? 0.95 : 1.75) + flux * 2.0);
      const dash = isMuted ? "2,4" : (e.sign === 0 ? "6,4" : "");
      const activeOp = dense
        ? (touchesSel ? 0.78 : (flux > 0.02 ? 0.45 + Math.min(0.52, flux * 0.6) : 0.1))
        : (0.62 + Math.min(0.38, flux * 0.45));
      const opacity = state.curtainOverlay ? 0.12 : (isMuted ? 0.25 : activeOp);

      const g = svgEl("g", {});
      g.style.cursor = "pointer";

      g.onclick = (ev) => {
        ev.stopPropagation();
        pushUndo();
        if (ev.altKey) {
          if (state.mutedEdges.has(idx)) state.mutedEdges.delete(idx);
          else state.mutedEdges.add(idx);
          toast(state.mutedEdges.has(idx) ? `Muted wire #${idx}` : `Unmuted wire #${idx}`);
        } else {
          e.sign = e.sign === 1 ? 0 : (e.sign === 0 ? -1 : 1);
          toast(`Wire #${idx} -> ${e.sign > 0 ? "+1 Green Push" : (e.sign === 0 ? "0 Orange Brake" : "-1 Red Pull")}`);
        }
        renderAll();
        runInspect();
        scheduleCRTPhysics();
      };
      g.oncontextmenu = (ev) => {
        ev.preventDefault();
        ev.stopPropagation();
        pushUndo();
        if (state.mutedEdges.has(idx)) state.mutedEdges.delete(idx);
        else state.mutedEdges.add(idx);
        toast(state.mutedEdges.has(idx) ? `Muted wire #${idx}` : `Unmuted wire #${idx}`);
        renderAll();
        scheduleCRTPhysics();
      };
      g.onwheel = (ev) => {
        ev.preventDefault();
        ev.stopPropagation();
        const delta = ev.deltaY < 0 ? 1 : -1;
        const nm = Math.max(1, Math.min(64, Number(e.mult || 1) + delta));
        if (nm !== e.mult) {
          pushUndo();
          e.mult = nm;
          renderAll();
          runInspect();
          scheduleCRTPhysics();
          toast(`Wire #${idx} strength m = ${nm}`);
        }
      };

      const allSelf = (e.factors || []).every((f) => f === e.target);
      const uniqueFacs = [...new Set(e.factors || [])];
      let bx = Number(tgt.x), by = Number(tgt.y);

      if (allSelf) {
        const off = (idx % 3) * 14;
        const x = Number(tgt.x), y = Number(tgt.y);
        const d = `M ${x - 16} ${y - R + 3} C ${x - 46 - off} ${y - 84 - off}, ${x + 46 + off} ${y - 84 - off}, ${x + 16} ${y - R + 3}`;
        g.appendChild(svgEl("path", { d, fill: "none", stroke: color, "stroke-width": strokeW, "stroke-dasharray": dash, opacity, "marker-end": marker }));
        bx = x;
        by = y - 66 - off * 0.65;
      } else if (uniqueFacs.length === 1) {
        const src = state.nodes[uniqueFacs[0]];
        const dx = Number(tgt.x) - Number(src.x), dy = Number(tgt.y) - Number(src.y);
        const dist = Math.hypot(dx, dy) || 1;
        const nx = -dy / dist, ny = dx / dist;
        const curve = 22 + (idx % 3) * 13;
        const cx = (Number(src.x) + Number(tgt.x)) / 2 + nx * curve;
        const cy = (Number(src.y) + Number(tgt.y)) / 2 + ny * curve;
        const sx = Number(src.x) + (dx / dist) * (R + 2), sy = Number(src.y) + (dy / dist) * (R + 2);
        const ex = Number(tgt.x) - (dx / dist) * (R + 5), ey = Number(tgt.y) - (dy / dist) * (R + 5);
        g.appendChild(svgEl("path", { d: `M ${sx} ${sy} Q ${cx} ${cy} ${ex} ${ey}`, fill: "none", stroke: color, "stroke-width": strokeW, "stroke-dasharray": dash, opacity, "marker-end": marker }));
        bx = (sx + 2 * cx + ex) / 4;
        by = (sy + 2 * cy + ey) / 4;
      } else {
        let jx = Number(tgt.x) * 0.42, jy = Number(tgt.y) * 0.42;
        facs.forEach((fn) => {
          jx += Number(fn.x) * (0.58 / facs.length);
          jy += Number(fn.y) * (0.58 / facs.length);
        });
        jx += ((idx % 5) - 2) * 9;
        jy += (((idx * 3) % 5) - 2) * 9;
        uniqueFacs.forEach((fi) => {
          const fn = state.nodes[fi];
          const rep = (e.factors || []).filter((x) => x === fi).length;
          g.appendChild(
            svgEl("line", {
              x1: fn.x,
              y1: fn.y,
              x2: jx,
              y2: jy,
              stroke: "#c9a259",
              "stroke-width": 1.2 + (rep - 1) * 1.1,
              "stroke-dasharray": "3,2",
              opacity: opacity * 0.85,
            })
          );
        });
        const dx = Number(tgt.x) - jx, dy = Number(tgt.y) - jy;
        const dist = Math.hypot(dx, dy) || 1;
        g.appendChild(
          svgEl("line", {
            x1: jx,
            y1: jy,
            x2: Number(tgt.x) - (dx / dist) * (R + 5),
            y2: Number(tgt.y) - (dy / dist) * (R + 5),
            stroke: color,
            "stroke-width": strokeW,
            "stroke-dasharray": dash,
            opacity,
            "marker-end": marker,
          })
        );
        g.appendChild(
          svgEl("polygon", {
            points: `${jx},${jy - 6} ${jx + 6},${jy} ${jx},${jy + 6} ${jx - 6},${jy}`,
            fill: "#241c10",
            stroke: "#c9a259",
            "stroke-width": 1.5,
            opacity,
          })
        );
        bx = jx;
        by = jy - 13;
      }

      if (showBadge) {
        const k = (e.factors || []).length;
        const txt = `${e.sign > 0 ? "+" : (e.sign < 0 ? "-" : "0")}\u00d7${e.mult}${k > 1 ? "^" + k : ""}`;
        g.appendChild(svgEl("rect", { x: bx - 21, y: by - 8, width: 42, height: 15, rx: 3, fill: "#151310", stroke: color, "stroke-width": 0.9, opacity: Math.max(0.38, opacity) }));
        const lbl = svgEl("text", { x: bx, y: by + 3, "text-anchor": "middle", fill: color, "font-size": 9.5, "font-family": "monospace", "font-weight": "700", opacity: Math.max(0.5, opacity) });
        lbl.textContent = txt;
        g.appendChild(lbl);
      }
      edgeLayer.appendChild(g);
    });

    // 2. Wire-mode live tether
    if (state.wireMode && state.wireFactors.length > 0) {
      state.wireFactors.forEach((fi) => {
        const fn = state.nodes[fi];
        if (!fn) return;
        ghostLayer.appendChild(
          svgEl("line", {
            x1: fn.x,
            y1: fn.y,
            x2: state.mouseWorld.x,
            y2: state.mouseWorld.y,
            stroke: "#ff9429",
            "stroke-width": 2,
            "stroke-dasharray": "5,4",
            opacity: 0.9,
          })
        );
      });
    }

    // 3. Ghost Blueprint / Oracle Preview Wires
    if (state.ghostEdits && state.ghostEdits.length > 0) {
      state.ghostEdits.forEach((ge, gIdx) => {
        const tgt = state.nodes[ge.target];
        if (!tgt) return;
        const col = ge.oracle ? "#8ec07c" : "#e9c46a";
        const facs = (ge.factors || []).map((f) => state.nodes[f]).filter(Boolean);
        if (!facs.length) return;
        let jx = Number(tgt.x) * 0.42, jy = Number(tgt.y) * 0.42;
        facs.forEach((fn) => {
          jx += Number(fn.x) * (0.58 / facs.length);
          jy += Number(fn.y) * (0.58 / facs.length);
        });
        jx += ((gIdx % 3) - 1) * 14;
        jy -= 16;
        facs.forEach((fn) => {
          ghostLayer.appendChild(svgEl("line", { x1: fn.x, y1: fn.y, x2: jx, y2: jy, stroke: col, "stroke-width": 2.1, "stroke-dasharray": "5,3" }));
        });
        const dx = Number(tgt.x) - jx, dy = Number(tgt.y) - jy, dist = Math.hypot(dx, dy) || 1;
        ghostLayer.appendChild(
          svgEl("line", {
            x1: jx,
            y1: jy,
            x2: Number(tgt.x) - (dx / dist) * (R + 6),
            y2: Number(tgt.y) - (dy / dist) * (R + 6),
            stroke: col,
            "stroke-width": 2.7,
            "stroke-dasharray": "6,3",
            "marker-end": "url(#arrGhost)",
          })
        );
        ghostLayer.appendChild(svgEl("rect", { x: jx - 28, y: jy - 11, width: 56, height: 17, rx: 3, fill: "#1f180c", stroke: col, "stroke-width": 1.3 }));
        const t = svgEl("text", { x: jx, y: jy + 1, "text-anchor": "middle", fill: col, "font-size": 9.8, "font-family": "monospace", "font-weight": "700" });
        t.textContent = `${ge.sign > 0 ? "+" : (ge.sign < 0 ? "-" : "0")}\u00d7${ge.mult} ${ge.oracle ? "ID" : "NEW"}`;
        ghostLayer.appendChild(t);
      });
    }

    // 4. Nodes (Dull pewter when OFF, warm glowing dual-ring orange when FIRED)
    state.nodes.forEach((nd, i) => {
      const zVal = parseNum(nd.z);
      const uVal = parseNum(nd.u);
      const th = Number(nd.theta ?? 0.5);
      const fired = zVal >= th;
      const isSel = i === state.selectedNode;
      const isCore = coreSet.has(i);
      const nx = Number(nd.x || 0), ny = Number(nd.y || 0);

      const g = svgEl("g", { "data-node-idx": String(i) });
      g.style.cursor = state.wireMode ? "crosshair" : "grab";

      g.onmousedown = (ev) => {
        ev.stopPropagation();
        if (state.wireMode) {
          if (ev.shiftKey || state.wireFactors.length >= 3) {
            commitWireTo(i);
          } else {
            state.wireFactors.push(i);
            updateWirePrompt();
            renderGraph();
          }
          return;
        }
        state.selectedNode = i;
        const wpt = screenToWorld(ev.clientX, ev.clientY);
        state.draggingNode = { idx: i, ox: nx - wpt.x, oy: ny - wpt.y };
        refreshSelectors();
        renderAll();
        scheduleCRTPhysics();
      };
      g.ondblclick = (ev) => {
        ev.stopPropagation();
        if (state.wireMode && state.wireFactors.length > 0) commitWireTo(i);
      };

      if (isCore) {
        g.appendChild(svgEl("circle", { cx: nx, cy: ny, r: R + 10, fill: "none", stroke: "#c9a259", "stroke-width": 1.5, "stroke-dasharray": "4,3", opacity: 0.9 }));
      }
      if (fired) {
        g.appendChild(svgEl("circle", { cx: nx, cy: ny, r: R + 5, fill: "none", stroke: "#ff9429", "stroke-width": 2.4, opacity: 0.92 }));
        g.appendChild(svgEl("circle", { cx: nx, cy: ny, r: R + 7.5, fill: "none", stroke: "#ff8c2b", "stroke-width": 1.2, opacity: 0.35 }));
      }

      const borderCol = fired ? "#ff9429" : (isSel ? "#a69a88" : "#575046");
      const borderW = fired ? 2.8 : (isSel ? 2.2 : 1.5);
      g.appendChild(svgEl("circle", { cx: nx, cy: ny, r: R, fill: fired ? "#1d1208" : "#100e0c", stroke: borderCol, "stroke-width": borderW }));

      const fillR = Math.max(0, Math.min(R - 3, Math.abs(zVal) * (R - 3)));
      if (fillR > 0.5) {
        const fillCol = zVal < 0 ? "rgba(224,90,71,0.34)" : (fired ? "rgba(255,140,43,0.36)" : "rgba(166,154,136,0.22)");
        g.appendChild(svgEl("circle", { cx: nx, cy: ny, r: fillR, fill: fillCol }));
      }
      if (th > 0 && th < 1) {
        g.appendChild(svgEl("circle", { cx: nx, cy: ny, r: th * (R - 3), fill: "none", stroke: fired ? "rgba(255,205,135,0.65)" : "rgba(180,165,140,0.4)", "stroke-width": 1, "stroke-dasharray": "2,2" }));
      }

      const zTxt = svgEl("text", {
        x: nx,
        y: ny + 4,
        "text-anchor": "middle",
        fill: fired ? "#ffd5a1" : (Math.abs(zVal) > 1e-4 ? "#cfc4b2" : "#7b7164"),
        "font-size": 11,
        "font-family": "monospace",
        "font-weight": "700",
      });
      zTxt.textContent = zVal.toFixed(3);
      g.appendChild(zTxt);

      const lTxt = svgEl("text", {
        x: nx,
        y: ny + R + 15,
        "text-anchor": "middle",
        fill: isSel ? "#ffd5a1" : "#cfc4b2",
        "font-size": 11,
        "font-weight": isSel ? "700" : "600",
      });
      lTxt.textContent = `[${i}] ${nd.label}`;
      g.appendChild(lTxt);

      if (Math.abs(uVal) > 1e-12) {
        const bx = nx + R + 22, by = ny - R - 14;
        g.appendChild(svgEl("rect", { x: bx - 16, y: by - 10, width: 50, height: 15, rx: 3, fill: "#2c1808", stroke: "#ff8c2b", "stroke-width": 1 }));
        const ut = svgEl("text", { x: bx + 9, y: by + 1, "text-anchor": "middle", fill: "#ffd5a1", "font-size": 9.5, "font-family": "monospace" });
        ut.textContent = `u=${uVal.toFixed(2)}`;
        g.appendChild(ut);
      }
      nodeLayer.appendChild(g);

      // 5. Left gold z-slider & Right orange u-slider on selected node
      if (isSel && !state.wireMode) {
        const hH = 54;
        const lx = nx - R - 13, ty = ny - hH / 2;
        const zy = ny - Math.max(-1, Math.min(1, zVal)) * (hH / 2);
        const gz = svgEl("g", {});
        gz.style.cursor = "ns-resize";
        gz.appendChild(svgEl("rect", { x: lx - 4, y: ty, width: 8, height: hH, rx: 3, fill: "#14110e", stroke: "#4f4437", "stroke-width": 1 }));
        gz.appendChild(svgEl("line", { x1: lx - 4, y1: ny, x2: lx + 4, y2: ny, stroke: "#6c5f4e", "stroke-width": 1 }));
        gz.appendChild(svgEl("circle", { cx: lx, cy: zy, r: 5.5, fill: "#e9c46a", stroke: "#131210", "stroke-width": 1.2 }));
        const zLab = svgEl("text", { x: lx, y: ty - 4, "text-anchor": "middle", fill: "#e9c46a", "font-size": 9, "font-family": "monospace" });
        zLab.textContent = "z";
        gz.appendChild(zLab);
        gz.onmousedown = (ev) => {
          ev.stopPropagation();
          pushUndo();
          state.draggingHandle = { type: "z", idx: i, centerY: ny, halfH: hH / 2 };
        };
        handleLayer.appendChild(gz);

        const rx = nx + R + 13;
        const uy = ny - Math.max(-1, Math.min(1, uVal / 4.0)) * (hH / 2);
        const gu = svgEl("g", {});
        gu.style.cursor = "ns-resize";
        gu.appendChild(svgEl("rect", { x: rx - 4, y: ty, width: 8, height: hH, rx: 3, fill: "#14110e", stroke: "#4f4437", "stroke-width": 1 }));
        gu.appendChild(svgEl("line", { x1: rx - 4, y1: ny, x2: rx + 4, y2: ny, stroke: "#6c5f4e", "stroke-width": 1 }));
        gu.appendChild(svgEl("circle", { cx: rx, cy: uy, r: 5.5, fill: "#ff8c2b", stroke: "#131210", "stroke-width": 1.2 }));
        const uLab = svgEl("text", { x: rx, y: ty - 4, "text-anchor": "middle", fill: "#ff8c2b", "font-size": 9, "font-family": "monospace" });
        uLab.textContent = "u";
        gu.appendChild(uLab);
        gu.onmousedown = (ev) => {
          ev.stopPropagation();
          pushUndo();
          state.draggingHandle = { type: "u", idx: i, centerY: ny, halfH: hH / 2 };
        };
        handleLayer.appendChild(gu);
      }
    });
  }

  // CRT 1: PHOSPHOR SVG OSCILLOSCOPE
  function renderScope() {
    const svg = $("scopeSvg");
    const leg = $("scopeLegend");
    if (!svg || !leg) return;
    svg.innerHTML = "";
    leg.innerHTML = "";
    const hist = state.history;
    if (!hist || !hist.length) return;

    const W = 560, H = 190, pL = 32, pR = 10, pT = 10, pB = 16;
    const pw = W - pL - pR, ph = H - pT - pB;
    const yMap = (v) => pT + (1 - v) * 0.5 * ph;

    for (let k = 0; k <= 8; k++) {
      const x = pL + (k / 8) * pw;
      svg.appendChild(svgEl("line", { x1: x, y1: pT, x2: x, y2: H - pB, stroke: "rgba(142,192,124,0.08)", "stroke-width": 0.8 }));
    }
    [-1, -0.5, 0, 0.5, 1].forEach((yv) => {
      const yy = yMap(yv);
      svg.appendChild(
        svgEl("line", {
          x1: pL,
          y1: yy,
          x2: W - pR,
          y2: yy,
          stroke: yv === 0 ? "rgba(201,162,89,0.36)" : "rgba(142,192,124,0.1)",
          "stroke-width": yv === 0 ? 1.2 : 0.8,
        })
      );
      const t = svgEl("text", { x: pL - 5, y: yy + 3, "text-anchor": "end", fill: "#7d8a75", "font-size": 9, "font-family": "monospace" });
      t.textContent = yv.toFixed(1);
      svg.appendChild(t);
    });

    const sel = state.nodes[state.selectedNode];
    if (sel) {
      const ty = yMap(Number(sel.theta ?? 0.5));
      svg.appendChild(svgEl("line", { x1: pL, y1: ty, x2: W - pR, y2: ty, stroke: "#ff8c2b", "stroke-width": 1, "stroke-dasharray": "4,3", opacity: 0.78 }));
    }

    const maxShow = Math.min(state.nodes.length, 8);
    const nPts = hist.length;
    for (let i = 0; i < maxShow; i++) {
      const col = TRACE_PALETTE[i % TRACE_PALETTE.length];
      const pts = hist
        .map((row, t) => {
          const arr = Array.isArray(row) ? row : (row.z || []);
          const x = pL + (nPts <= 1 ? 0 : (t / (nPts - 1)) * pw);
          const y = yMap(Math.max(-1, Math.min(1, Number(arr[i] ?? 0))));
          return `${x.toFixed(1)},${y.toFixed(1)}`;
        })
        .join(" ");
      svg.appendChild(
        svgEl("polyline", {
          points: pts,
          fill: "none",
          stroke: col,
          "stroke-width": i === state.selectedNode ? 2.3 : 1.25,
          opacity: i === state.selectedNode ? 1 : 0.65,
        })
      );
      const item = document.createElement("span");
      item.innerHTML = `<span class="sw" style="background:${col}"></span>${escHtml(state.nodes[i]?.label || ("z" + i))}`;
      leg.appendChild(item);
    }
  }

  // CRT 2: CLICKABLE 1D RETURN MAP & 2D BASIN PHASE PORTRAIT
  function renderReturnMap() {
    const svg = $("phaseSvg");
    const rm = state.lastReturnMap;
    if (!svg || !rm) return;
    svg.innerHTML = "";

    const W = 460, H = 190, pL = 40, pR = 148, pT = 12, pB = 22;
    const side = Math.min(W - pL - pR, H - pT - pB);
    const x0 = pL, y0 = pT;
    const mn = rm.x_min, mx = rm.x_max, span = mx - mn || 1;
    const tx = (v) => x0 + ((v - mn) / span) * side;
    const ty = (v) => y0 + (1 - (v - mn) / span) * side;

    svg.appendChild(svgEl("rect", { x: x0, y: y0, width: side, height: side, fill: "rgba(10,14,10,0.6)", stroke: "#3a4236", "stroke-width": 1 }));
    svg.appendChild(svgEl("line", { x1: tx(mn), y1: ty(mn), x2: tx(mx), y2: ty(mx), stroke: "#5d6b57", "stroke-width": 1, "stroke-dasharray": "3,3" }));
    if (rm.theta >= mn && rm.theta <= mx) {
      svg.appendChild(svgEl("line", { x1: x0, y1: ty(rm.theta), x2: x0 + side, y2: ty(rm.theta), stroke: "rgba(255,140,43,0.45)", "stroke-width": 1, "stroke-dasharray": "2,2" }));
    }

    const pts = (rm.xs || []).map((xv, k) => `${tx(xv).toFixed(1)},${ty(Math.max(mn, Math.min(mx, rm.ys[k]))).toFixed(1)}`).join(" ");
    svg.appendChild(svgEl("polyline", { points: pts, fill: "none", stroke: "#8ec07c", "stroke-width": 2.2 }));

    if (rm.cobweb && rm.cobweb.length >= 2) {
      const cpts = rm.cobweb.map((p) => `${tx(Math.max(mn, Math.min(mx, p[0]))).toFixed(1)},${ty(Math.max(mn, Math.min(mx, p[1]))).toFixed(1)}`).join(" ");
      svg.appendChild(svgEl("polyline", { points: cpts, fill: "none", stroke: "#ff8c2b", "stroke-width": 1.25, opacity: 0.9 }));
      svg.appendChild(svgEl("circle", { cx: tx(rm.z_cur), cy: ty(rm.z_cur), r: 3.6, fill: "#ffd5a1", stroke: "#ff8c2b", "stroke-width": 1.2 }));
    }

    (rm.fixed_points || []).forEach((fp) => {
      const cx = tx(fp.x), cy = ty(fp.x);
      if (fp.kind === "STABLE") {
        svg.appendChild(svgEl("circle", { cx, cy, r: 4.2, fill: "#8ec07c", stroke: "#0c0f0c", "stroke-width": 1.2 }));
      } else {
        svg.appendChild(svgEl("circle", { cx, cy, r: 4.6, fill: "#0c0f0c", stroke: "#e9c46a", "stroke-width": 1.8 }));
      }
    });

    const lx = svgEl("text", { x: x0 + side / 2, y: y0 + side + 14, "text-anchor": "middle", fill: "#8e9c86", "font-size": 9.5, "font-family": "monospace" });
    lx.textContent = `Current z[${rm.target_coord}] (${mn.toFixed(1)}..${mx.toFixed(1)})`;
    svg.appendChild(lx);

    const rx = x0 + side + 12;
    const hdr = svgEl("text", { x: rx, y: y0 + 11, fill: "#c9a259", "font-size": 10, "font-family": "monospace", "font-weight": "700" });
    hdr.textContent = `RESTING POINTS`;
    svg.appendChild(hdr);
    (rm.fixed_points || []).slice(0, 6).forEach((fp, k) => {
      const yy = y0 + 28 + k * 17;
      const isSt = fp.kind === "STABLE";
      svg.appendChild(svgEl("circle", { cx: rx + 4, cy: yy - 3, r: 3.5, fill: isSt ? "#8ec07c" : "#0c0f0c", stroke: isSt ? "#8ec07c" : "#e9c46a", "stroke-width": 1.4 }));
      const t = svgEl("text", { x: rx + 13, y: yy, fill: isSt ? "#d6f0cb" : "#f5d98a", "font-size": 10, "font-family": "monospace" });
      t.textContent = `${fp.x.toFixed(4)} ${isSt ? "VALLEY" : "TIPPING"}`;
      svg.appendChild(t);
    });
    const tip = svgEl("text", { x: rx, y: y0 + side - 4, fill: "#7d8a75", "font-size": 9, "font-family": "monospace" });
    tip.textContent = "Click plot to drop z";
    svg.appendChild(tip);

    svg.onclick = (ev) => {
      const pt = svg.createSVGPoint();
      pt.x = ev.clientX;
      pt.y = ev.clientY;
      const p = pt.matrixTransform(svg.getScreenCTM().inverse());
      if (p.x < x0 || p.x > x0 + side || p.y < y0 || p.y > y0 + side) return;
      const xv = Math.max(-0.98, Math.min(0.98, mn + ((p.x - x0) / side) * span));
      const yv = Math.max(-0.98, Math.min(0.98, mn + (1 - (p.y - y0) / side) * span));
      if (ev.shiftKey) {
        $("invTarget").value = String(state.selectedNode);
        $("invZStar").value = yv.toFixed(4);
        switchTab("steer");
        solveInverseOneStep();
      } else {
        pushUndo();
        state.nodes[state.selectedNode].z = xv.toFixed(4);
        state.history.push(state.nodes.map((nd) => parseNum(nd.z)));
        renderAll();
        refreshCRTPhysics();
        toast(`Set z[${state.selectedNode}] = ${xv.toFixed(4)}`);
      }
    };
  }

  function renderPhasePortrait() {
    const svg = $("phaseSvg");
    const pp = state.lastPhase;
    if (!svg || !pp) return;
    svg.innerHTML = "";

    const W = 460, H = 190, pL = 40, pR = 148, pT = 12, pB = 22;
    const side = Math.min(W - pL - pR, H - pT - pB);
    const x0 = pL, y0 = pT;
    const mn = pp.x_min, mx = pp.x_max, span = mx - mn || 1;
    const tx = (v) => x0 + ((v - mn) / span) * side;
    const ty = (v) => y0 + (1 - (v - mn) / span) * side;

    const gN = pp.b_grid || 20;
    const cw = side / gN;
    for (let r = 0; r < gN; r++) {
      for (let c = 0; c < gN; c++) {
        const code = pp.basins[r][c] || 0;
        svg.appendChild(svgEl("rect", { x: x0 + c * cw, y: y0 + (gN - 1 - r) * cw, width: cw + 0.5, height: cw + 0.5, fill: BASIN_FILL[code] || BASIN_FILL[0] }));
      }
    }
    svg.appendChild(svgEl("rect", { x: x0, y: y0, width: side, height: side, fill: "none", stroke: "#4a5445", "stroke-width": 1 }));
    (pp.vectors || []).forEach(([vx, vy, dx, dy]) => {
      const mag = Math.hypot(dx, dy);
      if (mag < 1e-4) return;
      const sc = Math.min(0.065, mag * 0.22) / mag;
      svg.appendChild(svgEl("line", { x1: tx(vx), y1: ty(vy), x2: tx(vx + dx * sc), y2: ty(vy + dy * sc), stroke: "rgba(236,227,211,0.45)", "stroke-width": 1 }));
    });
    if (pp.traj && pp.traj.length >= 2) {
      const pts = pp.traj.map((p) => `${tx(Math.max(mn, Math.min(mx, p[0]))).toFixed(1)},${ty(Math.max(mn, Math.min(mx, p[1]))).toFixed(1)}`).join(" ");
      svg.appendChild(svgEl("polyline", { points: pts, fill: "none", stroke: "#ffd5a1", "stroke-width": 1.8 }));
      svg.appendChild(svgEl("circle", { cx: tx(pp.z_cur[0]), cy: ty(pp.z_cur[1]), r: 4, fill: "#ff8c2b", stroke: "#100d0a", "stroke-width": 1.2 }));
    }

    const rx = x0 + side + 12;
    const legItems = [
      ["#8ec07c", `${pp.label_x} wins`],
      ["#ff8c2b", `${pp.label_y} wins`],
      ["#e9c46a", "Both active"],
      ["#4f574b", "Rest (0, 0)"],
    ];
    const hdr = svgEl("text", { x: rx, y: y0 + 11, fill: "#c9a259", "font-size": 10, "font-family": "monospace", "font-weight": "700" });
    hdr.textContent = "OUTCOME BASINS";
    svg.appendChild(hdr);
    legItems.forEach(([col, txt], k) => {
      const yy = y0 + 28 + k * 18;
      svg.appendChild(svgEl("rect", { x: rx, y: yy - 8, width: 9, height: 9, rx: 1, fill: col }));
      const t = svgEl("text", { x: rx + 14, y: yy, fill: "#cfc4b2", "font-size": 10, "font-family": "monospace" });
      t.textContent = txt;
      svg.appendChild(t);
    });

    svg.onclick = (ev) => {
      const pt = svg.createSVGPoint();
      pt.x = ev.clientX;
      pt.y = ev.clientY;
      const p = pt.matrixTransform(svg.getScreenCTM().inverse());
      if (p.x < x0 || p.x > x0 + side || p.y < y0 || p.y > y0 + side) return;
      const xv = Math.max(-0.95, Math.min(0.95, mn + ((p.x - x0) / side) * span));
      const yv = Math.max(-0.95, Math.min(0.95, mn + (1 - (p.y - y0) / side) * span));
      pushUndo();
      state.nodes[pp.coord_x].z = xv.toFixed(4);
      state.nodes[pp.coord_y].z = yv.toFixed(4);
      state.history.push(state.nodes.map((nd) => parseNum(nd.z)));
      renderAll();
      refreshCRTPhysics();
      toast(`Set (${pp.label_x}=${xv.toFixed(3)}, ${pp.label_y}=${yv.toFixed(3)})`);
    };
  }

  // RIGHT RACK: BALANCE / EQUATION TAB (ZERO RAW JSON)
  function renderEquationTab() {
    const i = state.selectedNode;
    const nd = state.nodes[i];
    if (!nd) return;
    const zv = parseNum(nd.z);
    const th = Number(nd.theta ?? 0.5);
    const fired = zv >= th;

    $("selNodeTitle").textContent = `Node [${i}] · ${nd.label}`;
    $("nixZ").textContent = (zv >= 0 ? " " : "") + zv.toFixed(4);
    $("lblZFrac").textContent = String(nd.z);
    $("lblFired").textContent = fired ? `FIRED (>= ${th.toFixed(2)})` : `QUIET (< ${th.toFixed(2)})`;
    $("lblFired").style.color = fired ? "var(--sage)" : "var(--muted)";

    $("edLabel").value = nd.label;
    $("edRole").value = nd.role || "relay";
    $("edZ").value = nd.z;
    $("edU").value = nd.u;
    $("edTheta").value = th;
    $("rngU").value = Math.max(-4, Math.min(4, parseNum(nd.u)));

    const nr = state.lastStep && state.lastStep.node_readout ? state.lastStep.node_readout[i] : null;
    const eq = $("eqPlate");
    const led = $("readoutLedger");
    if (!nr) {
      eq.innerHTML =
        `<div class="eq-num">Outside Push u + Wire Gain g &middot; (Green Pushes &minus; Red Pulls)</div>` +
        `<div class="eq-den">Resting Drag g<sub>L</sub> + |u| + g &middot; (All Connected Wires &amp; Brakes)</div>` +
        `<div class="eq-res"><span>Click Step [.] to inspect live force balance</span><span></span></div>`;
      led.innerHTML = "";
    } else {
      eq.innerHTML =
        `<div class="eq-num"><span style="color:var(--nixie-hot)">${nr.u_float.toFixed(3)}</span> + g&middot;(<span style="color:var(--sage)">${nr.N_pos.toFixed(3)}</span> &minus; <span style="color:var(--vermilion)">${nr.N_neg.toFixed(3)}</span>) = <b>${nr.num_total.toFixed(4)}</b></div>` +
        `<div class="eq-den">${nr.g_l_float.toFixed(2)} + ${Math.abs(nr.u_float).toFixed(3)} + g&middot;(<span style="color:var(--sage)">${nr.N_pos.toFixed(3)}</span> + <span style="color:var(--vermilion)">${nr.N_neg.toFixed(3)}</span> + <span style="color:var(--nixie)">${nr.D_zero.toFixed(3)}</span>) = <b>${nr.den_total.toFixed(4)}</b></div>` +
        `<div class="eq-res"><span>Ratio = ${nr.y_float.toFixed(5)}</span><span>Next z = ${nr.z_float.toFixed(5)}</span></div>`;

      led.innerHTML =
        `<div class="m-row"><span class="m-k">Exact Accounting Error</span><span class="m-v" style="color:var(--sage)">${escHtml(nr.force_balance_residual)}/1 (Exact Zero)</span></div>` +
        `<div class="m-row"><span class="m-k">32-Bit Hardware Drift</span><span class="m-v">${nr.f32_err.toExponential(2)}</span></div>` +
        `<div class="m-row"><span class="m-k">Sensitivity 1/(g<sub>L</sub>+gD)</span><span class="m-v">${nr.lipschitz_pos.toFixed(4)}</span></div>` +
        `<div class="m-row"><span class="m-k">Safe Perturbation Margin</span><span class="m-v">&le; ${nr.eps_u_tube.toFixed(4)}</span></div>` +
        `<div class="m-row"><span class="m-k">Standing Power</span><span class="m-v">${Number(nr.joule_watts || 0).toFixed(6)} W</span></div>`;
    }

    const box = $("edgeListBox");
    box.innerHTML = "";
    const inc = state.edges.map((e, idx) => ({ e, idx })).filter((x) => x.e.target === i);
    $("lblEdgeCount").textContent = `${inc.length} incoming`;
    if (!inc.length) {
      box.innerHTML = `<div style="font-size:11px;color:var(--muted)">No incoming wires (pure input or standalone node).</div>`;
    } else {
      inc.forEach(({ e, idx }) => {
        const row = document.createElement("div");
        const isMuted = state.mutedEdges.has(idx);
        row.className = "edge-chip" + (isMuted ? " muted" : "");
        const cls = e.sign > 0 ? "pos" : (e.sign < 0 ? "neg" : "shunt");
        const sl = e.sign > 0 ? "+1 Push" : (e.sign < 0 ? "-1 Pull" : "0 Brake");
        const fNames = (e.factors || []).map((fi) => state.nodes[fi]?.label || ("z" + fi)).join(" \u00d7 ");
        row.innerHTML =
          `<span><span class="stag ${cls}">${sl}</span> \u00d7${e.mult} from <b>${escHtml(fNames)}</b></span>` +
          `<span style="display:flex;gap:2px">` +
          `<button class="sm" data-a="dec">-</button>` +
          `<button class="sm" data-a="inc">+</button>` +
          `<button class="sm" data-a="mute">${isMuted ? "On" : "Mute"}</button>` +
          `<button class="sm red-btn" data-a="del">\u00d7</button></span>`;
        row.querySelector('[data-a="dec"]').onclick = () => {
          if (e.mult > 1) { pushUndo(); e.mult--; renderAll(); runInspect(); scheduleCRTPhysics(); }
        };
        row.querySelector('[data-a="inc"]').onclick = () => {
          pushUndo(); e.mult++; renderAll(); runInspect(); scheduleCRTPhysics();
        };
        row.querySelector('[data-a="mute"]').onclick = () => {
          pushUndo();
          if (state.mutedEdges.has(idx)) state.mutedEdges.delete(idx); else state.mutedEdges.add(idx);
          renderAll(); scheduleCRTPhysics();
        };
        row.querySelector('[data-a="del"]').onclick = () => {
          pushUndo(); state.edges.splice(idx, 1); state.mutedEdges.clear(); renderAll(); runInspect(); scheduleCRTPhysics();
        };
        box.appendChild(row);
      });
    }
  }

  function renderAuditGauges() {
    const el = $("auditGauges");
    const d = state.lastInspect;
    if (!el) return;
    if (!d) {
      el.innerHTML = `<div style="font-size:11px;color:var(--muted)">Click Run Check (or Certify Memories) to audit self-sustaining latches and fan-out load.</div>`;
      return;
    }
    const cores = (d.dark_cores && d.dark_cores.persistent_coords) || [];
    const coreNames = cores.map((ci) => `[${ci}] ${state.nodes[ci]?.label || ""}`).join(", ") || "None (drains to 0 in dark)";
    let html =
      `<div class="${d.nonnegative_pure ? "cert-plaque" : "wall-plaque"}" style="margin-top:0">` +
      `<b>${d.nonnegative_pure ? "ALL-POSITIVE CIRCUIT (0 Negative Wires)" : "SIGNED CIRCUIT (Contains -1 Pull Wires)"}</b>` +
      `<div style="font-size:10.5px;margin-top:3px">Self-Sustaining Memories: <b>${escHtml(coreNames)}</b></div>` +
      `<div style="font-size:10.5px;margin-top:2px">Strongest Wire Weight: <b>\u00d7${d.max_mult}</b> ${d.max_mult <= 8 ? "(within hardware budget \u2264 8)" : "(exceeds \u00d78 hardware ceiling)"}</div>` +
      `</div>`;
    if (d.fanout_audit) {
      const f = d.fanout_audit;
      html += `<div class="m-row"><span class="m-k">Downstream Read Load</span><span class="m-v" style="color:${f.safe ? "var(--sage)" : "var(--vermilion)"}">${f.total_backload.toFixed(3)} / ${f.budget_ceiling.toFixed(3)} (${f.safe ? "SAFE" : "OVERLOADED!"})</span></div>`;
    }
    html += renderReceiptDetails(d, "View Exact Inspection Receipt");
    el.innerHTML = html;
  }

  function refreshSelectors() {
    const opts = state.nodes.map((nd, i) => `<option value="${i}">[${i}] ${escHtml(nd.label)}</option>`).join("");
    const optNone = `<option value="-1">(None)</option>` + opts;
    ["qF1", "invTarget", "synTarget", "bpttTarget", "selPhaseY", "stressTargetCoord", "stressStrainCoord"].forEach((id) => {
      const el = $(id);
      if (!el) return;
      const cur = el.value;
      el.innerHTML = opts;
      if (cur !== "" && Number(cur) < state.nodes.length) el.value = cur;
    });
    ["qF2", "synGate", "synRelay", "stressCueCoord", "stressScarCoord"].forEach((id) => {
      const el = $(id);
      if (!el) return;
      const cur = el.value;
      el.innerHTML = optNone;
      if (cur !== "" && Number(cur) < state.nodes.length) el.value = cur;
    });
    if (state.selectedNode >= state.nodes.length) state.selectedNode = Math.max(0, state.nodes.length - 1);
    if (state.phaseY >= state.nodes.length) state.phaseY = state.nodes.length > 1 ? 1 : 0;
    if ($("selPhaseY")) $("selPhaseY").value = String(state.phaseY);
  }

  function renderAll() {
    if ($("nixTick")) $("nixTick").textContent = String(state.tick).padStart(4, "0");
    if (!IS_READOUTS_VIEW) {
      renderGraph();
      broadcastSync();
    } else if (!suppressSync) {
      sendRemoteCmd("set_nodes_edges", { nodes: state.nodes, edges: state.edges, muted: Array.from(state.mutedEdges) });
    }
    renderScope();
    renderEquationTab();
    renderAuditGauges();
  }

  function scheduleCRTPhysics() {
    clearTimeout(crtTimer);
    crtTimer = setTimeout(refreshCRTPhysics, 90);
  }

  async function refreshCRTPhysics() {
    if (!state.nodes.length) return;
    try {
      if (state.crtMode === "return") {
        state.lastReturnMap = await postJson("/api/return_map", graphPayload({
          target_coord: state.selectedNode,
          nonnegative_only: $("chkPosZoom").checked,
        }));
        renderReturnMap();
      } else {
        const iy = state.phaseY === state.selectedNode ? ((state.selectedNode + 1) % state.nodes.length) : state.phaseY;
        state.phaseY = iy;
        state.lastPhase = await postJson("/api/phase_portrait", graphPayload({
          coord_x: state.selectedNode,
          coord_y: iy,
          nonnegative_only: $("chkPosZoom").checked,
        }));
        renderPhasePortrait();
      }
      broadcastSync();
    } catch (_) {}
  }

  function setCrtMode(mode, triggerFetch = true) {
    state.crtMode = mode;
    $("btnModeReturn").classList.toggle("active-toggle", mode === "return");
    $("btnModePhase").classList.toggle("active-toggle", mode === "phase");
    $("selPhaseY").style.display = mode === "phase" ? "inline-block" : "none";
    $("lblCrtTitle").textContent = mode === "phase" ? "2D Outcome Basins" : "Next-Step Map · F(z) vs z";
    if (triggerFetch) refreshCRTPhysics();
  }

  async function runInspect() {
    if (!state.nodes.length) return;
    try {
      const res = await postJson("/api/inspect", graphPayload({ selected_node: state.selectedNode }));
      state.lastInspect = res;
      $("lampCone").className = "lamp " + (res.nonnegative_pure ? "sage" : "amber");
      $("txtCone").textContent = res.nonnegative_pure ? "s\u2208{0,+1}" : "Signed";
      renderAuditGauges();
      if (!IS_READOUTS_VIEW) renderGraph();
      broadcastSync();
    } catch (_) {}
  }

  async function doSteps(nSteps = 1, saveUndo = true, worldRule = null) {
    if (!state.nodes.length) return;
    if (saveUndo) pushUndo();
    try {
      const body = graphPayload({ steps: nSteps });
      if (worldRule) body.world_rule = worldRule;
      const res = await postJson("/api/step", body);
      state.lastStep = res;
      res.z_exact_str.forEach((zs, i) => { if (state.nodes[i]) state.nodes[i].z = zs; });
      if (worldRule && res.u_final_str) {
        res.u_final_str.forEach((us, i) => { if (state.nodes[i]) state.nodes[i].u = us; });
      }
      (res.history || []).forEach((h) => state.history.push(h.z));
      if (state.history.length > 130) state.history = state.history.slice(-130);
      state.tick += nSteps;

      const okRes = res.max_force_balance_residual === "0";
      $("lampRes").className = "lamp " + (okRes ? "sage" : "amber");
      $("txtRes").textContent = `RES ${res.max_force_balance_residual}/1`;
      if (res.total_joule_watts !== undefined) {
        const p2 = res.passive_2rail_circuit !== false;
        $("lampPower").className = "lamp " + (p2 ? "sage" : "amber");
        $("txtPower").textContent = `${Number(res.total_joule_watts).toFixed(4)} W`;
      }
      renderAll();
      if (!state.running) refreshCRTPhysics();
      return res;
    } catch (err) {
      stopRun();
      toast("Step error: " + err.message);
      return null;
    }
  }

  function stopRun() {
    state.running = false;
    clearInterval(state.runTimer);
    state.runTimer = null;
    $("btnRun").textContent = "Run";
    $("btnRun").classList.remove("red-btn");
  }

  function toggleRun() {
    if (state.running) { stopRun(); refreshCRTPhysics(); return; }
    state.running = true;
    $("btnRun").textContent = "Stop";
    $("btnRun").classList.add("red-btn");
    const ms = Number($("selHz").value) || 160;
    let busy = false;
    state.runTimer = setInterval(async () => {
      if (busy) return;
      busy = true;
      await doSteps(1, false);
      busy = false;
    }, ms);
  }

  async function runProbe(pr) {
    pushUndo();
    if (pr.z) {
      pr.z.forEach((v, i) => { if (state.nodes[i]) state.nodes[i].z = String(v); });
      state.history.push(state.nodes.map((nd) => parseNum(nd.z)));
    }
    if (pr.u) {
      pr.u.forEach((v, i) => { if (state.nodes[i]) state.nodes[i].u = String(v); });
    }
    if (pr.steps && pr.steps > 0) {
      await doSteps(pr.steps, false, pr.world_rule || null);
      if (pr.clear_u_after) {
        state.nodes.forEach((nd) => { nd.u = "0"; });
        renderAll();
        refreshCRTPhysics();
      }
    } else {
      renderAll();
      refreshCRTPhysics();
    }
    toast(pr.label || "Applied probe");
  }

  function loadPreset(preset) {
    if (!preset) return;
    stopRun();
    exitWireMode();
    state.ghostEdits = null;
    $("ghostBar").classList.remove("show");
    state.curtainOverlay = false;
    $("curtainOverlay").classList.remove("show");

    state.activePreset = preset;
    state.activePresetId = preset.id;
    state.guideStepIdx = 0;
    state.nodes = JSON.parse(JSON.stringify(preset.nodes || []));
    state.edges = JSON.parse(JSON.stringify(preset.edges || []));
    state.mutedEdges = new Set();
    state.selectedNode = 0;
    state.phaseY = state.nodes.length > 1 ? 1 : 0;
    state.tick = 0;
    state.undoStack = [];
    state.redoStack = [];
    state.lastStep = null;
    state.lastInspect = null;
    state.lastInvSol = null;
    if ($("btnApplyInv")) $("btnApplyInv").disabled = true;

    const r = preset.rate !== undefined ? Number(preset.rate) : 1.0;
    $("rngRate").value = r.toFixed(2);
    $("lblRate").textContent = r.toFixed(2);
    $("selSched").value = preset.schedule || "jacobi";
    $("lawBannerText").innerHTML = `<b>${escHtml(preset.category || "Circuit")} &middot; ${escHtml(preset.title || preset.id)}:</b> ${escHtml(preset.law_summary || "")}`;
    state.history = [state.nodes.map((nd) => parseNum(nd.z))];

    if (preset.id === "mutual_strain_competition" || preset.id === "directed_wire_backload" || preset.id === "tpl_two_choice_fork") {
      setCrtMode("phase", false);
    } else {
      setCrtMode("return", false);
    }

    const ps = $("probeStrip");
    ps.innerHTML = "";
    (preset.probes || []).slice(0, 5).forEach((pr) => {
      const b = document.createElement("button");
      b.textContent = "\u25b6 " + pr.label;
      b.onclick = () => runProbe(pr);
      ps.appendChild(b);
    });
    const hint = document.createElement("span");
    hint.className = "hint-chip";
    hint.textContent = "Dbl-click: +Node · Wheel on wire: strength · Click wire: push/brake · Drag side rails: z / u";
    ps.appendChild(hint);

    refreshSelectors();
    const actIdx = state.nodes.findIndex((nd) => nd.role === "action");
    if ($("stressTargetCoord")) $("stressTargetCoord").value = String(actIdx >= 0 ? actIdx : Math.max(0, state.nodes.length - 1));
    const strIdx = state.nodes.findIndex((nd) => /strain|pain|hazard|shock|overload/i.test(nd.label));
    if ($("stressStrainCoord")) $("stressStrainCoord").value = String(strIdx >= 0 ? strIdx : 0);

    renderPresetDrawer();
    renderGuideDrawer();
    fitCamera();
    renderAll();
    runInspect();
    refreshCRTPhysics();
    $("presetDrawer").classList.remove("open");
  }

  // STEER TAB HANDLERS (VISUAL PLAQUES + RECEIPT TOGGLES)
  async function solveInverseOneStep() {
    try {
      const tgt = Number($("invTarget").value || 0);
      const res = await postJson("/api/invert", graphPayload({
        target_coord: tgt,
        z_target: $("invZStar").value.trim(),
        nonnegative_only: $("invPosOnly").checked,
      }));
      state.lastInvSol = res;
      $("btnApplyInv").disabled = !res.feasible;
      const out = $("invVisualOut");
      if (res.feasible) {
        out.innerHTML =
          `<div class="cert-plaque">` +
          `<div style="display:flex;justify-content:space-between"><b>EXACT OUTSIDE PUSH FOUND</b><span>Error = ${escHtml(res.exact_residual_str)}</span></div>` +
          `<div style="margin:6px 0;display:flex;align-items:center;gap:8px">` +
          `<div class="nixie-tube nixie-sm"><span class="nixie-digits">u* = ${res.u_float >= 0 ? "+" : ""}${res.u_float.toFixed(4)}</span></div>` +
          `<span style="font-size:10.5px">Exact fraction: <b>${escHtml(res.u_exact_str)}</b></span></div>` +
          `<div style="font-size:10.5px;color:var(--muted)">Next-tick level lands at ${res.verified_z_next.toFixed(5)}</div>` +
          `</div>` + renderReceiptDetails(res, "View Exact Preimage Receipt");
      } else {
        const isConeWall = res.certificate === "NONNEGATIVE_ERASE_SIGN_WALL";
        out.innerHTML =
          `<div class="wall-plaque">` +
          `<b>IMPOSSIBLE WITHOUT A BRAKE (${escHtml(res.certificate)})</b>` +
          `<div style="font-size:10.5px;margin-top:4px;line-height:1.4">${
            isConeWall
              ? `Reaching that lower level in 1 step would require a negative pull (u* = ${Number(res.u_signed_float || 0).toFixed(3)} < 0). In an all-positive system, add an orange divisive brake node instead!`
              : "Desired level lies outside the bounded (-1, 1) physical range."
          }</div>` +
          (isConeWall ? `<button class="sm hot" id="btnAddEraseBrake" style="margin-top:6px">+ Add Orange Reset Brake Node Automatically</button>` : "") +
          `</div>` + renderReceiptDetails(res, "View Refusal Certificate");
        const b = $("btnAddEraseBrake");
        if (b) {
          b.onclick = () => {
            pushUndo();
            const tNd = state.nodes[tgt];
            const newIdx = state.nodes.length;
            state.nodes.push({ label: "Reset_Brake", role: "context", x: Number(tNd.x) + 155, y: Number(tNd.y) - 70, z: "0", u: "1.5", theta: 0.5 });
            state.edges.push({ target: tgt, sign: 0, mult: 4, factors: [newIdx] });
            state.history.forEach((r) => r.push(0));
            refreshSelectors(); fitCamera(); renderAll(); runInspect(); refreshCRTPhysics();
            toast("Added Orange Reset Brake node — click Step to watch it damp the target cleanly!");
          };
        }
      }
    } catch (err) {
      $("invVisualOut").innerHTML = `<div class="wall-plaque">${escHtml(err.message)}</div>`;
    }
  }

  async function runSynthesizeRepair() {
    try {
      const res = await postJson("/api/synthesize", graphPayload({
        target_coord: Number($("synTarget").value || 0),
        direction: $("synDir").value,
        threshold: $("synTheta").value.trim(),
        gate_coord: Number($("synGate").value),
        relay_coord: Number($("synRelay").value),
        upstream_src: -1,
        steps: Number($("synSteps").value || 3),
        protect_gate_zero: $("synProt").checked,
        test_aliasing: false,
      }));
      const out = $("synVisualOut");
      if (res.status !== "SOLVED") {
        state.ghostEdits = null;
        $("ghostBar").classList.remove("show");
        renderGraph();
        out.innerHTML = `<div class="wall-plaque"><b>CONTEXT ALIASING / CAPACITY WALL (${escHtml(res.certificate || res.status)})</b><div style="font-size:10.5px;margin-top:3px">Two conflicting goals share identical inputs — add a distinguishing context node first.</div></div>` + renderReceiptDetails(res);
        return;
      }
      const flat = [];
      (res.applied_edits || []).forEach((ed) => {
        if (ed.terms) ed.terms.forEach((t) => flat.push(Object.assign({ stage: ed.stage }, t)));
        else flat.push(ed);
      });
      state.ghostEdits = flat;
      $("ghostLabel").textContent = `Repair Preview: ${flat.length} wire(s) · Off-Context Side-Effect = ${Number(res.max_protected_collateral || 0).toFixed(4)}`;
      $("ghostBar").classList.toggle("show", flat.length > 0);
      renderGraph();

      const rows = flat.map((e) => `<div class="m-row"><span class="m-k">${escHtml(e.stage || "Wire")}</span><span class="m-v">(${e.sign > 0 ? "+1" : e.sign}, \u00d7${e.mult}, (${(e.factors || []).join(",")})) &rarr; [${e.target}]</span></div>`).join("");
      out.innerHTML =
        `<div class="cert-plaque"><b>ZERO-SIDE-EFFECT REPAIR READY</b>` +
        `<div style="font-size:10.5px;margin-top:3px">${rows || "Goal is already satisfied with zero new wires."}</div>` +
        (flat.length ? `<div style="font-size:10px;color:var(--nixie-hot);margin-top:4px">Gold dashed preview drawn on bench — click <b>Apply to Bench</b> at top-right of canvas to keep it!</div>` : "") +
        `</div>` + renderReceiptDetails(res, "View Synthesis Certificate");
    } catch (err) {
      $("synVisualOut").innerHTML = `<div class="wall-plaque">${escHtml(err.message)}</div>`;
    }
  }

  async function runBpttTable() {
    try {
      const res = await postJson("/api/bptt", graphPayload({
        target_coord: Number($("bpttTarget").value || 0),
        horizon: 4,
      }));
      let html = `<div class="cert-plaque"><b>4-TICK UPSTREAM SENSITIVITY MAP</b><div style="font-size:10.5px;margin-top:2px">Final level z[${res.target_coord}] = <b>${Number(res.z_final).toFixed(5)}</b> (green = pushing raises target; red = pushing lowers target)</div></div>`;
      html += `<table class="bptt"><tr><th>Tick</th>` + (res.node_labels || []).map((lb, i) => `<th>[${i}] ${escHtml(String(lb).slice(0, 7))}</th>`).join("") + `</tr>`;
      (res.grad_u || []).forEach((row, t) => {
        html += `<tr><th>t=${t}</th>` + row.map((v) => {
          const a = Math.min(0.65, Math.abs(v) * 1.4);
          const bg = v > 1e-4 ? `rgba(142,192,124,${a.toFixed(2)})` : (v < -1e-4 ? `rgba(224,90,71,${a.toFixed(2)})` : "transparent");
          return `<td style="background:${bg}">${Number(v).toFixed(3)}</td>`;
        }).join("") + `</tr>`;
      });
      html += `</table>` + renderReceiptDetails(res, "View Exact Jacobian Receipt");
      $("steerOut").innerHTML = html;
    } catch (err) {
      $("steerOut").innerHTML = `<div class="wall-plaque">${escHtml(err.message)}</div>`;
    }
  }

  async function runSafetyCard() {
    try {
      const res = await postJson("/api/causal_safety", graphPayload({ mode: "safety_receipt", circuit_name: state.activePresetId || "bench" }));
      const cl = (res.dossier && res.dossier.claims) || {};
      const tp = (res.dossier && res.dossier.topology) || {};
      $("steerOut").innerHTML =
        `<div class="${res.status === "CERTIFIED" ? "cert-plaque" : "wall-plaque"}">` +
        `<b>SAFETY CERTIFICATE: ${escHtml(res.status)}</b>` +
        `<div class="m-row"><span class="m-k">All-Positive Circuit</span><span class="m-v">${tp.pure_nonnegative_certified ? "YES (Bounded [0, 1))" : "Signed (-1, 1)"}</span></div>` +
        `<div class="m-row"><span class="m-k">Dark Standby Power</span><span class="m-v">${escHtml(cl.dark_rest_kirchhoff_watts_exact)} W</span></div>` +
        `<div class="m-row"><span class="m-k">Receipt SHA-256</span><span class="m-v">${escHtml(String(res.receipt_sha256 || "").slice(0, 16))}...</span></div>` +
        `</div>` + renderReceiptDetails(res, "View Full Safety Dossier");
    } catch (err) {
      $("steerOut").innerHTML = `<div class="wall-plaque">${escHtml(err.message)}</div>`;
    }
  }

  // STRESS-RECOVERY TAB HANDLERS (INLINE SVG SPARKLINES + HUMAN CARDS)
  function renderStressTimeSvg(res) {
    const tSer = res.target_state_series || [];
    if (tSer.length < 2) return "";
    const W = 340, H = 116, pL = 28, pR = 10, pT = 15, pB = 18;
    const pw = W - pL - pR, ph = H - pT - pB;
    const tx = (k) => pL + (k / (tSer.length - 1)) * pw;
    const ty = (v) => pT + (1 - Math.max(0, Math.min(1, Number(v) || 0))) * ph;
    const pt = res.phase_ticks || { calm: 3, strain: 6, clear: 6 };
    const xS0 = tx(pt.calm), xS1 = tx(pt.calm + pt.strain);
    const poly = (arr) => arr.map((v, k) => `${tx(k).toFixed(1)},${ty(v).toFixed(1)}`).join(" ");
    return (
      `<svg viewBox="0 0 ${W} ${H}" style="width:100%;height:116px;background:#0d100c;border:1px solid var(--border);border-radius:3px;margin:6px 0">` +
      `<rect x="${pL}" y="${pT}" width="${(xS0 - pL).toFixed(1)}" height="${ph}" fill="rgba(125,166,153,0.08)" />` +
      `<rect x="${xS0.toFixed(1)}" y="${pT}" width="${(xS1 - xS0).toFixed(1)}" height="${ph}" fill="rgba(255,140,43,0.14)" />` +
      `<line x1="${xS0.toFixed(1)}" y1="${pT}" x2="${xS0.toFixed(1)}" y2="${H - pB}" stroke="#6a5a44" stroke-dasharray="2,2" />` +
      `<line x1="${xS1.toFixed(1)}" y1="${pT}" x2="${xS1.toFixed(1)}" y2="${H - pB}" stroke="#6a5a44" stroke-dasharray="2,2" />` +
      `<text x="${(pL + xS0) / 2}" y="11" text-anchor="middle" fill="#8d9b94" font-size="8.5" font-family="monospace">1. CALM</text>` +
      `<text x="${(xS0 + xS1) / 2}" y="11" text-anchor="middle" fill="#ffb870" font-size="8.5" font-family="monospace">2. STRAIN</text>` +
      `<text x="${(xS1 + W - pR) / 2}" y="11" text-anchor="middle" fill="#9b8e7b" font-size="8.5" font-family="monospace">3. RECOVERY</text>` +
      `<polyline points="${poly(tSer)}" fill="none" stroke="#ff8c2b" stroke-width="2.2" />` +
      `<text x="${pL + 4}" y="${H - 4}" fill="#ff8c2b" font-size="8.5" font-family="monospace">Vital Output z[${res.target_coord}]</text>` +
      `</svg>`
    );
  }

  function renderHeadroomSvg(res) {
    const lived = res.lived_curve || [];
    const birth = res.birth_baseline_curve || [];
    if (lived.length < 2) return "";
    const W = 340, H = 116, pL = 28, pR = 10, pT = 14, pB = 18;
    const pw = W - pL - pR, ph = H - pT - pB;
    const maxD = Math.max(0.82, Number(lived[lived.length - 1].d_load || 0.82));
    const tx = (d) => pL + (Math.max(0, Math.min(maxD, d)) / maxD) * pw;
    const ty = (v) => pT + (1 - Math.max(-0.1, Math.min(1, v)) / 1.1) * ph;
    const xRim = tx(res.saddle_node_rim_float || 6 / 11);
    const pts = (arr) => arr.map((p) => `${tx(p.d_load).toFixed(1)},${ty(p.net_response).toFixed(1)}`).join(" ");
    const sep = res.care_vs_control_separation;
    const ctrl = sep && sep.control_section ? sep.control_section.lived_curve : null;
    return (
      `<svg viewBox="0 0 ${W} ${H}" style="width:100%;height:116px;background:#0d100c;border:1px solid var(--border);border-radius:3px;margin:6px 0">` +
      `<line x1="${xRim.toFixed(1)}" y1="${pT}" x2="${xRim.toFixed(1)}" y2="${H - pB}" stroke="#e9c46a" stroke-width="1.2" stroke-dasharray="3,2" />` +
      `<text x="${xRim.toFixed(1)}" y="10" text-anchor="middle" fill="#e9c46a" font-size="8.5" font-family="monospace">TIPPING RIM (0.545)</text>` +
      (birth.length ? `<polyline points="${pts(birth)}" fill="none" stroke="#8d8170" stroke-width="1.2" stroke-dasharray="3,2" />` : "") +
      (ctrl ? `<polyline points="${pts(ctrl)}" fill="none" stroke="#e05a47" stroke-width="1.9" />` : "") +
      `<polyline points="${pts(lived)}" fill="none" stroke="#8ec07c" stroke-width="2.2" />` +
      `<text x="${pL + 3}" y="${H - 4}" fill="#8ec07c" font-size="8.5" font-family="monospace">Healthy Curve</text>` +
      (ctrl ? `<text x="${pL + 96}" y="${H - 4}" fill="#e05a47" font-size="8.5" font-family="monospace">Scarred Curve</text>` : "") +
      `<text x="${W - pR}" y="${H - 4}" text-anchor="end" fill="#8d8170" font-size="8.5" font-family="monospace">External Strain &rarr;</text>` +
      `</svg>`
    );
  }

  async function runStressMode(mode) {
    try {
      const res = await postJson("/api/strain_trajectory", graphPayload({
        mode,
        target_coord: Number($("stressTargetCoord").value || 0),
        strain_coord: Number($("stressStrainCoord").value || 0),
        cue_coord: Number($("stressCueCoord").value),
        scar_coord: Number($("stressScarCoord").value),
        strain_amp: $("stressAmp").value.trim() || "3/2",
      }));
      const out = $("stressVisualOut");
      if (mode === "time_stress_test") {
        const good = res.stress_regime === "STRUCTURED_CONVERGENT_ADAPTER";
        out.innerHTML =
          `<div class="${good ? "cert-plaque" : "wall-plaque"}"><b>${escHtml(res.stress_regime.replace(/_/g, " "))}</b><div style="font-size:10.5px;margin-top:3px;line-height:1.4">${escHtml(res.diagnosis)}</div></div>` +
          renderStressTimeSvg(res) +
          `<div class="m-row"><span class="m-k">Calm Resting State</span><span class="m-v">${escHtml(res.calm_stillness?.stillness_regime || "QUIET")}</span></div>` +
          `<div class="m-row"><span class="m-k">Tipping Cliff Proximity</span><span class="m-v" style="color:${res.peak_latch_shunt_to_crit_ratio <= 1 ? "var(--sage)" : "var(--vermilion)"}">${(Number(res.peak_latch_shunt_to_crit_ratio || 0) * 100).toFixed(1)}% of cliff</span></div>` +
          `<div class="m-row"><span class="m-k">Post-Recovery Residual Burn</span><span class="m-v">${Number(res.pl10_final_dark_step_work || 0).toFixed(5)} W</span></div>` +
          renderReceiptDetails(res, "View 3-Phase Stress-Recovery Receipt");
      } else if (mode === "headroom_section") {
        const ok = res.headroom_profile === "PROPORTIONATE_BENDING_ADAPTER";
        out.innerHTML =
          `<div class="${ok ? "cert-plaque" : "wall-plaque"}"><b>${escHtml(res.headroom_profile.replace(/_/g, " "))}</b><div style="font-size:10.5px;margin-top:3px;line-height:1.4">${escHtml(res.summary)}</div></div>` +
          renderHeadroomSvg(res) +
          `<div class="m-row"><span class="m-k">Memory Gain Over Unlearned</span><span class="m-v" style="color:var(--sage)">${res.learned_lift_over_birth >= 0 ? "+" : ""}${Number(res.learned_lift_over_birth).toFixed(4)}</span></div>` +
          `<div class="m-row"><span class="m-k">Strain Point Where Output Drops</span><span class="m-v">${res.first_breach_load !== null ? Number(res.first_breach_load).toFixed(3) : "Holds across full sweep"}</span></div>` +
          renderReceiptDetails(res, "View Headroom Sweep Receipt");
      } else {
        const rows = (res.latch_provenance || []).map((lp) =>
          `<div class="m-row"><span class="m-k">Memory [${lp.latch_coord}]</span><span class="m-v">${escHtml(lp.writer_kind.replace(/_/g, " "))} (&Delta;=${Number(lp.counterfactual_target_leverage).toFixed(3)})</span></div>`
        ).join("");
        out.innerHTML =
          `<div class="cert-plaque"><b>${escHtml((res.signature_verdict || "").replace(/_/g, " "))}</b>` +
          `<div style="font-size:10.5px;margin-top:3px">Experience-Written Memories: <b>${res.n_experience_pivotal_latches}</b> &middot; Pre-Set Memories: <b>${res.n_born_trait_pivotal_latches}</b></div></div>` +
          (rows || `<div style="font-size:11px;color:var(--muted);margin-top:5px">No persistent memory loops in current circuit.</div>`) +
          renderReceiptDetails(res, "View Provenance Receipt");
      }
    } catch (err) {
      $("stressVisualOut").innerHTML = `<div class="wall-plaque">${escHtml(err.message)}</div>`;
    }
  }

  // HIDDEN ID / ORACLE & FOREST TOMOGRAPHY TAB
  async function runActiveWireRecovery() {
    state.curtainOverlay = true;
    $("curtainOverlay").classList.add("show");
    $("curtainStamp").textContent = "CURTAIN DOWN · PROBING INPUT/OUTPUT RESPONSE...";
    renderGraph();
    try {
      const res = await postJson("/api/inverse_id", graphPayload());
      const out = $("recoveryVisualOut");
      if (res.status === "SIGNED_DEGENERACY") {
        $("curtainStamp").textContent = "SIGNED CANCELLATION AMBIGUITY (+1 AND -1 CANCEL)";
        out.innerHTML =
          `<div class="wall-plaque"><b>HIDDEN CANCELLATION DETECTED</b><div style="font-size:10.5px;margin-top:3px">${escHtml(res.detail)}</div><button class="sm" id="btnLiftCurtain1" style="margin-top:6px">Lift Curtain</button></div>` +
          renderReceiptDetails(res);
        $("btnLiftCurtain1").onclick = () => { state.curtainOverlay = false; $("curtainOverlay").classList.remove("show"); renderGraph(); };
        return;
      }
      $("curtainStamp").textContent = `RECOVERED ${res.n_recovered_edges}/${res.n_ground_truth_edges} HIDDEN WIRES (${res.probe_calls} PROBES · 0 ERROR)`;
      state.ghostEdits = (res.recovered_edges || []).map((e) => Object.assign({ oracle: true }, e));
      renderGraph();
      const rows = (res.recovered_edges || []).map((e) =>
        `<div class="m-row"><span class="m-k">&rarr; [${e.target}] ${escHtml(state.nodes[e.target]?.label || "")}</span><span class="m-v"><span class="stag ${e.sign > 0 ? "pos" : "shunt"}">${e.sign > 0 ? "+1" : "0"}</span> \u00d7${e.mult} from (${(e.factors || []).join(",")})</span></div>`
      ).join("");
      out.innerHTML =
        `<div class="cert-plaque"><b>${res.exact_match ? "100% EXACT HIDDEN-WIRE RECOVERY" : "PARTIAL RECOVERY"}</b>` +
        `<div style="font-size:10.5px;margin-top:3px">Probes used: <b>${res.probe_calls}</b> &middot; Held-out prediction error: <b>${escHtml(res.held_out_exact_residual)}</b></div>` +
        `<div style="max-height:170px;overflow-y:auto;margin-top:5px">${rows}</div>` +
        `<button class="sm" id="btnLiftCurtain2" style="margin-top:6px">Lift Curtain</button></div>` +
        renderReceiptDetails(res, "View Wire-Recovery Receipt");
      $("btnLiftCurtain2").onclick = () => {
        state.curtainOverlay = false;
        state.ghostEdits = null;
        $("curtainOverlay").classList.remove("show");
        renderGraph();
      };
    } catch (err) {
      state.curtainOverlay = false;
      $("curtainOverlay").classList.remove("show");
      renderGraph();
      $("recoveryVisualOut").innerHTML = `<div class="wall-plaque">${escHtml(err.message)}</div>`;
    }
  }

  async function runPassiveWireRecovery() {
    try {
      const res = await postJson("/api/tomography_suite", graphPayload({ mode: "passive_observation" }));
      const ok = res.status === "RECOVERED_PASSIVE";
      $("recoveryVisualOut").innerHTML =
        `<div class="${ok ? "cert-plaque" : "wall-plaque"}"><b>${ok ? "WATCH-ONLY RECOVERY SUCCEEDED (ZERO INTERVENTIONS)" : escHtml(res.status)}</b>` +
        `<div style="font-size:10.5px;margin-top:3px">${ok ? `Recovered ${res.n_recovered_edges}/${res.n_ground_truth_edges} wires passively over ${res.trajectory_ticks} observed ticks.` : escHtml(res.detail || "Synchronized nodes hide behind each other when never independently excited.")}</div></div>` +
        renderReceiptDetails(res, "View Passive Orbit Receipt");
    } catch (err) {
      $("recoveryVisualOut").innerHTML = `<div class="wall-plaque">${escHtml(err.message)}</div>`;
    }
  }

  async function runForestProbe(withCycle) {
    try {
      const payload = withCycle
        ? { mode: "forest_tomography", widths: ["5", "5", "5"], couplings: [[0, 1, "1"], [1, 2, "1"], [0, 2, "1"]] }
        : { mode: "forest_tomography", widths: ["4", "5", "4"], couplings: [[0, 1, "1"], [1, 2, "3/2"]] };
      const res = await postJson("/api/tomography_suite", payload);
      const ft = res.forest_tomography || {};
      const isForest = Boolean(ft.is_certified_forest);
      const amps = Object.entries(ft.recovered_amplitudes || {}).map(([k, v]) => `${k}: ${v}`).join(" · ");
      $("recoveryVisualOut").innerHTML =
        `<div class="${isForest ? "cert-plaque" : "wall-plaque"}">` +
        `<b>${isForest ? "CERTIFIED TREE / FOREST (0 HIDDEN LOOPS)" : "HIDDEN FEEDBACK LOOP DETECTED (CYCLE ALARM!)"}</b>` +
        `<div class="m-row"><span class="m-k">Detected Loop Count (&beta;<sub>1</sub>)</span><span class="m-v">${ft.cycle_rank_beta1}</span></div>` +
        `<div class="m-row"><span class="m-k">Recovered Node Capacities</span><span class="m-v">[${(ft.recovered_widths || []).join(", ")}]</span></div>` +
        `<div class="m-row"><span class="m-k">Recovered Link Strengths</span><span class="m-v">${escHtml(amps || "—")}</span></div>` +
        `</div>` + renderReceiptDetails(res, "View Forest Tomography Receipt");
    } catch (err) {
      $("recoveryVisualOut").innerHTML = `<div class="wall-plaque">${escHtml(err.message)}</div>`;
    }
  }

  // CROSS-DOMAIN SYSTEMS ZOO & TWIN OVERLAY
  function renderFourCurveMorphSvg(ev) {
    const W = 340, H = 104, padL = 28, padR = 8, padT = 12, padB = 15;
    const pw = W - padL - padR, ph = H - padT - padB;
    const sCalm = ev.calm_series_vital || [];
    const sStr = ev.stress_series_vital || [];
    const sRep = ev.matched_repair_series_vital || [];
    const sWrg = ev.wrong_medicine_series_vital || [];
    const T = Math.max(2, sStr.length);
    const xOf = (i) => padL + (i / (T - 1)) * pw;
    const yOf = (v) => padT + (1.0 - Math.max(0, Math.min(1.0, Number(v) || 0))) * ph;
    const mkPts = (arr) => arr.map((v, i) => `${xOf(i).toFixed(1)},${yOf(v).toFixed(1)}`).join(" ");
    const sepY = yOf(4 / 11).toFixed(1);
    return (
      `<svg viewBox="0 0 ${W} ${H}" style="width:100%;height:104px;background:#12100e;border:1px solid var(--border);border-radius:3px">` +
      `<line x1="${padL}" y1="${sepY}" x2="${W - padR}" y2="${sepY}" stroke="rgba(224,90,71,0.5)" stroke-dasharray="3,2" />` +
      (sCalm.length ? `<polyline fill="none" stroke="#7da699" stroke-width="1.4" stroke-dasharray="3,2" points="${mkPts(sCalm)}" />` : "") +
      `<polyline fill="none" stroke="#e9c46a" stroke-width="1.7" points="${mkPts(sStr)}" />` +
      `<polyline fill="none" stroke="#e05a47" stroke-width="2.0" points="${mkPts(sWrg)}" />` +
      `<polyline fill="none" stroke="#8ec07c" stroke-width="2.4" points="${mkPts(sRep)}" />` +
      `<text x="${padL + 2}" y="10" fill="#8ec07c" font-size="8" font-family="monospace">Green: Matched Repair (${Number(ev.vital_matched_repair_end || 0).toFixed(2)}) · Gold: Untreated (${Number(ev.vital_stress_end || 0).toFixed(2)})</text>` +
      `<text x="${padL + 2}" y="${H - 3}" fill="#e05a47" font-size="8" font-family="monospace">Red: Wrong-Medicine Backfire (${Number(ev.vital_wrong_medicine_end || 0).toFixed(2)}) · Dashed: Collapse Line</text>` +
      `</svg>`
    );
  }

  function populateMorphDropdown(preferredId) {
    if (!state.morphCache) return;
    const cl = $("selMorphCluster").value || "ALL";
    const cat = (state.morphCache.zoo_catalog || []).filter((c) => cl === "ALL" || c.morphology_code === cl);
    const sel = $("selMorphSystem");
    const prev = preferredId || sel.value;
    sel.innerHTML = cat.map((c) => `<option value="${escHtml(c.sys_id)}">[${escHtml(c.human_discipline)}] ${escHtml(c.title)}</option>`).join("");
    if (cat.some((x) => x.sys_id === prev)) sel.value = prev;
  }

  async function ensureMorphLoaded(preferredId) {
    try {
      if (!state.morphCache) {
        const ov = await postJson("/api/structural_morphologies", { mode: "overview" });
        state.morphCache = ov;
        const clusters = (ov.emergence && ov.emergence.emergent_morphologies) || [];
        $("selMorphCluster").innerHTML =
          `<option value="ALL">All ${clusters.length} Structural Families (${(ov.zoo_catalog || []).length} Real Systems)</option>` +
          clusters.map((c) => `<option value="${escHtml(c.morphology_code)}">${escHtml(c.emergent_title || c.morphology_code)} (${c.n_members} systems)</option>`).join("");

        const twins = ov.exact_bisimulation_twins || [];
        if (twins.length && $("selMorphTwinPair")) {
          const byId = {};
          (ov.zoo_catalog || []).forEach((c) => { byId[c.sys_id] = c; });
          $("selMorphTwinPair").innerHTML = twins.map((t) => {
            const a = byId[t.system_a] || { title: t.system_a, human_discipline: "" };
            const b = byId[t.system_b] || { title: t.system_b, human_discipline: "" };
            return `<option value="${escHtml(t.system_a)}|${escHtml(t.system_b)}">${escHtml(a.title)} (${escHtml(a.human_discipline)}) \u2194 ${escHtml(b.title)} (${escHtml(b.human_discipline)})</option>`;
          }).join("");
        }
      }
      populateMorphDropdown(preferredId);
      if ($("selMorphSystem").value) await inspectMorphSystem("stressed", false);
    } catch (err) {
      $("morphSystemOut").innerHTML = `<div class="wall-plaque">${escHtml(err.message)}</div>`;
    }
  }

  async function inspectMorphSystem(variant, loadOnBench) {
    try {
      const sysId = $("selMorphSystem").value;
      if (!sysId) return;
      const res = await postJson("/api/structural_morphologies", { mode: "system_detail", sys_id: sysId, variant });
      if (loadOnBench && res.bench_preset) {
        loadPreset(res.bench_preset);
        if (typeof res.vital_idx === "number" && res.vital_idx < state.nodes.length) {
          state.selectedNode = res.vital_idx;
          renderAll();
          refreshCRTPhysics();
        }
        toast(`Loaded [${res.human_discipline}] ${res.title} (${variant.replace(/_/g, " ")})`);
      }
      const ev = res.evaluation || {};
      const twinsHtml = (res.closest_cross_domain_twins || []).slice(0, 2).map((t) =>
        `<div class="m-row"><span class="m-k">Structural Twin (${escHtml(t.human_discipline)})</span><span class="m-v" style="color:var(--sage)">${escHtml(t.title)}</span></div>`
      ).join("");
      $("morphSystemOut").innerHTML =
        renderFourCurveMorphSvg(ev) +
        `<div class="cert-plaque">` +
        `<b>${escHtml(res.morphology_title || res.morphology_code)}</b>` +
        `<div style="font-size:10.5px;color:#d8cebe;margin:3px 0 5px;line-height:1.4">${escHtml(res.summary)}</div>` +
        `<div class="m-row"><span class="m-k" style="color:var(--sage)">Matched Repair</span><span class="m-v" style="color:var(--sage)">${escHtml(res.matched_repair_label)}</span></div>` +
        `<div class="m-row"><span class="m-k" style="color:var(--vermilion)">Wrong Medicine (${escHtml(res.wrong_medicine_source_domain)})</span><span class="m-v" style="color:var(--vermilion)">${escHtml(res.wrong_medicine_label)}</span></div>` +
        twinsHtml +
        `</div>` + renderReceiptDetails(res, "View System Fingerprint & Receipt");
    } catch (err) {
      $("morphSystemOut").innerHTML = `<div class="wall-plaque">${escHtml(err.message)}</div>`;
    }
  }

  async function runMorphTwinOverlay(loadDualOnBench) {
    try {
      await ensureMorphLoaded();
      const raw = $("selMorphTwinPair").value;
      if (!raw || !raw.includes("|")) return;
      const [sysA, sysB] = raw.split("|");
      const res = await postJson("/api/structural_morphologies", { mode: "twin_overlay", sys_a: sysA, sys_b: sysB, variant: "stressed" });
      if (loadDualOnBench && res.dual_bench_preset) {
        loadPreset(res.dual_bench_preset);
        toast(`Overlaid ${res.discipline_a} & ${res.discipline_b} twins side by side on the bench!`);
      }
      const bis = res.exact_bisimulation_certificate;
      $("morphTwinsOut").innerHTML =
        `<div class="cert-plaque">` +
        `<b>CROSS-DOMAIN STRUCTURAL TWINS (${escHtml(res.discipline_a.toUpperCase())} &harr; ${escHtml(res.discipline_b.toUpperCase())})</b>` +
        `<div class="m-row"><span class="m-k">Structural Similarity</span><span class="m-v" style="color:var(--sage)">${(Number(res.cosine_similarity || 0) * 100).toFixed(1)}% Match</span></div>` +
        (bis ? `<div class="m-row"><span class="m-k">All-Time Trajectory Drift</span><span class="m-v" style="color:var(--nixie-hot)">${escHtml(bis.exact_rational_drift)}/1 (Identical Physics!)</span></div>` : "") +
        `<div class="m-row"><span class="m-k">${escHtml(res.discipline_a)} Repair</span><span class="m-v">${escHtml(res.matched_repair_a)}</span></div>` +
        `<div class="m-row"><span class="m-k">${escHtml(res.discipline_b)} Repair</span><span class="m-v">${escHtml(res.matched_repair_b)}</span></div>` +
        `</div>` + renderReceiptDetails(res, "View Twin Bisimulation Certificate");
    } catch (err) {
      $("morphTwinsOut").innerHTML = `<div class="wall-plaque">${escHtml(err.message)}</div>`;
    }
  }

  async function showMorphObstructions() {
    await ensureMorphLoaded();
    const obs = ((state.morphCache || {}).obstructions || {}).obstructions || [];
    $("morphTwinsOut").innerHTML = obs.map((o) =>
      `<div class="wall-plaque" style="border-color:var(--brass);background:#1f1912">` +
      `<b style="color:var(--nixie-hot)">${escHtml(o.title)}</b>` +
      `<div style="font-size:10.5px;margin-top:3px;line-height:1.4"><b>Why direct non-negative fails:</b> ${escHtml(o.why_residual_nonzero)}</div>` +
      `<div style="font-size:10.5px;color:var(--sage);margin-top:3px"><b>Required lift / boundary:</b> ${escHtml(o.required_lift_or_boundary)}</div>` +
      `</div>`
    ).join("");
  }

  // DRAWERS, TABS & DOMAIN FILTER
  function switchTab(tabId) {
    document.querySelectorAll(".rtab").forEach((t) => t.classList.toggle("active", t.dataset.tab === tabId));
    document.querySelectorAll(".rbody").forEach((b) => b.classList.toggle("active", b.id === "tab-" + tabId));
    if ($("rightRack").classList.contains("collapsed")) {
      $("rightRack").classList.remove("collapsed");
      $("btnToggleRack").textContent = "Rack \u25b8";
    }
    if (tabId === "morph") ensureMorphLoaded();
  }

  function applyDomainFilter(spokeId, firstDrawer) {
    state.activeDomain = spokeId;
    document.querySelectorAll(".domain-pill").forEach((p) => p.classList.toggle("active", p.dataset.spoke === spokeId));
    document.querySelectorAll(".rtab").forEach((t) => {
      const sp = t.dataset.spoke || "core";
      t.style.display = (spokeId === "all" || sp === "core" || sp === spokeId) ? "" : "none";
    });
    if (firstDrawer) switchTab(firstDrawer);
    renderPresetDrawer();
  }

  function renderPresetDrawer() {
    const list = $("presetList");
    if (!list) return;
    const filtered = state.presets.filter((p) => state.activeDomain === "all" || (p.spoke_id || "core") === state.activeDomain);
    if ($("lblPresetHeader")) $("lblPresetHeader").textContent = `Presets & Ecosystem (${filtered.length})`;
    list.innerHTML = filtered.map((p) =>
      `<div class="preset-item ${p.id === state.activePresetId ? "active" : ""}" data-pid="${escHtml(p.id)}">` +
      `<div class="preset-category">${escHtml(p.category || "Core")}</div>` +
      `<div class="preset-title">${escHtml(p.title || p.id)}</div>` +
      `<div class="preset-desc">${escHtml(String(p.law_summary || "").slice(0, 145))}</div></div>`
    ).join("");
    list.querySelectorAll(".preset-item").forEach((el) => {
      el.onclick = () => loadPreset(state.presets.find((x) => x.id === el.dataset.pid));
    });

    const eco = $("ecosystemDirectoryList");
    if (eco) {
      eco.innerHTML = state.ecosystem.map((e) =>
        `<div class="eco-card"><b>${escHtml(e.display_name)}</b>` +
        `<span class="eco-badge ${e.installed ? "on" : "off"}">${e.installed ? "INSTALLED" : "EXPANSION"}</span>` +
        `<div style="font-size:11px;color:var(--muted);margin-top:3px">${escHtml(e.summary)}</div>` +
        `<div style="font-family:var(--mono);font-size:10px;color:var(--brass);margin-top:4px">${escHtml(e.install_hint)}</div></div>`
      ).join("");
    }
  }

  function setGuideTab(t) {
    state.guideTab = t;
    document.querySelectorAll(".gtab").forEach((el) => el.classList.toggle("active", el.dataset.gtab === t));
    $("guideBodyBasics").style.display = t === "basics" ? "block" : "none";
    $("guideBodyWalk").style.display = t === "walk" ? "block" : "none";
    $("guideBodyAtlas").style.display = t === "atlas" ? "block" : "none";
    $("guideFoot").style.display = t === "walk" ? "flex" : "none";
  }

  async function executeGuideAction(act) {
    if (!act) return;
    if (act.tab) switchTab(act.tab);
    if (act.select_node !== undefined && act.select_node < state.nodes.length) state.selectedNode = act.select_node;
    if (act.rate !== undefined) {
      $("rngRate").value = Number(act.rate).toFixed(2);
      $("lblRate").textContent = Number(act.rate).toFixed(2);
    }
    if (act.schedule) $("selSched").value = act.schedule;
    if (act.crt_mode) setCrtMode(act.crt_mode, false);
    if (act.z) {
      pushUndo();
      act.z.forEach((v, i) => { if (state.nodes[i]) state.nodes[i].z = String(v); });
      state.history.push(state.nodes.map((nd) => parseNum(nd.z)));
    }
    if (act.u) act.u.forEach((v, i) => { if (state.nodes[i]) state.nodes[i].u = String(v); });
    if (act.steps && act.steps > 0) {
      await doSteps(act.steps, !act.z, act.world_rule || null);
      if (act.clear_u_after) { state.nodes.forEach((nd) => { nd.u = "0"; }); renderAll(); }
    } else {
      renderAll();
    }
    runInspect();
    refreshCRTPhysics();
    if (act.oracle) runActiveWireRecovery();
    if (act.stress) runStressMode(act.stress.mode || "time_stress_test");
    if (act.morph) { switchTab("morph"); ensureMorphLoaded(act.morph.sys_id); }
  }

  function renderGuideDrawer() {
    const p = state.activePreset;
    const basicsEl = $("guideBodyBasics");
    const walkEl = $("guideBodyWalk");
    const atlasEl = $("guideBodyAtlas");
    if (!basicsEl || !walkEl || !atlasEl) return;

    basicsEl.innerHTML =
      `<div style="background:#261b10;border:1px solid var(--nixie);border-radius:4px;padding:9px 10px;margin-bottom:9px">` +
      `<div style="font-size:12px;font-weight:700;color:var(--nixie-hot);margin-bottom:4px">New Here? Learn One Part at a Time</div>` +
      `<div style="font-size:11px;color:#d8cebe;line-height:1.4;margin-bottom:7px">Open the distraction-free Start-Here walkthrough, or take a guided tour of this bench.</div>` +
      `<div style="display:flex;gap:6px;flex-wrap:wrap">` +
      `<button class="hot" id="btnOpenStandaloneStart" style="flex:1">\u25b6 Standalone Start Here</button>` +
      `<button id="btnLaunchIntroTour" style="flex:1">Tour This Workbench</button></div></div>` +
      (state.basics || []).map((b) => `<div class="basics-card"><div class="basics-title">${escHtml(b.title)}</div><div class="basics-body">${escHtml(b.body)}</div></div>`).join("");
    const bStandalone = $("btnOpenStandaloneStart");
    if (bStandalone) bStandalone.onclick = () => { window.location.href = "/start"; };
    const bIntro = $("btnLaunchIntroTour");
    if (bIntro) bIntro.onclick = () => startTour(CORE_TOUR_STEPS, "WORKBENCH TOUR", 0);

    if (!p || !p.guide) {
      walkEl.innerHTML = `<div class="guide-concept">Select any preset to follow its guided interactive experiment, or click <b>\u25b6 Start Here</b> in the top bar.</div>`;
      $("lblStepProg").textContent = "Free Sandbox";
    } else {
      const g = p.guide;
      const steps = g.steps || [];
      const cur = Math.max(0, Math.min(Math.max(0, steps.length - 1), state.guideStepIdx));
      state.guideStepIdx = cur;
      $("lblStepProg").textContent = steps.length ? `Step ${cur + 1} / ${steps.length}` : "Free Sandbox";
      $("btnStepPrev").disabled = cur <= 0;
      $("btnStepNext").disabled = cur >= steps.length - 1;
      const thms = (g.theorems || []).map((t) => `<span class="thm-chip">${escHtml(t)}</span>`).join("");
      let html = `<div class="guide-headline">${escHtml(g.headline || p.title)}</div>`;
      html += `<div class="guide-concept">${escHtml(g.concept || p.law_summary)}</div>`;
      steps.forEach((st, idx) => {
        html +=
          `<div class="step-card ${idx === cur ? "cur" : ""}" data-sidx="${idx}">` +
          `<div class="step-title">${escHtml(st.title)}</div>` +
          `<div class="step-detail">${escHtml(st.detail)}</div>` +
          (st.watch ? `<div class="step-watch"><b>Watch:</b> ${escHtml(st.watch)}</div>` : "") +
          `<button class="sm hot" data-runstep="${idx}">\u25b6 Try This Step Live</button></div>`;
      });
      if (g.math_note || thms) {
        html += `<details class="math-details"><summary>Formal Equation &amp; Lean 4 Proof Anchors</summary>${g.math_note ? `<div style="font-family:var(--mono);font-size:10.5px;margin-top:5px">${escHtml(g.math_note)}</div>` : ""}<div class="thm-wrap">${thms}</div></details>`;
      }
      walkEl.innerHTML = html;
      walkEl.querySelectorAll("[data-runstep]").forEach((btn) => {
        btn.onclick = async (ev) => {
          ev.stopPropagation();
          const idx = Number(btn.getAttribute("data-runstep"));
          state.guideStepIdx = idx;
          renderGuideDrawer();
          await executeGuideAction(steps[idx].action);
        };
      });
      walkEl.querySelectorAll(".step-card").forEach((c) => {
        c.onclick = () => { state.guideStepIdx = Number(c.getAttribute("data-sidx")); renderGuideDrawer(); };
      });
    }

    if ($("lblAtlasTab")) $("lblAtlasTab").textContent = `Findings (${(state.findings || []).length})`;
    atlasEl.innerHTML = (state.findings || []).map((f) =>
      `<div class="preset-item" data-fpid="${escHtml(f.preset_id || "")}">` +
      `<div class="preset-category">${escHtml(f.category)}</div>` +
      `<div class="preset-title">${escHtml(f.title)}</div>` +
      `<div class="preset-desc">${escHtml(f.summary)}</div></div>`
    ).join("");
    atlasEl.querySelectorAll(".preset-item").forEach((el) => {
      el.onclick = () => {
        const found = state.presets.find((x) => x.id === el.getAttribute("data-fpid"));
        if (found) { loadPreset(found); setGuideTab("walk"); }
      };
    });
  }

  // 1-PART-AT-A-TIME PROGRESSIVE SPOTLIGHT TOUR (CORE + SPOKE EXTENSIBLE)
  const tourState = { active: false, idx: 0, steps: null, badge: "START HERE" };

  function unionRect(selectors, pad = 12) {
    let l = Infinity, t = Infinity, r = -Infinity, b = -Infinity;
    selectors.forEach((sel) => {
      const el = typeof sel === "string" ? document.querySelector(sel) : sel;
      if (!el) return;
      const rc = el.getBoundingClientRect();
      if (rc.width <= 0 || rc.height <= 0) return;
      l = Math.min(l, rc.left);
      t = Math.min(t, rc.top);
      r = Math.max(r, rc.right);
      b = Math.max(b, rc.bottom);
    });
    if (!Number.isFinite(l)) return { left: 120, top: 110, right: 360, bottom: 280, width: 240, height: 170 };
    l = Math.max(4, l - pad);
    t = Math.max(4, t - pad);
    r = Math.min(window.innerWidth - 4, r + pad);
    b = Math.min(window.innerHeight - 4, b + pad);
    return { left: l, top: t, right: r, bottom: b, width: r - l, height: b - t };
  }

  function resolveStepRect(st) {
    if (typeof st.getRect === "function") return st.getRect();
    if (Array.isArray(st.nodeIndices) && st.nodeIndices.length) {
      return unionRect(st.nodeIndices.map((i) => `g[data-node-idx="${i}"]`), 26);
    }
    if (st.selector) return unionRect([st.selector], 12);
    return unionRect(["#canvasBay"], 6);
  }

  const CORE_TOUR_STEPS = [
    {
      title: "1. A Single Node (Just One Dial)",
      body: "Start completely clean: just ONE circle (Z0). It holds a single number from 0 (off) to 1 (full on). Right now its border is calm and dull at 0.000 because nothing is active.",
      getRect: () => unionRect(["#layerNodes"], 34),
      enter: async () => {
        stopRun();
        state.nodes = [{ label: "Z0", role: "memory", x: 460, y: 230, z: "0", u: "0", theta: 0.5 }];
        state.edges = [];
        state.mutedEdges = new Set();
        state.selectedNode = 0;
        state.tick = 0;
        state.history = [[0]];
        state.lastStep = null;
        refreshSelectors(); fitCamera(); renderAll(); refreshCRTPhysics();
      },
      tryHint: "Notice the calm dull border — Z0 is currently OFF.",
    },
    {
      title: "2. Turning a Node ON (Crossing Its Threshold)",
      body: "The faint dashed circle inside Z0 is its threshold (0.50). Drag the left gold slider (z) up past 0.50 — watch the dull ring ignite bright warm orange with a second outer glow ring!",
      getRect: () => unionRect(["#layerNodes", "#layerHandles"], 28),
      tryHint: "Drag the left gold slider up — or click to test:",
      tryLabel: "\u25b6 Raise Z0 to 0.70",
      onTry: async () => {
        state.nodes[0].z = "0.70";
        state.history.push([0.70]);
        renderAll(); refreshCRTPhysics(); positionTourSpotlight();
      },
    },
    {
      title: "3. Stepping Time Forward (One Tick at a Time)",
      body: "Time advances in discrete ticks. Click Step — the glowing tick display counts up, and because nothing is holding Z0 up yet, Z0 naturally drains back to 0.000 and dims off.",
      getRect: () => unionRect(["#transportGroup"], 8),
      enter: async () => {
        state.nodes[0].z = "0.70"; state.nodes[0].u = "0"; state.tick = 0; state.history = [[0.70]]; renderAll();
      },
      tryHint: "Watch the tick counter advance and Z0 drain back to 0:",
      tryLabel: "\u25b6 Step 1 Tick",
      onTry: async () => { await doSteps(1, false); positionTourSpotlight(); },
    },
    {
      title: "4. Connecting Two Nodes With a Green Push Wire (+1)",
      body: "Now we add a second node (Out) and ONE green arrow (+1) from Z0 to Out. A green arrow pushes activity forward. Scroll your mouse wheel over the \u00d74 badge anytime to make a wire stronger or weaker.",
      getRect: () => unionRect(["#layerEdges", "#layerNodes"], 34),
      enter: async () => {
        stopRun();
        state.nodes = [
          { label: "Z0", role: "sensory", x: 300, y: 230, z: "0.80", u: "0", theta: 0.5 },
          { label: "Out", role: "action", x: 620, y: 230, z: "0", u: "0", theta: 0.5 },
        ];
        state.edges = [{ target: 1, sign: 1, mult: 4, factors: [0] }];
        state.selectedNode = 1; state.tick = 0; state.history = [[0.80, 0]];
        refreshSelectors(); fitCamera(); renderAll(); refreshCRTPhysics();
      },
      tryHint: "Z0 starts at 0.80 — step once to watch Out light up:",
      tryLabel: "\u25b6 Step 1 Tick",
      onTry: async () => { await doSteps(1, false); positionTourSpotlight(); },
    },
    {
      title: "5. Feeding an Outside Signal (u)",
      body: "Z0 faded out after 1 tick because nothing kept feeding it. The right orange slider (u) feeds a steady outside signal into a node — like incoming demand, sunlight, or holding down a key.",
      getRect: () => unionRect(["#layerNodes", "#layerHandles"], 28),
      enter: async () => {
        state.selectedNode = 0;
        state.nodes[0].z = "0"; state.nodes[0].u = "0";
        state.nodes[1].z = "0"; state.nodes[1].u = "0";
        state.tick = 0; state.history = [[0, 0]]; renderAll();
      },
      tryHint: "Hold u = 1.0 on Z0 and watch the signal travel across to Out:",
      tryLabel: "\u25b6 Hold Outside Signal & Step \u00d72",
      onTry: async () => { state.nodes[0].u = "1"; await doSteps(2, false); positionTourSpotlight(); },
    },
    {
      title: "6. Muting Output With an Orange Divisive Brake (0)",
      body: "Now we add a Brake node wired to Out with an orange dashed T-bar (0). An orange brake never pulls negative — instead it adds strain to the bottom of the fraction, smoothly damping Out toward 0 even while Z0 keeps pushing.",
      getRect: () => unionRect(["#layerEdges", "#layerNodes"], 30),
      enter: async () => {
        state.nodes = [
          { label: "Z0", role: "sensory", x: 250, y: 230, z: "0.667", u: "1", theta: 0.5 },
          { label: "Out", role: "action", x: 640, y: 230, z: "0.647", u: "0", theta: 0.5 },
          { label: "Brake", role: "context", x: 450, y: 95, z: "0", u: "0", theta: 0.5 },
        ];
        state.edges = [
          { target: 1, sign: 1, mult: 4, factors: [0] },
          { target: 1, sign: 0, mult: 8, factors: [2] },
        ];
        state.selectedNode = 2; state.tick = 0; state.history = [[0.667, 0.647, 0]];
        refreshSelectors(); fitCamera(); renderAll(); refreshCRTPhysics();
      },
      tryHint: "Engage Brake and watch Out dim from 0.65 down to 0.19:",
      tryLabel: "\u25b6 Engage Brake & Step \u00d72",
      onTry: async () => { state.nodes[2].u = "2"; await doSteps(2, false); positionTourSpotlight(); },
    },
    {
      title: "7. Memory: Looping a Wire Back Into Itself",
      body: "How does a system remember after outside push stops (u = 0)? Loop a green wire (+\u00d74) from Z0 back into itself! Now Z0 feeds itself every tick so it stays ON in complete darkness.",
      getRect: () => unionRect(["#layerEdges", "#layerNodes"], 32),
      enter: async () => {
        state.nodes = [{ label: "Z0", role: "memory", x: 460, y: 230, z: "0", u: "0", theta: 0.5 }];
        state.edges = [{ target: 0, sign: 1, mult: 4, factors: [0] }];
        state.selectedNode = 0; state.tick = 0; state.history = [[0]];
        refreshSelectors(); fitCamera(); renderAll(); runInspect(); refreshCRTPhysics();
      },
      tryHint: "Tap Z0 once, then let go (u = 0) for 6 dark ticks:",
      tryLabel: "\u25b6 Tap Once & Let Go",
      onTry: async () => {
        state.nodes[0].u = "0.25"; await doSteps(1, false);
        state.nodes[0].u = "0"; await doSteps(6, false);
        runInspect(); positionTourSpotlight();
      },
    },
    {
      title: "8. Adding ^2 (Filtering Out Accidental Noise)",
      body: "A plain self-loop has one catch: even tiny background noise locks it ON. Adding ^2 multiplies z by itself (0.10 \u00d7 0.10 = 0.01 fades back to 0, whereas a deliberate 0.50 push locks cleanly at 0.76!).",
      getRect: () => unionRect(["#layerEdges", "#layerNodes"], 32),
      enter: async () => {
        state.nodes = [{ label: "Z0", role: "memory", x: 460, y: 230, z: "0", u: "0", theta: 0.5 }];
        state.edges = [{ target: 0, sign: 1, mult: 8, factors: [0, 0] }];
        state.selectedNode = 0; state.tick = 0; state.history = [[0]];
        refreshSelectors(); fitCamera(); renderAll(); runInspect(); refreshCRTPhysics();
      },
      tryHint: "Test a tiny nudge vs. a deliberate push:",
      tryLabel: "\u25b6 Tiny 0.10 (Fades)",
      onTry: async () => {
        state.nodes[0].z = "0.10"; state.nodes[0].u = "0"; state.history.push([0.10]);
        await doSteps(8, false); runInspect(); positionTourSpotlight();
      },
      tryLabel2: "\u25b6 Strong 0.50 (Locks!)",
      onTry2: async () => {
        state.nodes[0].z = "0.50"; state.nodes[0].u = "0"; state.history.push([0.50]);
        await doSteps(8, false); runInspect(); positionTourSpotlight();
      },
    },
    {
      title: "9. The Cost-and-Strain Balance Plate (Why Nothing Blows Up)",
      body: "Every tick computes one simple balance: top = what pushes the node up; bottom = resting drag + ALL connected wires and brakes. Because the bottom grows with every wire, no node ever explodes past 1.",
      getRect: () => unionRect(["#modEquation"], 8),
      enter: async () => { switchTab("eq"); if (!state.lastStep) await doSteps(1, false); },
    },
    {
      title: "10. Bottom-Left Screen: History Over Time",
      body: "Tracks each node's level across ticks (left = past, right = now). The orange dashed line marks the firing threshold.",
      getRect: () => unionRect(["#crtScopeUnit"], 6),
    },
    {
      title: "11. Bottom-Right Screen: The Next-Step Crystal Ball",
      body: "Pick any current value along the bottom and look straight up to the green curve — that is where Z0 goes next! Solid green dots are stable valleys; hollow yellow rings are tipping points. Click anywhere on the plot to drop Z0 there!",
      getRect: () => unionRect(["#crtPhaseUnit"], 6),
      enter: async () => { setCrtMode("return", false); $("chkPosZoom").checked = true; await refreshCRTPhysics(); },
    },
    {
      title: "12. Ready to Build & Explore Real Systems",
      body: "You now know every part of the bench! Open Presets (P) for starter templates and lessons, open Systems Zoo on the right to overlay real biological, financial, and organizational twins, or switch installed Domain Spokes at the top.",
      getRect: () => unionRect(["#rackTabs"], 8),
      tryHint: "Jump straight into the interactive presets:",
      tryLabel: "\u2713 Finish Tour",
      onTry: async () => { exitTour(); if (state.presets.length) loadPreset(state.presets[0]); },
    },
  ];

  function positionTourSpotlight() {
    if (!tourState.active) return;
    const steps = tourState.steps || CORE_TOUR_STEPS;
    const st = steps[tourState.idx];
    const rc = resolveStepRect(st);
    const W = window.innerWidth, H = window.innerHeight;

    const sT = $("tourShadeT"), sB = $("tourShadeB"), sL = $("tourShadeL"), sR = $("tourShadeR");
    sT.style.cssText = `left:0;top:0;width:${W}px;height:${Math.max(0, rc.top)}px`;
    sB.style.cssText = `left:0;top:${rc.bottom}px;width:${W}px;height:${Math.max(0, H - rc.bottom)}px`;
    sL.style.cssText = `left:0;top:${rc.top}px;width:${Math.max(0, rc.left)}px;height:${rc.height}px`;
    sR.style.cssText = `left:${rc.right}px;top:${rc.top}px;width:${Math.max(0, W - rc.right)}px;height:${rc.height}px`;
    [sT, sB, sL, sR].forEach((el) => el.classList.add("show"));

    const ring = $("tourRing");
    ring.style.left = rc.left + "px";
    ring.style.top = rc.top + "px";
    ring.style.width = rc.width + "px";
    ring.style.height = rc.height + "px";
    ring.classList.add("show");

    const card = $("tourCard");
    card.classList.add("show");
    const cw = 356, ch = card.offsetHeight || 225, gap = 16;
    let cx, cy;
    if (W - rc.right >= cw + gap + 12) {
      cx = rc.right + gap;
      cy = Math.max(12, Math.min(H - ch - 12, rc.top));
    } else if (rc.left >= cw + gap + 12) {
      cx = rc.left - cw - gap;
      cy = Math.max(12, Math.min(H - ch - 12, rc.top));
    } else if (rc.top >= ch + gap + 12) {
      cx = Math.max(12, Math.min(W - cw - 12, rc.left));
      cy = rc.top - ch - gap;
    } else {
      cx = Math.max(12, Math.min(W - cw - 12, rc.left));
      cy = Math.min(H - ch - 12, rc.bottom + gap);
    }
    card.style.left = cx + "px";
    card.style.top = cy + "px";
  }

  async function showTourStep(idx) {
    const steps = tourState.steps || CORE_TOUR_STEPS;
    tourState.idx = Math.max(0, Math.min(steps.length - 1, idx));
    const st = steps[tourState.idx];
    if (typeof st.enter === "function") await st.enter();

    $("tourStepLbl").textContent = `${tourState.badge} · PART ${tourState.idx + 1} / ${steps.length}`;
    $("tourTitle").textContent = st.title;
    $("tourBody").textContent = st.body;
    const tryBox = $("tourTryBox");
    if (st.tryHint || st.tryLabel) {
      tryBox.style.display = "flex";
      $("tourTryText").textContent = st.tryHint || "";
      const tb = $("btnTourTry"), tb2 = $("btnTourTry2");
      if (st.tryLabel && typeof st.onTry === "function") {
        tb.style.display = "inline-block";
        tb.textContent = st.tryLabel;
        tb.onclick = async () => { await st.onTry(); positionTourSpotlight(); };
      } else {
        tb.style.display = "none";
      }
      if (st.tryLabel2 && typeof st.onTry2 === "function") {
        tb2.style.display = "inline-block";
        tb2.textContent = st.tryLabel2;
        tb2.onclick = async () => { await st.onTry2(); positionTourSpotlight(); };
      } else {
        tb2.style.display = "none";
      }
    } else {
      tryBox.style.display = "none";
    }
    $("btnTourPrev").disabled = tourState.idx === 0;
    $("btnTourNext").textContent = tourState.idx === steps.length - 1 ? "Done \u2713" : "Next \u2192";
    $("tourDots").innerHTML = steps.map((_, k) => `<span class="tour-dot ${k === tourState.idx ? "on" : ""}"></span>`).join("");
    requestAnimationFrame(positionTourSpotlight);
  }

  async function startTour(customSteps, badge = "START HERE", idx = 0) {
    tourState.steps = Array.isArray(customSteps) && customSteps.length ? customSteps : CORE_TOUR_STEPS;
    tourState.badge = badge || "START HERE";
    $("guideDrawer").classList.remove("open");
    $("presetDrawer").classList.remove("open");
    $("probeStrip").style.visibility = "hidden";
    tourState.active = true;
    await showTourStep(idx || 0);
  }

  function exitTour() {
    if (!tourState.active) return;
    tourState.active = false;
    $("probeStrip").style.visibility = "visible";
    ["tourShadeT", "tourShadeB", "tourShadeL", "tourShadeR", "tourRing", "tourCard"].forEach((id) => $(id).classList.remove("show"));
  }

  // DUAL-SCREEN LIVE SYNC
  function broadcastSync() {
    if (!syncChan || IS_READOUTS_VIEW || suppressSync) return;
    try {
      syncChan.postMessage({
        type: "state_sync",
        nodes: state.nodes,
        edges: state.edges,
        muted: Array.from(state.mutedEdges),
        selectedNode: state.selectedNode,
        tick: state.tick,
        history: state.history.slice(-110),
        lastStep: state.lastStep,
        lastInspect: state.lastInspect,
        lastReturnMap: state.lastReturnMap,
        lastPhase: state.lastPhase,
        crtMode: state.crtMode,
        phaseY: state.phaseY,
        posZoom: $("chkPosZoom").checked,
      });
    } catch (_) {}
  }

  function sendRemoteCmd(cmd, payload = {}) {
    if (!syncChan || !IS_READOUTS_VIEW) return false;
    syncChan.postMessage({ type: "cmd", cmd, payload });
    return true;
  }

  if (IS_READOUTS_VIEW) {
    document.title = "THEIA Studio — Readouts Monitor";
    document.body.classList.add("readouts-mode");
    $("btnDualScreen").textContent = "Close & Dock";
  }

  if (syncChan) {
    syncChan.onmessage = async (ev) => {
      const msg = ev.data || {};
      if (IS_READOUTS_VIEW && msg.type === "state_sync") {
        suppressSync = true;
        state.nodes = msg.nodes || [];
        state.edges = msg.edges || [];
        state.mutedEdges = new Set(msg.muted || []);
        state.selectedNode = msg.selectedNode ?? 0;
        state.tick = msg.tick ?? 0;
        state.history = msg.history || [];
        state.lastStep = msg.lastStep;
        state.lastInspect = msg.lastInspect;
        state.lastReturnMap = msg.lastReturnMap;
        state.lastPhase = msg.lastPhase;
        state.crtMode = msg.crtMode || "return";
        state.phaseY = msg.phaseY ?? 1;
        $("chkPosZoom").checked = Boolean(msg.posZoom);
        refreshSelectors();
        $("nixTick").textContent = String(state.tick).padStart(4, "0");
        renderScope();
        if (state.crtMode === "return") renderReturnMap(); else renderPhasePortrait();
        renderEquationTab();
        renderAuditGauges();
        suppressSync = false;
      } else if (!IS_READOUTS_VIEW && msg.type === "request_sync") {
        document.body.classList.add("graph-only-mode");
        $("btnDualScreen").textContent = "Dock Readouts";
        setTimeout(fitCamera, 80);
        broadcastSync();
      } else if (!IS_READOUTS_VIEW && msg.type === "readouts_closed") {
        document.body.classList.remove("graph-only-mode");
        $("btnDualScreen").textContent = "Dual Screen \u29c9";
        readoutsWin = null;
        setTimeout(fitCamera, 80);
      } else if (!IS_READOUTS_VIEW && msg.type === "cmd") {
        const c = msg.cmd, p = msg.payload || {};
        if (c === "step") await doSteps(p.n || 1);
        else if (c === "run") toggleRun();
        else if (c === "dark") $("btnDark20").click();
        else if (c === "zero") $("btnZero").click();
        else if (c === "undo") $("btnUndo").click();
        else if (c === "redo") $("btnRedo").click();
        else if (c === "set_nodes_edges") {
          pushUndo(); state.nodes = p.nodes; state.edges = p.edges;
          if (p.muted) state.mutedEdges = new Set(p.muted);
          refreshSelectors(); renderAll(); runInspect(); refreshCRTPhysics();
        }
      }
    };
  }

  // TOOLTIPS
  (function initTooltips() {
    const pop = $("tipPop");
    if (!pop) return;
    let timer = null, curEl = null;
    function posTip(ev) {
      const w = pop.offsetWidth || 280, h = pop.offsetHeight || 80;
      let x = ev.clientX + 14, y = ev.clientY + 16;
      if (x + w + 12 > window.innerWidth) x = Math.max(8, ev.clientX - w - 14);
      if (y + h + 12 > window.innerHeight) y = Math.max(8, ev.clientY - h - 14);
      pop.style.left = x + "px";
      pop.style.top = y + "px";
    }
    function hide() { clearTimeout(timer); curEl = null; pop.classList.remove("show"); }
    document.addEventListener("mouseover", (ev) => {
      const t = ev.target && ev.target.closest ? ev.target.closest("[data-tip]") : null;
      if (!t) { hide(); return; }
      if (t === curEl) return;
      hide();
      curEl = t;
      const snap = { clientX: ev.clientX, clientY: ev.clientY };
      timer = setTimeout(() => {
        const parts = String(t.getAttribute("data-tip") || "").split("|");
        pop.innerHTML = `<div class="tip-title">${escHtml(parts[0] || "")}</div><div>${escHtml(parts[1] || "")}</div>` + (parts[2] ? `<div class="tip-law">${escHtml(parts[2])}</div>` : "");
        pop.classList.add("show");
        posTip(snap);
      }, 160);
    });
    document.addEventListener("mousemove", (ev) => { if (pop.classList.contains("show")) posTip(ev); });
    document.addEventListener("mousedown", hide);
  })();

  // CANVAS PAN, ZOOM, DRAG & DOUBLE-CLICK
  const graphSvg = $("graphSvg");
  if (graphSvg) {
    graphSvg.addEventListener("mousedown", (ev) => {
      if (ev.button !== 0 || state.wireMode) return;
      state.panning = { sx: ev.clientX, sy: ev.clientY, cx: state.cam.x, cy: state.cam.y };
    });
    graphSvg.addEventListener("wheel", (ev) => {
      ev.preventDefault();
      const rect = graphSvg.getBoundingClientRect();
      const mx = ev.clientX - rect.left, my = ev.clientY - rect.top;
      const factor = ev.deltaY < 0 ? 1.12 : 0.89;
      const nk = Math.max(0.35, Math.min(2.6, state.cam.k * factor));
      state.cam.x = mx - ((mx - state.cam.x) / state.cam.k) * nk;
      state.cam.y = my - ((my - state.cam.y) / state.cam.k) * nk;
      state.cam.k = nk;
      applyCamera();
    }, { passive: false });
    graphSvg.addEventListener("dblclick", (ev) => {
      if (state.wireMode) return;
      const w = screenToWorld(ev.clientX, ev.clientY);
      pushUndo();
      const idx = state.nodes.length;
      state.nodes.push({ label: `N${idx}`, role: "relay", x: w.x, y: w.y, z: "0", u: "0", theta: 0.5 });
      state.selectedNode = idx;
      state.history.forEach((row) => { if (Array.isArray(row)) row.push(0); });
      refreshSelectors(); renderAll(); refreshCRTPhysics();
      toast(`Added node [${idx}]`);
    });
  }

  window.addEventListener("mousemove", (ev) => {
    if (state.wireMode && !IS_READOUTS_VIEW) {
      state.mouseWorld = screenToWorld(ev.clientX, ev.clientY);
      if (state.wireFactors.length > 0) renderGraph();
    }
    if (state.panning) {
      state.cam.x = state.panning.cx + (ev.clientX - state.panning.sx);
      state.cam.y = state.panning.cy + (ev.clientY - state.panning.sy);
      applyCamera();
      return;
    }
    if (state.draggingNode) {
      const w = screenToWorld(ev.clientX, ev.clientY);
      const nd = state.nodes[state.draggingNode.idx];
      if (nd) { nd.x = w.x + state.draggingNode.ox; nd.y = w.y + state.draggingNode.oy; renderGraph(); }
      return;
    }
    if (state.draggingHandle) {
      const h = state.draggingHandle;
      const w = screenToWorld(ev.clientX, ev.clientY);
      const norm = Math.max(-1, Math.min(1, (h.centerY - w.y) / h.halfH));
      if (h.type === "z") state.nodes[h.idx].z = (norm * 0.98).toFixed(3);
      else state.nodes[h.idx].u = (norm * 4.0).toFixed(2);
      renderAll();
      scheduleCRTPhysics();
    }
  });

  window.addEventListener("mouseup", () => {
    state.panning = null;
    state.draggingNode = null;
    if (state.draggingHandle) { state.draggingHandle = null; refreshCRTPhysics(); }
  });

  window.addEventListener("keydown", (ev) => {
    const tag = (ev.target && ev.target.tagName) || "";
    if (tag === "INPUT" || tag === "TEXTAREA" || tag === "SELECT") return;
    if (ev.key === " ") { ev.preventDefault(); toggleRun(); }
    else if (ev.key === "." || ev.key === "ArrowRight") { ev.preventDefault(); doSteps(1); }
    else if (ev.key === "d" || ev.key === "D") $("btnDark20").click();
    else if (ev.key === "p" || ev.key === "P") { $("guideDrawer").classList.remove("open"); $("presetDrawer").classList.toggle("open"); }
    else if (ev.key === "?") { $("presetDrawer").classList.remove("open"); $("guideDrawer").classList.toggle("open"); renderGuideDrawer(); }
    else if (ev.key === "w" || ev.key === "W") { state.wireMode ? exitWireMode() : enterWireMode(); }
    else if (ev.key === "f" || ev.key === "F") fitCamera();
    else if (ev.key === "l" || ev.key === "L") autoLayeredLayout();
    else if (ev.key === "Escape") { exitTour(); exitWireMode(); $("presetDrawer").classList.remove("open"); $("guideDrawer").classList.remove("open"); }
    else if (ev.key === "Tab") { ev.preventDefault(); $("btnToggleRack").click(); }
    else if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === "z") { ev.preventDefault(); $("btnUndo").click(); }
    else if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === "y") { ev.preventDefault(); $("btnRedo").click(); }
  });

  // BUTTON WIRING
  $("btnStartHereTop").onclick = () => { window.location.href = "/start"; };
  $("btnPresets").onclick = () => { $("guideDrawer").classList.remove("open"); $("presetDrawer").classList.toggle("open"); };
  $("btnClosePresets").onclick = () => $("presetDrawer").classList.remove("open");
  $("btnBlank").onclick = () => loadPreset(STARTER_TEMPLATES.blank_1n);
  document.querySelectorAll("[data-tpl]").forEach((btn) => {
    btn.onclick = () => {
      const tpl = STARTER_TEMPLATES[btn.getAttribute("data-tpl")];
      if (tpl) loadPreset(tpl);
    };
  });

  $("btnGuide").onclick = () => { $("presetDrawer").classList.remove("open"); $("guideDrawer").classList.toggle("open"); renderGuideDrawer(); };
  $("btnLawWalk").onclick = () => { $("presetDrawer").classList.remove("open"); $("guideDrawer").classList.add("open"); setGuideTab("walk"); renderGuideDrawer(); };
  $("btnCloseGuide").onclick = () => $("guideDrawer").classList.remove("open");
  document.querySelectorAll(".gtab").forEach((el) => { el.onclick = () => setGuideTab(el.dataset.gtab); });
  $("btnStepPrev").onclick = async () => {
    const steps = (state.activePreset && state.activePreset.guide && state.activePreset.guide.steps) || [];
    if (state.guideStepIdx > 0) { state.guideStepIdx--; renderGuideDrawer(); await executeGuideAction(steps[state.guideStepIdx].action); }
  };
  $("btnStepNext").onclick = async () => {
    const steps = (state.activePreset && state.activePreset.guide && state.activePreset.guide.steps) || [];
    if (state.guideStepIdx < steps.length - 1) { state.guideStepIdx++; renderGuideDrawer(); await executeGuideAction(steps[state.guideStepIdx].action); }
  };

  $("btnTourExit").onclick = exitTour;
  $("btnTourPrev").onclick = () => showTourStep(tourState.idx - 1);
  $("btnTourNext").onclick = () => {
    const steps = tourState.steps || CORE_TOUR_STEPS;
    if (tourState.idx >= steps.length - 1) {
      const wasCore = steps === CORE_TOUR_STEPS;
      exitTour();
      if (wasCore && state.presets.length) loadPreset(state.presets[0]);
    } else {
      showTourStep(tourState.idx + 1);
    }
  };

  $("btnStep").onclick = () => (IS_READOUTS_VIEW ? sendRemoteCmd("step", { n: 1 }) : doSteps(1));
  $("btnStep10").onclick = () => (IS_READOUTS_VIEW ? sendRemoteCmd("step", { n: 10 }) : doSteps(10));
  $("btnRun").onclick = () => (IS_READOUTS_VIEW ? sendRemoteCmd("run") : toggleRun());
  $("btnDark20").onclick = async () => {
    if (IS_READOUTS_VIEW) { sendRemoteCmd("dark"); return; }
    pushUndo(); state.nodes.forEach((n) => { n.u = "0"; }); await doSteps(20, false); runInspect();
  };
  $("btnZero").onclick = () => {
    if (IS_READOUTS_VIEW) { sendRemoteCmd("zero"); return; }
    pushUndo(); state.nodes.forEach((n) => { n.z = "0"; }); state.tick = 0; state.history = [state.nodes.map(() => 0)]; state.lastStep = null;
    renderAll(); refreshCRTPhysics();
  };
  $("btnUndo").onclick = () => {
    if (IS_READOUTS_VIEW) { sendRemoteCmd("undo"); return; }
    const prev = state.undoStack.pop();
    if (!prev) { toast("Nothing to undo"); return; }
    state.redoStack.push(snapshot());
    restoreSnap(prev);
  };
  $("btnRedo").onclick = () => {
    if (IS_READOUTS_VIEW) { sendRemoteCmd("redo"); return; }
    const nxt = state.redoStack.pop();
    if (!nxt) { toast("Nothing to redo"); return; }
    state.undoStack.push(snapshot());
    restoreSnap(nxt);
  };

  $("rngRate").oninput = () => { $("lblRate").textContent = Number($("rngRate").value).toFixed(2); runInspect(); scheduleCRTPhysics(); };
  $("rngPFire").oninput = () => { $("lblPFire").textContent = Number($("rngPFire").value).toFixed(2); broadcastSync(); };
  $("rngMismatch").oninput = () => { $("lblMismatch").textContent = Math.round(Number($("rngMismatch").value) * 100) + "%"; broadcastSync(); };
  $("selSched").onchange = () => {
    if ($("selSched").value === "random_async" && Number($("rngPFire").value) >= 0.99) {
      $("rngPFire").value = "0.55"; $("lblPFire").textContent = "0.55";
    }
    scheduleCRTPhysics();
  };
  $("inpG").onchange = scheduleCRTPhysics;
  $("inpGL").onchange = scheduleCRTPhysics;
  $("inpTau").onchange = scheduleCRTPhysics;
  $("btnCertCores").onclick = () => { runInspect(); toast("Certified persistent dark memories"); };

  $("btnAddNode").onclick = () => {
    pushUndo();
    const idx = state.nodes.length;
    const ang = idx * 1.1;
    state.nodes.push({ label: `N${idx}`, role: "relay", x: 460 + Math.cos(ang) * 150, y: 230 + Math.sin(ang) * 110, z: "0", u: "0", theta: 0.5 });
    state.selectedNode = idx;
    state.history.forEach((row) => { if (Array.isArray(row)) row.push(0); });
    refreshSelectors(); fitCamera(); renderAll(); refreshCRTPhysics();
  };
  $("btnWireMode").onclick = () => (state.wireMode ? exitWireMode() : enterWireMode());
  $("btnWireCommit").onclick = () => commitWireTo(state.selectedNode);
  $("btnWireCancel").onclick = exitWireMode;
  $("btnLayout").onclick = () => { pushUndo(); autoLayeredLayout(); };
  $("btnFit").onclick = fitCamera;

  $("btnExportJson").onclick = () => {
    const blob = new Blob([JSON.stringify({ title: state.activePreset?.title || "custom_circuit", nodes: state.nodes, edges: state.edges }, null, 2)], { type: "application/json" });
    const url = URL.createObjectURL(blob);
    const a = document.createElement("a");
    a.href = url;
    a.download = `${state.activePresetId || "theia_circuit"}.json`;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 800);
    toast("Saved circuit .json file");
  };
  $("btnImportJson").onclick = () => $("fileImportJson").click();
  $("fileImportJson").onchange = async (ev) => {
    const f = ev.target.files && ev.target.files[0];
    if (!f) return;
    try {
      const obj = JSON.parse(await f.text());
      if (!Array.isArray(obj.nodes)) throw new Error("Circuit file must contain a nodes array");
      loadPreset({ id: "imported_circuit", category: "Imported File", title: obj.title || f.name, law_summary: "Custom user circuit loaded from file.", nodes: obj.nodes, edges: obj.edges || [], probes: obj.probes || [] });
      toast(`Loaded ${f.name}`);
    } catch (err) {
      toast("Load failed: " + err.message);
    } finally {
      ev.target.value = "";
    }
  };

  $("btnAcceptGhost").onclick = () => {
    if (!state.ghostEdits) return;
    pushUndo();
    state.ghostEdits.forEach((e) => {
      state.edges.push({ target: Number(e.target), sign: Number(e.sign), mult: Number(e.mult), factors: (e.factors || []).map(Number) });
    });
    state.ghostEdits = null;
    $("ghostBar").classList.remove("show");
    renderAll(); runInspect(); refreshCRTPhysics();
    toast("Applied suggested wire edits to bench!");
  };
  $("btnDismissGhost").onclick = () => { state.ghostEdits = null; $("ghostBar").classList.remove("show"); renderGraph(); };

  $("btnModeReturn").onclick = () => setCrtMode("return");
  $("btnModePhase").onclick = () => setCrtMode("phase");
  $("chkPosZoom").onchange = refreshCRTPhysics;
  $("selPhaseY").onchange = () => { state.phaseY = Number($("selPhaseY").value); refreshCRTPhysics(); };

  $("edLabel").onchange = () => { pushUndo(); state.nodes[state.selectedNode].label = $("edLabel").value; refreshSelectors(); renderAll(); };
  $("edRole").onchange = () => { pushUndo(); state.nodes[state.selectedNode].role = $("edRole").value; renderGraph(); };
  $("edZ").onchange = () => { pushUndo(); state.nodes[state.selectedNode].z = $("edZ").value; renderAll(); refreshCRTPhysics(); };
  $("edU").onchange = () => { pushUndo(); state.nodes[state.selectedNode].u = $("edU").value; renderAll(); refreshCRTPhysics(); };
  $("edTheta").onchange = () => { pushUndo(); state.nodes[state.selectedNode].theta = Number($("edTheta").value); renderAll(); refreshCRTPhysics(); };
  $("rngU").oninput = () => {
    const v = Number($("rngU").value).toFixed(2);
    state.nodes[state.selectedNode].u = v;
    $("edU").value = v;
    renderGraph();
    scheduleCRTPhysics();
  };
  $("btnZeroU").onclick = () => { pushUndo(); state.nodes[state.selectedNode].u = "0"; renderAll(); refreshCRTPhysics(); };
  $("btnZapZero").onclick = () => { pushUndo(); state.nodes[state.selectedNode].z = "0"; state.history.push(state.nodes.map((nd) => parseNum(nd.z))); renderAll(); refreshCRTPhysics(); };
  $("btnZapSpike").onclick = () => { pushUndo(); state.nodes[state.selectedNode].z = "99/100"; state.history.push(state.nodes.map((nd) => parseNum(nd.z))); renderAll(); refreshCRTPhysics(); };
  $("btnDelNode").onclick = () => {
    if (state.nodes.length <= 1) { toast("Keep at least 1 node"); return; }
    pushUndo();
    const rem = state.selectedNode;
    state.nodes.splice(rem, 1);
    state.edges = state.edges
      .filter((e) => e.target !== rem && !(e.factors || []).includes(rem))
      .map((e) => ({ target: e.target > rem ? e.target - 1 : e.target, sign: e.sign, mult: e.mult, factors: (e.factors || []).map((f) => (f > rem ? f - 1 : f)) }));
    state.mutedEdges.clear();
    state.selectedNode = Math.max(0, rem - 1);
    state.history = [state.nodes.map((nd) => parseNum(nd.z))];
    refreshSelectors(); renderAll(); refreshCRTPhysics();
  };
  $("btnQAdd").onclick = () => {
    pushUndo();
    const s = Number($("qSign").value), m = Math.max(1, Number($("qMult").value) || 1);
    const facs = [Number($("qF1").value)];
    if (Number($("qF2").value) >= 0) facs.push(Number($("qF2").value));
    state.edges.push({ target: state.selectedNode, sign: s, mult: m, factors: facs });
    renderAll(); runInspect(); refreshCRTPhysics();
  };
  $("btnRunInspect").onclick = () => { runInspect(); toast("Completed circuit health check"); };

  $("btnSolveInv").onclick = solveInverseOneStep;
  $("btnApplyInv").onclick = async () => {
    const s = state.lastInvSol;
    if (!s || !s.feasible) return;
    pushUndo();
    state.nodes[s.target_coord].u = s.u_exact_str;
    await doSteps(1, false);
    toast(`Applied exact push u* = ${s.u_exact_str}`);
  };
  $("btnSynth").onclick = runSynthesizeRepair;
  $("btnRunBptt").onclick = runBpttTable;
  $("btnRunSafety").onclick = runSafetyCard;

  $("btnStressTime").onclick = () => runStressMode("time_stress_test");
  $("btnStressHeadroom").onclick = () => runStressMode("headroom_section");
  $("btnStressProv").onclick = () => runStressMode("provenance_rank");

  $("btnRunActiveRecovery").onclick = runActiveWireRecovery;
  $("btnRunPassiveRecovery").onclick = runPassiveWireRecovery;
  $("btnRunForestClean").onclick = () => runForestProbe(false);
  $("btnRunForestCycle").onclick = () => runForestProbe(true);

  $("selMorphCluster").onchange = () => { populateMorphDropdown(); inspectMorphSystem("stressed", false); };
  $("selMorphSystem").onchange = () => inspectMorphSystem("stressed", false);
  $("btnMorphLoadCalm").onclick = () => inspectMorphSystem("calm", true);
  $("btnMorphLoadStress").onclick = () => inspectMorphSystem("stressed", true);
  $("btnMorphLoadRepair").onclick = () => inspectMorphSystem("matched_repair", true);
  $("btnMorphLoadWrong").onclick = () => inspectMorphSystem("wrong_medicine", true);
  $("btnMorphCompareTwins").onclick = () => runMorphTwinOverlay(false);
  $("btnMorphOverlayBench").onclick = () => runMorphTwinOverlay(true);
  $("btnMorphObstructions").onclick = showMorphObstructions;

  $("btnToggleRack").onclick = () => {
    $("rightRack").classList.toggle("collapsed");
    $("btnToggleRack").textContent = $("rightRack").classList.contains("collapsed") ? "\u25c2 Rack" : "Rack \u25b8";
    setTimeout(fitCamera, 120);
  };
  $("btnDualScreen").onclick = () => {
    if (IS_READOUTS_VIEW) { window.close(); return; }
    if (document.body.classList.contains("graph-only-mode")) {
      document.body.classList.remove("graph-only-mode");
      $("btnDualScreen").textContent = "Dual Screen \u29c9";
      if (readoutsWin && !readoutsWin.closed) readoutsWin.close();
      readoutsWin = null;
      setTimeout(fitCamera, 80);
      return;
    }
    readoutsWin = window.open(`${window.location.origin}/?view=readouts`, "THEIA_Readouts_Monitor", "width=1300,height=900");
    document.body.classList.add("graph-only-mode");
    $("btnDualScreen").textContent = "Dock Readouts";
    setTimeout(() => { fitCamera(); broadcastSync(); }, 250);
  };

  document.querySelectorAll(".rtab").forEach((t) => { t.onclick = () => switchTab(t.dataset.tab); });
  document.querySelectorAll(".domain-pill").forEach((p) => { p.onclick = () => applyDomainFilter(p.dataset.spoke, p.dataset.firstDrawer || ""); });

  setInterval(() => { fetch("/api/heartbeat", { method: "POST", body: "{}" }).catch(() => {}); }, 3000);
  window.addEventListener("beforeunload", () => {
    if (IS_READOUTS_VIEW && syncChan) syncChan.postMessage({ type: "readouts_closed" });
  });
  window.addEventListener("resize", () => { if (!IS_READOUTS_VIEW) fitCamera(); if (tourState.active) positionTourSpotlight(); });

  // PUBLIC PLUGIN API FOR INSTALLED SPOKES
  window.THEIA_STUDIO = {
    postJson,
    toast,
    loadPreset,
    autoLayout: autoLayeredLayout,
    fitCamera,
    switchTab,
    doSteps,
    startTour,
    renderReceiptDetails,
    getState: () => ({ nodes: state.nodes, edges: state.edges, tick: state.tick, selectedNode: state.selectedNode }),
    graphPayload,
  };

  // BOOT
  const bootParams = new URLSearchParams(window.location.search);
  if (!IS_READOUTS_VIEW) {
    if (bootParams.get("mode") === "workbench" || window.location.pathname === "/workbench") {
      try { sessionStorage.setItem("theia_workbench_unlocked", "1"); } catch (_e) {}
    } else if (window.location.pathname === "/") {
      let unlocked = false;
      try { unlocked = sessionStorage.getItem("theia_workbench_unlocked") === "1"; } catch (_e) {}
      if (!unlocked) {
        window.location.replace("/start");
        return;
      }
    }
  }
  if (IS_READOUTS_VIEW) {
    if (syncChan) syncChan.postMessage({ type: "request_sync" });
  } else {
    fetch("/api/presets")
      .then((r) => r.json())
      .then((data) => {
        state.presets = data.presets || [];
        state.basics = data.basics || [];
        state.findings = data.findings_atlas || [];
        state.ecosystem = data.ecosystem_directory || [];
        renderPresetDrawer();
        renderGuideDrawer();
        const reqSpoke = bootParams.get("spoke") || "";
        const reqTab = bootParams.get("tab") || "";
        let initialPreset = state.presets[0] || null;
        if (reqSpoke) {
          let firstDr = "";
          document.querySelectorAll(".domain-pill").forEach((p) => {
            if (p.dataset.spoke === reqSpoke) firstDr = p.dataset.firstDrawer || "";
          });
          applyDomainFilter(reqSpoke, firstDr);
          const spokePreset = state.presets.find((p) => (p.spoke_id || "core") === reqSpoke);
          if (spokePreset) initialPreset = spokePreset;
        }
        if (initialPreset) loadPreset(initialPreset);
        if (reqTab) switchTab(reqTab);
      })
      .catch(() => {});
  }
})();
