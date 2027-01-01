/* THEIA Standalone Full-Screen Museum Exhibit & Hands-On Walkthrough (`100vw x 100vh`)
 *
 * Mode A — 72-Second Full-Screen Science Museum Film:
 *   - Every physical piece enters at rest, holds completely still to establish itself, and moves at
 *     calm quarter-speed (~4.8s per flywheel revolution, ~4s per channel transit).
 *   - Movement I (0s–28s): Core alone -> Outward Work -> Outside Environment -> Friction Shoe (slack).
 *   - Movement II (28s–45.5s): Surge & Surface Mirage -> Brake drag -> Wheel stalls & stays stuck.
 *   - Movement III (45.5s–57.5s): THEIA's visual language translates onto the blueprint ONE symbol at a time.
 *   - Movement IV (57.5s–72s): Unhurried cross-domain substitutions onto the identical glowing circuit.
 *
 * Mode B — Full-Screen Hands-On Interactive Exhibit (Steps 1–8):
 *   - Same open dark gallery stage + concise bottom floating museum plaque (zero sidebar clutter).
 */
(function () {
  "use strict";

  const G = 11.0 / 32.0;
  const GL = 0.5;
  const TAU = 1.0 / 1048576.0;
  const SVG_NS = ["http:", "", "www.w3.org", "2000", "svg"].join("/");

  const $ = (id) => document.getElementById(id);
  const SPOKES = Array.isArray(window.THEIA_SPOKE_META) ? window.THEIA_SPOKE_META : [];

  function makeSvg(tag, attrs) {
    const el = document.createElementNS(SVG_NS, tag);
    if (attrs) {
      Object.keys(attrs).forEach((k) => el.setAttribute(k, String(attrs[k])));
    }
    return el;
  }

  function clamp01(v) {
    if (!Number.isFinite(v) || v <= 0) return 0;
    return v >= 0.999 ? 0.999 : v;
  }

  function smoothstep(a, b, x) {
    const t = Math.max(0, Math.min(1, (x - a) / Math.max(1e-6, b - a)));
    return t * t * (3 - 2 * t);
  }

  function lerp(a, b, t) {
    return a + (b - a) * t;
  }

  function deadzone(y) {
    return y > TAU ? y - TAU : (y < -TAU ? y + TAU : 0.0);
  }

  function formatTime(sec) {
    const s = Math.max(0, Math.floor(sec));
    const m = Math.floor(s / 60);
    const rem = s % 60;
    return `${m}:${rem < 10 ? "0" : ""}${rem}`;
  }

  /* Exact local Cost-and-Strain step (`g = 11/32, g_L = 1/2, tau = 2^-20`) */
  function stepCircuitOnce(nodes, edges) {
    const n = nodes.length;
    const zPrev = nodes.map((nd) => clamp01(Number(nd.z) || 0));
    const zNext = new Array(n).fill(0);
    for (let i = 0; i < n; i++) {
      const nd = nodes[i];
      if (nd.pinned) {
        zNext[i] = zPrev[i];
        continue;
      }
      const u = Math.max(0, Number(nd.u) || 0);
      let sSum = 0.0;
      let dSum = 0.0;
      for (let eIdx = 0; eIdx < edges.length; eIdx++) {
        const e = edges[eIdx];
        if (e.target !== i) continue;
        let prod = 1.0;
        for (let f = 0; f < e.factors.length; f++) {
          prod *= zPrev[e.factors[f]] || 0.0;
        }
        const term = (Number(e.mult) || 1) * prod;
        if (e.sign === 1) sSum += term;
        else if (e.sign === -1) sSum -= term;
        dSum += Math.abs(term);
      }
      const num = u + G * sSum;
      const den = GL + Math.abs(u) + G * dSum;
      const y = den > 0 ? deadzone(num / den) : 0.0;
      const r = nd.rate !== undefined ? Number(nd.rate) : 1.0;
      zNext[i] = clamp01((1.0 - r) * zPrev[i] + r * y);
    }
    for (let i = 0; i < n; i++) {
      nodes[i].z = zNext[i];
    }
  }

  /* ============================================================================
   * 72-SECOND DETERMINISTIC MUSEUM FILM TIMELINE & WORLD SUBSTITUTIONS
   * ============================================================================ */
  const FILM_DURATION = 72.0;
  const FILM_POS = {
    inNode: { x: 330, y: 355 },
    coreNode: { x: 640, y: 215 },
    outNode: { x: 950, y: 355 },
  };
  const FILM_EDGES = [
    { target: 1, sign: 1, mult: 8, factors: [1, 1] }, // Core self-loop
    { target: 2, sign: 1, mult: 5, factors: [1] },    // Core -> Output green push
    { target: 2, sign: 1, mult: 3, factors: [0] },    // Inflow -> Output green push
    { target: 1, sign: 0, mult: 6, factors: [0] },    // Inflow -> Core orange brake
  ];

  const WORLD_SKINS = [
    {
      id: "flywheel",
      name: "Mechanical Flywheel",
      labels: ["Incoming Load", "Flywheel Momentum", "Outward Work"],
    },
    {
      id: "aquifer",
      name: "Watershed & Aquifer",
      labels: ["Pumping Demand", "Aquifer Water Table", "Crop Harvest"],
    },
    {
      id: "team",
      name: "Team & Community",
      labels: ["Crunch Pressure", "Shared Team Trust", "Shipped Output"],
    },
    {
      id: "network",
      name: "Oversight Network",
      labels: ["Task Flood", "Review Capacity", "Apparent Throughput"],
    },
  ];

  /* Precompute deterministic film trajectory (dt = 0.05s -> 1,441 samples) so scrubbing to any
   * second preserves exact stillness windows and quarter-speed cumulative angles/phases!
   */
  const FILM_TABLE = (function buildDeterministicFilmTable() {
    const dt = 0.05;
    const steps = Math.round(FILM_DURATION / dt);
    const rows = [];

    let wheelAngle = 0.0;
    let inPhase = 0.0;
    let outPhase = 0.0;
    let wirePhase = 0.0;

    // Real Cost-and-Strain 3-node state driving Movement II & Movement III
    const sim = [
      { z: 0.34, u: 0.45, rate: 0.045 },
      { z: 0.74, u: 0.0, rate: 0.022 },
      { z: 0.58, u: 0.0, rate: 0.05 },
    ];

    for (let k = 0; k <= steps; k++) {
      const t = k * dt;

      // Movement I element visibility & stillness-before-motion gates:
      const coreAlpha = smoothstep(0.2, 1.4, t);
      const coreMotionGate = smoothstep(3.6, 5.6, t); // 0.0s..3.6s: 100% STILL

      const outChanAlpha = smoothstep(8.0, 9.4, t);
      const outFlowGate = smoothstep(11.2, 12.8, t); // 8.0s..11.2s: channel visible & 100% STILL

      const inChanAlpha = smoothstep(15.0, 16.4, t);
      const inFlowGate = smoothstep(18.2, 19.8, t); // 15.0s..18.2s: channel visible & 100% STILL

      const brakeAlpha = smoothstep(22.0, 23.6, t); // 22.0s..28.0s: shoe visible, 100% STILL & SLACK

      // Drive Cost-and-Strain dynamics during Movement II (28.0s..45.5s)
      let z0 = 0.34;
      let z1 = 0.74 * coreMotionGate;
      let z2 = 0.54 * outFlowGate + 0.08 * inFlowGate;
      let u0 = 0.45 * inFlowGate;
      let brakeClamp = 0.0;

      if (t >= 28.0 && t < 45.5) {
        let uSurge = 0.45;
        if (t < 40.6) {
          uSurge = 0.45 + 2.35 * smoothstep(28.0, 31.8, t);
        } else {
          uSurge = 2.80 - 2.35 * smoothstep(40.6, 42.2, t);
        }
        sim[0].u = uSurge;
        stepCircuitOnce(sim, FILM_EDGES);
        u0 = uSurge;
        z0 = sim[0].z;
        z1 = t > 39.8 ? sim[1].z * (1.0 - smoothstep(39.4, 40.6, t)) : sim[1].z;
        z2 = sim[2].z;
        if (t < 40.8) {
          brakeClamp = smoothstep(31.4, 34.6, t);
        } else {
          brakeClamp = 1.0 - smoothstep(40.8, 42.5, t);
        }
      } else if (t >= 45.5) {
        // Movement III & IV: gentle, healthy breathing state on the overlaid THEIA map
        const gentle = 0.5 - 0.5 * Math.cos(Math.max(0, t - 55.0) * 0.45);
        u0 = 0.65 + 0.35 * gentle;
        z0 = 0.38 + 0.10 * gentle;
        z1 = 0.72 - 0.06 * gentle;
        z2 = 0.64 + 0.05 * gentle;
        brakeClamp = 0.25 * smoothstep(53.5, 55.5, t);
      }

      // Quarter-speed physical motion (~1.30 rad/s max -> ~4.8s per full revolution; ~0.23 cycles/s channel flow)
      const wheelOmega = z1 > 0.03 ? 1.32 * (z1 / 0.74) : 0.0;
      const inSpeed = inFlowGate > 0.01 ? (0.19 + 0.16 * (u0 / 2.8)) * inFlowGate : 0.0;
      const outSpeed = outFlowGate > 0.01 ? (0.10 + 0.26 * z2) * outFlowGate : 0.0;

      // Movement III: One-symbol-at-a-time THEIA translation (45.5s..57.5s)
      const theiaCoreAlpha = smoothstep(45.8, 47.4, t);  // Beat 7: Core circle + curved self-loop alone
      const theiaPushAlpha = smoothstep(49.6, 51.2, t);  // Beat 8: In/Out circles + solid green push wires
      const theiaBrakeAlpha = smoothstep(53.6, 55.2, t); // Beat 9: Dashed orange brake T-bar
      const wireMotionGate = smoothstep(54.8, 56.2, t);  // Beads stay still while symbols draw in, then glide slowly

      rows.push({
        t,
        coreAlpha,
        outChanAlpha,
        inChanAlpha,
        brakeAlpha,
        brakeClamp,
        u0,
        z0,
        z1,
        z2,
        wheelOmega,
        wheelAngle,
        inPhase,
        outPhase,
        inFlowGate,
        outFlowGate,
        theiaCoreAlpha,
        theiaPushAlpha,
        theiaBrakeAlpha,
        wireMotionGate,
        wirePhase,
      });

      wheelAngle += wheelOmega * dt;
      inPhase = (inPhase + inSpeed * dt) % 1.0;
      outPhase = (outPhase + outSpeed * dt) % 1.0;
      wirePhase = (wirePhase + 0.24 * wireMotionGate * dt) % 1.0;
    }
    return rows;
  })();

  function sampleFilmAt(tSec) {
    const clamped = Math.max(0, Math.min(FILM_DURATION, tSec));
    const idxF = (clamped / FILM_DURATION) * (FILM_TABLE.length - 1);
    const i0 = Math.floor(idxF);
    const i1 = Math.min(FILM_TABLE.length - 1, i0 + 1);
    const f = idxF - i0;
    const a = FILM_TABLE[i0];
    const b = FILM_TABLE[i1];
    const out = {};
    Object.keys(a).forEach((k) => {
      out[k] = a[k] + (b[k] - a[k]) * f;
    });
    return out;
  }

  function captionForFilmTime(t, overrideWorld) {
    if (overrideWorld !== null && t >= 57.5) {
      const caps = [
        "Mechanical system: heavy intake boosts outward flow briefly right while drag stalls the flywheel.",
        "Watershed & aquifer: heavy pumping raises this season's harvest right until the water table collapses.",
        "Team & community: sustained crunch inflates short-term completions while quietly burning out shared trust.",
        "Oversight network: flooding tasks inflates apparent throughput while starving review capacity.",
      ];
      return { kicker: "MOVEMENT IV · SAME STRUCTURE, DIFFERENT WORLDS", line: caps[overrideWorld] || caps[0] };
    }
    if (t < 3.6) {
      return {
        kicker: "MOVEMENT I · ESTABLISHING THE SYSTEM",
        line: "Many systems carry an internal core that holds momentum once it is built up.",
      };
    }
    if (t < 8.0) {
      return {
        kicker: "MOVEMENT I · ESTABLISHING THE SYSTEM",
        line: "Once turning, its own inertia keeps it moving smoothly.",
      };
    }
    if (t < 15.0) {
      return {
        kicker: "MOVEMENT I · ESTABLISHING THE SYSTEM",
        line: "While that core turns, it drives steady work out into the world.",
      };
    }
    if (t < 22.0) {
      return {
        kicker: "MOVEMENT I · ESTABLISHING THE SYSTEM",
        line: "Pressure also arrives from the outside environment, pushing extra demand straight through.",
      };
    }
    if (t < 28.0) {
      return {
        kicker: "MOVEMENT I · ESTABLISHING THE SYSTEM",
        line: "Every incoming load carries a quiet side effect: internal friction linked back toward the core.",
      };
    }
    if (t < 32.8) {
      return {
        kicker: "MOVEMENT II · HIDDEN STRAIN",
        line: "When outside demand surges, surface output can look stronger than ever...",
      };
    }
    if (t < 38.0) {
      return {
        kicker: "MOVEMENT II · HIDDEN STRAIN",
        line: "...right while rising internal drag presses against the core and drains its speed.",
      };
    }
    if (t < 45.5) {
      return {
        kicker: "MOVEMENT II · RUPTURE & AFTERMATH",
        line: "Once that internal momentum stalls, simply easing the load afterward cannot start it turning again.",
      };
    }
    if (t < 49.6) {
      return {
        kicker: "MOVEMENT III · TRANSLATING INTO THEIA",
        line: "THEIA draws each moving part as a circle—and self-sustaining momentum as a curved green loop.",
      };
    }
    if (t < 53.6) {
      return {
        kicker: "MOVEMENT III · TRANSLATING INTO THEIA",
        line: "Forces that drive activity forward become solid green push arrows.",
      };
    }
    if (t < 57.5) {
      return {
        kicker: "MOVEMENT III · TRANSLATING INTO THEIA",
        line: "And strain that damps a part down becomes a dashed orange brake.",
      };
    }
    if (t < 62.3) {
      return {
        kicker: "MOVEMENT IV · SAME STRUCTURE, DIFFERENT WORLDS",
        line: "Substitute an aquifer: heavy pumping boosts this season's harvest right until the water table collapses.",
      };
    }
    if (t < 67.1) {
      return {
        kicker: "MOVEMENT IV · SAME STRUCTURE, DIFFERENT WORLDS",
        line: "Substitute a team: sustained crunch inflates short-term completions while quietly burning out shared trust.",
      };
    }
    return {
      kicker: "MOVEMENT IV · SAME STRUCTURE, DIFFERENT WORLDS",
      line: "Different worlds. Identical dynamics. See the strain before the core stalls, and you can repair it in time.",
    };
  }

  /* ============================================================================
   * HANDS-ON INTERACTIVE EXHIBIT STEPS (MODE B, STEPS 1..8, FULL-SCREEN STAGE)
   * ============================================================================ */
  const LESSONS = [
    {
      kicker: "STEP 1 OF 8 · COMPONENTS",
      shortTitle: "Component",
      title: "A Component: Resting vs. Active",
      prose:
        "Each circle tracks one part of a system from <b>0.00</b> (at rest) to <b>1.00</b> (full capacity). Drag vertically inside the circle—or move the slider—past the dashed <b>0.50</b> ring to wake it up.",
      showTransport: false,
      showAutoPlay: false,
      showChart: false,
      showSandbox: false,
      sliders: [{ node: 0, field: "z", label: "Component A · Level", min: 0, max: 0.99, step: 0.01 }],
      build: () => ({
        nodes: [{ label: "Component A", x: 640, y: 265, z: 0.0, u: 0.0, theta: 0.5 }],
        edges: [],
      }),
      actions: [],
      observe: (st) => {
        const z = st.nodes[0].z;
        if (z >= 0.5) {
          st.completed = true;
          return { tone: "lit", text: `Active (${z.toFixed(2)}) — above 0.50, the border ignites warm orange with an outer halo.` };
        }
        if (z > 0.05) {
          return { tone: "", text: `Rising (${z.toFixed(2)}) — still inside the 0.50 threshold ring. Keep dragging upward.` };
        }
        return { tone: "", text: "Resting at 0.00 — calm pewter border indicates an inactive component." };
      },
    },
    {
      kicker: "STEP 2 OF 8 · TIME TICKS",
      shortTitle: "Time",
      title: "Advancing Time: Unfed Activity Settles",
      prose:
        "Time advances in discrete clicks called <b>ticks</b>. Here <b>Component A</b> starts active at <b>0.80</b> with nothing feeding it—click <b>Step 1 Tick</b> to watch natural drag settle it back to rest.",
      showTransport: true,
      showAutoPlay: false,
      showChart: false,
      showSandbox: false,
      sliders: [{ node: 0, field: "z", label: "Component A · Level", min: 0, max: 0.99, step: 0.01 }],
      build: () => ({
        nodes: [{ label: "Component A", x: 640, y: 265, z: 0.8, u: 0.0, theta: 0.5 }],
        edges: [],
      }),
      actions: [
        {
          label: "Restore to 0.80",
          run: (st) => {
            st.nodes[0].z = 0.8;
          },
        },
      ],
      observe: (st) => {
        if (st.tick >= 1 && st.nodes[0].z < 0.05) {
          st.completed = true;
          return { tone: "good", text: `Tick ${st.tick}: settled cleanly to 0.00. Without ongoing drive or self-memory, activity cools to rest.` };
        }
        return { tone: "lit", text: `Component A is lit at ${st.nodes[0].z.toFixed(2)}. Click Step 1 Tick to advance time.` };
      },
    },
    {
      kicker: "STEP 3 OF 8 · GREEN PUSH WIRES",
      shortTitle: "Green Push",
      title: "Green Push Wires: Bounded Forward Drive",
      prose:
        "A <span class=\"hl-green\">solid green arrow</span> pushes Target up on the next tick. Click <b>Step 1 Tick</b>—then adjust <b>&minus;</b> or <b>+</b> directly on the wire badge to see how every push saturates smoothly below <b>1.00</b>.",
      showTransport: true,
      showAutoPlay: false,
      showChart: false,
      showSandbox: false,
      sliders: [{ node: 0, field: "z", label: "Source · Held Level", min: 0, max: 0.99, step: 0.01 }],
      build: () => ({
        nodes: [
          { label: "Source", x: 440, y: 265, z: 0.85, u: 0.0, theta: 0.5, pinned: true },
          { label: "Target", x: 840, y: 265, z: 0.0, u: 0.0, theta: 0.5 },
        ],
        edges: [{ target: 1, sign: 1, mult: 4, factors: [0], editable: true }],
      }),
      actions: [],
      observe: (st) => {
        const tgt = st.nodes[1].z;
        const m = st.edges[0].mult;
        if (st.tick >= 1 && tgt >= 0.5) {
          st.completed = true;
          return { tone: "good", text: `Target lit up at ${tgt.toFixed(2)} (wire +${m}). Lower the wire badge to +1 and step again to see it drop below 0.50.` };
        }
        if (st.tick >= 1) {
          return { tone: "", text: `With wire +${m}, Target settled at ${tgt.toFixed(2)} (below the 0.50 threshold).` };
        }
        return { tone: "", text: "Source is active on the left; click Step 1 Tick to send its push across." };
      },
    },
    {
      kicker: "STEP 4 OF 8 · OUTSIDE INPUT",
      shortTitle: "Outside Input",
      title: "Outside Input: Pressure From the Environment",
      prose:
        "Wires carry signals <i>between</i> components; <span class=\"hl-orange\">Outside Input</span> feeds an entry point continuously from the surrounding world. Click <b>Step 1 Tick</b> twice (or <b>Auto-Step</b>) to watch the wave travel end-to-end.",
      showTransport: true,
      showAutoPlay: true,
      showChart: false,
      showSandbox: false,
      sliders: [{ node: 0, field: "u", label: "Source · Outside Input", min: 0, max: 3.0, step: 0.1, outside: true }],
      build: () => ({
        nodes: [
          { label: "Source", x: 440, y: 265, z: 0.0, u: 1.5, theta: 0.5 },
          { label: "Target", x: 840, y: 265, z: 0.0, u: 0.0, theta: 0.5 },
        ],
        edges: [{ target: 1, sign: 1, mult: 5, factors: [0], editable: true }],
      }),
      actions: [
        {
          label: "Cut Input (0.0)",
          run: (st) => {
            st.nodes[0].u = 0.0;
          },
        },
        {
          label: "Feed Input (1.5)",
          run: (st) => {
            st.nodes[0].u = 1.5;
          },
        },
      ],
      observe: (st) => {
        const u = st.nodes[0].u;
        const s = st.nodes[0].z;
        const t = st.nodes[1].z;
        if (st.tick >= 2 && t >= 0.5) {
          st.completed = true;
          return { tone: "good", text: `End-to-end flow: Outside Input (${u.toFixed(1)}) drives Source (${s.toFixed(2)}), lighting Target (${t.toFixed(2)}).` };
        }
        return { tone: "lit", text: `Outside Input is ${u.toFixed(1)}. Step twice to propagate through Source into Target.` };
      },
    },
    {
      kicker: "STEP 5 OF 8 · STRAIN & BRAKES",
      shortTitle: "Orange Brake",
      title: "Orange Brake Wires: Smooth Denominator Strain",
      prose:
        "An <span class=\"hl-orange\">orange dashed T-bar</span> adds strain to the denominator—like the friction shoe on the flywheel—smoothly dividing output down toward zero without ever yanking a component negative.",
      showTransport: true,
      showAutoPlay: true,
      showChart: false,
      showSandbox: false,
      sliders: [
        { node: 1, field: "u", label: "Strain / Friction · Input", min: 0, max: 3.0, step: 0.1, outside: true },
      ],
      build: () => ({
        nodes: [
          { label: "Drive Source", x: 400, y: 315, z: 0.75, u: 1.5, theta: 0.5 },
          { label: "Strain / Friction", x: 640, y: 155, z: 0.0, u: 0.0, theta: 0.5 },
          { label: "System Output", x: 880, y: 315, z: 0.68, u: 0.0, theta: 0.5 },
        ],
        edges: [
          { target: 2, sign: 1, mult: 5, factors: [0], editable: false },
          { target: 2, sign: 0, mult: 7, factors: [1], editable: true },
        ],
      }),
      actions: [
        {
          label: "Apply Heavy Strain (2.2) x2",
          run: (st, stepFn) => {
            st.nodes[1].u = 2.2;
            stepFn(2);
          },
        },
        {
          label: "Release Strain (0.0) x2",
          run: (st, stepFn) => {
            st.nodes[1].u = 0.0;
            stepFn(2);
          },
        },
      ],
      observe: (st) => {
        const br = st.nodes[1].z;
        const out = st.nodes[2].z;
        if (br > 0.45 && out < 0.45) {
          st.completed = true;
          return { tone: "good", text: `Brake engaged: Drive Source is still pushing (${st.nodes[0].z.toFixed(2)}), yet strain damped Output smoothly to ${out.toFixed(2)}.` };
        }
        return { tone: "lit", text: `Output is ${out.toFixed(2)} under Strain ${br.toFixed(2)}. Raise Strain / Friction and step.` };
      },
    },
    {
      kicker: "STEP 6 OF 8 · MEMORY LOOPS",
      shortTitle: "Memory Loop",
      title: "Self-Sustaining Loops: Holding State on Their Own",
      prose:
        "A curved <span class=\"hl-green\">+8² Loop</span> feeds a component back into itself squared (`level × level`). Tiny ripples (`0.15`) wash back to zero, while any push above <b>0.24</b> locks in and sustains itself at <b>0.76</b> with zero outside input.",
      showTransport: true,
      showAutoPlay: false,
      showChart: false,
      showSandbox: false,
      sliders: [{ node: 0, field: "z", label: "Core Memory · Level", min: 0, max: 0.99, step: 0.01 }],
      build: () => ({
        nodes: [{ label: "Core Memory", x: 640, y: 280, z: 0.0, u: 0.0, theta: 0.5 }],
        edges: [{ target: 0, sign: 1, mult: 8, factors: [0, 0], editable: false }],
      }),
      actions: [
        {
          label: "1. Small Nudge (0.15) x5",
          run: (st, stepFn) => {
            st.nodes[0].z = 0.15;
            st.nodes[0].u = 0.0;
            stepFn(5);
          },
        },
        {
          label: "2. Strong Push (0.45) x5 in Dark",
          run: (st, stepFn) => {
            st.nodes[0].z = 0.45;
            st.nodes[0].u = 0.0;
            stepFn(5);
          },
        },
      ],
      observe: (st) => {
        const z = st.nodes[0].z;
        if (st.tick >= 3 && z > 0.7) {
          st.completed = true;
          return { tone: "good", text: `Locked ON at ${z.toFixed(2)} with 0.0 outside input! Step as many ticks as you want—it holds its own momentum.` };
        }
        if (st.tick >= 1 && z < 0.05) {
          return { tone: "", text: "Filtered back to 0.00 because 0.15 sat below the 0.24 ignition point. Now try button 2." };
        }
        return { tone: "", text: `Core Memory is ${z.toFixed(2)} (ignition point is 0.24).` };
      },
    },
    {
      kicker: "STEP 7 OF 8 · THE TIPPING CLIFF",
      shortTitle: "Tipping Cliff",
      title: "Catching Strain Before the Cliff vs. After",
      prose:
        "Relieve <span class=\"hl-orange\">Hidden Strain</span> <i>before</i> it crosses <b>0.55</b> (buttons 1 &rarr; 2), and <span class=\"hl-green\">Core Reserve</span> rebounds cleanly. Let Strain cross <b>0.55</b> (buttons 3 &rarr; 4), and Reserve stays stalled at <b>0.00</b> even after strain disappears.",
      showTransport: true,
      showAutoPlay: false,
      showChart: true,
      showSandbox: false,
      sliders: [
        { node: 0, field: "z", label: "Hidden Strain", min: 0, max: 0.95, step: 0.01, outside: true },
      ],
      build: () => ({
        nodes: [
          { label: "Hidden Strain", x: 430, y: 265, z: 0.15, u: 0.0, theta: 0.55, pinned: true },
          { label: "Core Reserve", x: 820, y: 265, z: 0.76, u: 0.0, theta: 0.5 },
        ],
        edges: [
          { target: 1, sign: 1, mult: 8, factors: [1, 1], editable: false },
          { target: 1, sign: 0, mult: 1, factors: [0], editable: false },
        ],
      }),
      actions: [
        {
          label: "1. Near Cliff (0.50)",
          run: (st, stepFn) => {
            if (st.nodes[1].z < 0.3) st.nodes[1].z = 0.76;
            st.nodes[0].z = 0.5;
            stepFn(5);
          },
        },
        {
          label: "2. Relieve Early -> Rebound",
          run: (st, stepFn) => {
            st.nodes[0].z = 0.1;
            stepFn(5);
          },
        },
        {
          label: "3. Cross Cliff (0.65)",
          run: (st, stepFn) => {
            st.nodes[0].z = 0.65;
            stepFn(8);
          },
        },
        {
          label: "4. Drop Strain Too Late",
          run: (st, stepFn) => {
            st.nodes[0].z = 0.0;
            stepFn(5);
          },
        },
      ],
      observe: (st) => {
        const strain = st.nodes[0].z;
        const core = st.nodes[1].z;
        if (core < 0.05 && strain < 0.05 && st.tick >= 4) {
          st.completed = true;
          return { tone: "warn", text: "Stuck aftermath: Strain is 0.00, yet Core Reserve remains dead at 0.00. Pre-cliff visibility makes repair possible." };
        }
        if (core < 0.1) {
          st.completed = true;
          return { tone: "warn", text: `Rupture! Strain (${strain.toFixed(2)}) crossed 0.55 and Core Reserve collapsed. Now click button 4.` };
        }
        if (strain >= 0.45) {
          return { tone: "lit", text: `Warning window: Reserve still reads ${core.toFixed(2)}, but Strain (${strain.toFixed(2)}) is right at the 0.55 rim—click button 2 to save it.` };
        }
        return { tone: "good", text: `Healthy headroom: Core Reserve holds steady at ${core.toFixed(2)} under strain ${strain.toFixed(2)}.` };
      },
    },
    {
      kicker: "STEP 8 OF 8 · FULL CIRCLE & SANDBOX",
      shortTitle: "Your Sandbox",
      title: "Drive the Opening System, Build Your Own, or Enter a Domain Lab",
      prose:
        "Here is the complete three-part system from the opening film. Swap its domain skin below, add new parts and wires with the floating bar at the top, or open one of THEIA's specialized domain labs.",
      showTransport: true,
      showAutoPlay: true,
      showChart: true,
      showSandbox: true,
      sliders: [],
      build: () => ({
        nodes: [
          { label: "Crunch Pressure", x: 370, y: 315, z: 0.36, u: 0.5, theta: 0.5 },
          { label: "Shared Team Trust", x: 640, y: 180, z: 0.72, u: 0.0, theta: 0.5, rate: 0.35 },
          { label: "Shipped Output", x: 910, y: 315, z: 0.62, u: 0.0, theta: 0.45 },
        ],
        edges: [
          { target: 1, sign: 1, mult: 8, factors: [1, 1], editable: true },
          { target: 1, sign: 0, mult: 6, factors: [0], editable: true },
          { target: 2, sign: 1, mult: 5, factors: [1], editable: true },
          { target: 2, sign: 1, mult: 3, factors: [0], editable: true },
        ],
      }),
      actions: [
        { label: "Flywheel", run: (st) => applySandboxSkin(st, 0) },
        { label: "Aquifer", run: (st) => applySandboxSkin(st, 1) },
        { label: "Team", run: (st) => applySandboxSkin(st, 2) },
        { label: "Oversight", run: (st) => applySandboxSkin(st, 3) },
      ],
      observe: (st) => {
        if (st.nodes.length >= 3 && st.edges.length >= 3) {
          const core = st.nodes[1].z;
          const out = st.nodes[2].z;
          if (core < 0.18) {
            st.completed = true;
            return { tone: "warn", text: `${st.nodes[1].label} stalled at ${core.toFixed(2)} while ${st.nodes[2].label} is ${out.toFixed(2)}.` };
          }
          return { tone: "good", text: `${st.nodes[1].label}: ${core.toFixed(2)} · ${st.nodes[2].label}: ${out.toFixed(2)}. Click any part to select it.` };
        }
        return { tone: "good", text: `Sandbox (${st.nodes.length} part${st.nodes.length === 1 ? "" : "s"}, ${st.edges.length} wire${st.edges.length === 1 ? "" : "s"}).` };
      },
    },
  ];

  function applySandboxSkin(st, idx) {
    const skin = WORLD_SKINS[idx] || WORLD_SKINS[0];
    if (st.nodes.length >= 3) {
      st.nodes[0].label = skin.labels[0];
      st.nodes[1].label = skin.labels[1];
      st.nodes[2].label = skin.labels[2];
    }
  }

  const state = {
    mode: "film", // "film" | "handson"
    lessonIdx: 0,
    nodes: [],
    edges: [],
    selectedNode: 0,
    tick: 0,
    history: [],
    completedByLesson: new Array(LESSONS.length).fill(false),
    completed: false,
    autoTimer: null,
    draggingPosNode: null,
    draggingLevelNode: null,
    dragStartY: 0,
    dragStartZ: 0,
    pendingWireSign: null,
    pendingWireSource: null,
  };

  const film = {
    t: 0.0,
    playing: true,
    rafId: null,
    lastNow: 0,
    overrideWorld: null,
    lastCaptionText: "",
  };

  /* ============================================================================
   * FULL-SCREEN MUSEUM OPENING FILM RENDERER (MODE A)
   * ============================================================================ */
  function stopFilmLoop() {
    if (film.rafId !== null) {
      cancelAnimationFrame(film.rafId);
      film.rafId = null;
    }
    film.lastNow = 0;
  }

  function startFilmLoop() {
    stopFilmLoop();
    function tick(now) {
      if (state.mode !== "film") {
        film.rafId = null;
        return;
      }
      const dt = film.lastNow > 0 ? Math.min(0.06, (now - film.lastNow) / 1000.0) : 0.016;
      film.lastNow = now;
      if (film.playing) {
        film.t += dt;
        if (film.t >= FILM_DURATION) {
          film.t = FILM_DURATION;
          film.playing = false;
          syncFilmButtons();
        }
      }
      renderFilmScene();
      film.rafId = requestAnimationFrame(tick);
    }
    film.rafId = requestAnimationFrame(tick);
  }

  function syncFilmButtons() {
    const pp = $("btnFilmPlayPause");
    const bar = $("filmWhisperBar");
    if (!pp || !bar) return;
    bar.classList.toggle("paused", !film.playing);
    if (film.playing) {
      pp.innerHTML = "&#10074;&#10074; Pause";
    } else if (film.t >= FILM_DURATION - 0.05) {
      pp.innerHTML = "&#9654; Play Again";
    } else {
      pp.innerHTML = "&#9654; Play";
    }
  }

  function drawPhysicalApparatus(gBack, snap, blueprintDim) {
    const masterOpacity = clamp01(1.0 - 0.72 * blueprintDim);
    if (masterOpacity <= 0.01) return;
    const root = makeSvg("g", { opacity: masterOpacity.toFixed(3) });

    const cx = FILM_POS.coreNode.x;
    const cy = FILM_POS.coreNode.y;
    const fR = 68;

    /* 3. Outside Environment Boundary & Left Intake Conduit (enters at 15.0s, still until 18.2s) */
    if (snap.inChanAlpha > 0.01) {
      const gIn = makeSvg("g", { opacity: snap.inChanAlpha.toFixed(3) });
      // Subtle vertical environment boundary curve
      gIn.appendChild(
        makeSvg("path", {
          d: "M 235 110 Q 210 290, 235 470",
          fill: "none",
          stroke: "rgba(207, 167, 94, 0.25)",
          "stroke-width": 1.6,
          "stroke-dasharray": "7,6",
        })
      );
      const envLbl = makeSvg("text", {
        x: 145,
        y: 312,
        "text-anchor": "middle",
        fill: "rgba(207, 167, 94, 0.65)",
        "font-size": 12,
        "letter-spacing": "0.1em",
      });
      envLbl.textContent = "ENVIRONMENT";
      gIn.appendChild(envLbl);

      // Intake guide rails (x: 110 -> 330, y: 355)
      gIn.appendChild(
        makeSvg("path", {
          d: "M 105 337 L 325 337 M 105 373 L 325 373",
          fill: "none",
          stroke: "#6f6252",
          "stroke-width": 3,
          "stroke-linecap": "round",
        })
      );
      // Lower direct-through conduit (x: 335 -> 945)
      gIn.appendChild(
        makeSvg("path", {
          d: "M 342 364 C 520 422, 760 422, 938 364",
          fill: "none",
          stroke: "rgba(142, 192, 124, 0.22)",
          "stroke-width": 14,
          "stroke-linecap": "round",
        })
      );

      // Slow quarter-speed intake pulses (ONLY after 18.2s stillness window!)
      if (snap.inFlowGate > 0.02) {
        const nPulses = 4;
        for (let k = 0; k < nPulses; k++) {
          const p = (snap.inPhase + k / nPulses) % 1.0;
          const px = lerp(112, 322, p);
          const r = 4.5 + snap.z0 * 4.5;
          gIn.appendChild(
            makeSvg("circle", {
              cx: px.toFixed(1),
              cy: 355,
              r: r.toFixed(1),
              fill: snap.u0 > 1.5 ? "#ff9429" : "#cfa75e",
              opacity: (snap.inFlowGate * (0.45 + 0.45 * Math.sin(p * Math.PI))).toFixed(2),
            })
          );
        }
      }
      root.appendChild(gIn);
    }

    /* 2. Right Outward Work Conduit (enters at 8.0s, still until 11.2s) */
    if (snap.outChanAlpha > 0.01) {
      const gOut = makeSvg("g", { opacity: snap.outChanAlpha.toFixed(3) });
      // Coupling drive shaft/channel from Core wheel down-right to Outward chamber
      gOut.appendChild(
        makeSvg("path", {
          d: `M ${cx + 54} ${cy + 36} L 938 346`,
          fill: "none",
          stroke: snap.z1 > 0.2 ? "rgba(142, 192, 124, 0.36)" : "rgba(95, 88, 79, 0.24)",
          "stroke-width": 10,
          "stroke-linecap": "round",
        })
      );
      // Outflow guide rails (x: 955 -> 1175, y: 355)
      gOut.appendChild(
        makeSvg("path", {
          d: "M 955 337 L 1175 337 M 955 373 L 1175 373",
          fill: "none",
          stroke: "#6f6252",
          "stroke-width": 3,
          "stroke-linecap": "round",
        })
      );

      // Slow quarter-speed outward pulses (ONLY after 11.2s stillness window!)
      if (snap.outFlowGate > 0.02) {
        const nPulses = 4;
        for (let k = 0; k < nPulses; k++) {
          const p = (snap.outPhase + k / nPulses) % 1.0;
          const px = lerp(962, 1168, p);
          const r = 3.2 + snap.z2 * 6.4;
          gOut.appendChild(
            makeSvg("circle", {
              cx: px.toFixed(1),
              cy: 355,
              r: r.toFixed(1),
              fill: snap.z2 >= 0.48 ? "#8ec07c" : "#6b6358",
              opacity: (snap.outFlowGate * (0.3 + snap.z2 * 0.65)).toFixed(2),
            })
          );
        }
      }
      root.appendChild(gOut);
    }

    /* 4. Internal Friction Shoe & Lever (enters at 22.0s completely still & slack until 31.4s) */
    if (snap.brakeAlpha > 0.01) {
      const gBr = makeSvg("g", { opacity: snap.brakeAlpha.toFixed(3) });
      const airGap = (1.0 - snap.brakeClamp) * 18.0;
      const shoeY = cy + fR + 4 + airGap;
      const clamping = snap.brakeClamp > 0.4;
      const brCol = clamping ? "#ff8c2b" : "#786c5e";

      // Linkage arm from Intake chamber (330, 355) to brake pivot beneath wheel
      gBr.appendChild(
        makeSvg("path", {
          d: `M 342 342 Q 490 326, ${cx - 16} ${shoeY + 10}`,
          fill: "none",
          stroke: brCol,
          "stroke-width": (2.8 + snap.brakeClamp * 2.0).toFixed(1),
        })
      );
      // Curved brake shoe cradling bottom rim of the flywheel
      gBr.appendChild(
        makeSvg("path", {
          d: `M ${cx - 38} ${shoeY - 6} Q ${cx} ${shoeY + 9}, ${cx + 38} ${shoeY - 6}`,
          fill: "none",
          stroke: brCol,
          "stroke-width": 7.5,
          "stroke-linecap": "round",
          filter: clamping ? "url(#warmGlow)" : "none",
        })
      );
      root.appendChild(gBr);
    }

    /* 1. Heavy Central Brass Flywheel (enters at 0.2s, 100% motionless until 3.6s, then slow ~1.3 rad/s turn) */
    if (snap.coreAlpha > 0.01) {
      const gCore = makeSvg("g", { opacity: snap.coreAlpha.toFixed(3) });
      const lit = snap.wheelOmega > 0.55;
      const rimCol = lit ? "#ff9d3b" : snap.wheelOmega > 0.08 ? "#ba8746" : "#62584d";

      if (lit) {
        gCore.appendChild(
          makeSvg("circle", {
            cx,
            cy,
            r: fR + 13,
            fill: "none",
            stroke: "#ff8c2b",
            "stroke-width": 2.4,
            opacity: (0.25 + 0.45 * (snap.wheelOmega / 1.32)).toFixed(2),
            filter: "url(#warmGlow)",
          })
        );
      }

      // Machined outer brass rim
      gCore.appendChild(
        makeSvg("circle", {
          cx,
          cy,
          r: fR,
          fill: "#14120f",
          stroke: rimCol,
          "stroke-width": 7.5,
        })
      );
      gCore.appendChild(
        makeSvg("circle", {
          cx,
          cy,
          r: fR - 12,
          fill: "none",
          stroke: "rgba(207, 167, 94, 0.24)",
          "stroke-width": 1.4,
        })
      );

      // 6 Heavy Spokes rotating at quarter-speed
      const deg = (snap.wheelAngle * 180.0) / Math.PI;
      const spokes = makeSvg("g", { transform: `translate(${cx}, ${cy}) rotate(${deg.toFixed(2)})` });
      for (let s = 0; s < 6; s++) {
        const a = (s * Math.PI) / 3.0;
        spokes.appendChild(
          makeSvg("line", {
            x1: 0,
            y1: 0,
            x2: (Math.cos(a) * (fR - 5)).toFixed(1),
            y2: (Math.sin(a) * (fR - 5)).toFixed(1),
            stroke: rimCol,
            "stroke-width": 3.8,
          })
        );
      }
      // Single brass reference pin on spoke 0 so the slow rotation is effortlessly legible to the eye
      spokes.appendChild(
        makeSvg("circle", {
          cx: fR - 16,
          cy: 0,
          r: 4.5,
          fill: lit ? "#ffd5a4" : "#8e8070",
        })
      );
      spokes.appendChild(makeSvg("circle", { cx: 0, cy: 0, r: 11, fill: rimCol }));
      gCore.appendChild(spokes);
      root.appendChild(gCore);
    }

    gBack.appendChild(root);
  }

  function drawSubstitutedWorldSilhouette(gBack, worldIdx, alpha) {
    if (alpha <= 0.01 || worldIdx === 0) return;
    const g = makeSvg("g", { opacity: (alpha * 0.42).toFixed(3) });
    const cx = FILM_POS.coreNode.x;
    const cy = FILM_POS.coreNode.y;
    const lx = FILM_POS.inNode.x;
    const ly = FILM_POS.inNode.y;
    const rx = FILM_POS.outNode.x;
    const ry = FILM_POS.outNode.y;

    if (worldIdx === 1) {
      // Watershed & Underground Aquifer Basin
      g.appendChild(
        makeSvg("rect", {
          x: cx - 150,
          y: cy - 72,
          width: 300,
          height: 144,
          rx: 26,
          fill: "#11181b",
          stroke: "#5c889c",
          "stroke-width": 2.2,
        })
      );
      g.appendChild(
        makeSvg("rect", {
          x: cx - 142,
          y: cy - 10,
          width: 284,
          height: 74,
          rx: 18,
          fill: "rgba(105, 185, 218, 0.35)",
          stroke: "rgba(140, 215, 245, 0.6)",
          "stroke-width": 1.5,
        })
      );
      // Wellhead derrick at left & crop arcs at right
      g.appendChild(
        makeSvg("path", {
          d: `M ${lx - 36} ${ly + 52} L ${lx} ${ly - 68} L ${lx + 36} ${ly + 52} Z M ${lx - 22} ${ly + 10} L ${lx + 22} ${ly + 10}`,
          fill: "none",
          stroke: "#cfa75e",
          "stroke-width": 2.5,
        })
      );
      g.appendChild(
        makeSvg("path", {
          d: `M ${rx - 62} ${ry + 48} Q ${rx} ${ry - 32}, ${rx + 62} ${ry + 48} M ${rx - 42} ${ry + 48} Q ${rx} ${ry - 10}, ${rx + 42} ${ry + 48}`,
          fill: "none",
          stroke: "#8ec07c",
          "stroke-width": 2.6,
        })
      );
    } else if (worldIdx === 2) {
      // Human Team & Community Network
      const pts = [
        [cx, cy - 68],
        [cx - 66, cy + 44],
        [cx + 66, cy + 44],
      ];
      g.appendChild(
        makeSvg("polygon", {
          points: pts.map((p) => p.join(",")).join(" "),
          fill: "none",
          stroke: "#8ec07c",
          "stroke-width": 2.2,
          "stroke-dasharray": "6,5",
        })
      );
      pts.forEach((p) => {
        g.appendChild(makeSvg("circle", { cx: p[0], cy: p[1] - 10, r: 11, fill: "none", stroke: "#cfa75e", "stroke-width": 2.4 }));
        g.appendChild(
          makeSvg("path", {
            d: `M ${p[0] - 18} ${p[1] + 16} Q ${p[0]} ${p[1] + 1}, ${p[0] + 18} ${p[1] + 16}`,
            fill: "none",
            stroke: "#cfa75e",
            "stroke-width": 2.4,
          })
        );
      });
      // Request queue on left & shipped release frame on right
      for (let r = 0; r < 4; r++) {
        g.appendChild(
          makeSvg("rect", {
            x: lx - 44,
            y: ly - 42 + r * 22,
            width: 88,
            height: 13,
            rx: 4,
            fill: "none",
            stroke: "#ff8c2b",
            "stroke-width": 2,
          })
        );
      }
      g.appendChild(
        makeSvg("rect", { x: rx - 46, y: ry - 42, width: 92, height: 84, rx: 12, fill: "none", stroke: "#8ec07c", "stroke-width": 2.4 })
      );
    } else if (worldIdx === 3) {
      // Multi-Agent Oversight Constellation
      const ring = [];
      for (let k = 0; k < 5; k++) {
        const a = -Math.PI / 2 + (k * 2 * Math.PI) / 5;
        ring.push([cx + Math.cos(a) * 74, cy + Math.sin(a) * 74]);
      }
      for (let i = 0; i < ring.length; i++) {
        for (let j = i + 1; j < ring.length; j++) {
          g.appendChild(
            makeSvg("line", {
              x1: ring[i][0].toFixed(1),
              y1: ring[i][1].toFixed(1),
              x2: ring[j][0].toFixed(1),
              y2: ring[j][1].toFixed(1),
              stroke: "rgba(255, 190, 110, 0.45)",
              "stroke-width": 1.6,
            })
          );
        }
      }
      ring.forEach((p) => {
        g.appendChild(
          makeSvg("rect", {
            x: (p[0] - 10).toFixed(1),
            y: (p[1] - 10).toFixed(1),
            width: 20,
            height: 20,
            rx: 5,
            fill: "#171411",
            stroke: "#ffd5a4",
            "stroke-width": 2,
          })
        );
      });
    }
    gBack.appendChild(g);
  }

  function drawOneByOneTheiaOverlay(gEdges, gNodes, snap, labels) {
    const R = 52;
    const coords = [FILM_POS.inNode, FILM_POS.coreNode, FILM_POS.outNode];
    const zVals = [snap.z0, snap.z1, snap.z2];
    const nodeAlphas = [snap.theiaPushAlpha, snap.theiaCoreAlpha, snap.theiaPushAlpha];
    const edgeAlphas = [
      snap.theiaCoreAlpha,  // +8^2 Self-Loop (Beat 7)
      snap.theiaPushAlpha,  // Core -> Output +5 Push (Beat 8)
      snap.theiaPushAlpha,  // Inflow -> Output +3 Push (Beat 8)
      snap.theiaBrakeAlpha, // Inflow -> Core 6 Brake (Beat 9)
    ];

    // Draw wires with their individual staggered reveal alphas
    FILM_EDGES.forEach((e, eIdx) => {
      const a = edgeAlphas[eIdx];
      if (a <= 0.01) return;
      const gE = makeSvg("g", { opacity: a.toFixed(3) });
      const srcIdx = e.factors[0];
      const src = coords[srcIdx];
      const dst = coords[e.target];
      const isBrake = e.sign === 0;
      const col = isBrake ? "#ff8c2b" : "#8ec07c";
      const isSelf = srcIdx === e.target;

      let bx = 0;
      let by = 0;
      if (isSelf) {
        const x = src.x;
        const y = src.y - R;
        const d = `M ${x - 22} ${y + 5} C ${x - 66} ${y - 82}, ${x + 66} ${y - 82}, ${x + 22} ${y + 5}`;
        gE.appendChild(
          makeSvg("path", {
            d,
            fill: "none",
            stroke: col,
            "stroke-width": 3.2,
            "marker-end": "url(#shArrPush)",
          })
        );
        bx = x;
        by = y - 62;
      } else {
        const dx = dst.x - src.x;
        const dy = dst.y - src.y;
        const dist = Math.max(1, Math.hypot(dx, dy));
        const ux = dx / dist;
        const uy = dy / dist;
        const x1 = src.x + ux * (R + 5);
        const y1 = src.y + uy * (R + 5);
        const x2 = dst.x - ux * (R + 11);
        const y2 = dst.y - uy * (R + 11);
        gE.appendChild(
          makeSvg("line", {
            x1,
            y1,
            x2,
            y2,
            stroke: col,
            "stroke-width": 3.2,
            "stroke-dasharray": isBrake ? "8,6" : "none",
            "marker-end": isBrake ? "url(#shArrBrake)" : "url(#shArrPush)",
          })
        );
        if (snap.wireMotionGate > 0.05) {
          const p = (snap.wirePhase + eIdx * 0.27) % 1.0;
          gE.appendChild(
            makeSvg("circle", {
              cx: lerp(x1, x2, p).toFixed(1),
              cy: lerp(y1, y2, p).toFixed(1),
              r: 5,
              fill: col,
              opacity: snap.wireMotionGate.toFixed(2),
              filter: "url(#warmGlow)",
            })
          );
        }
        bx = (x1 + x2) * 0.5;
        by = (y1 + y2) * 0.5 - (isBrake ? 16 : -18);
      }

      const bG = makeSvg("g", { transform: `translate(${bx}, ${by})` });
      bG.appendChild(
        makeSvg("rect", {
          x: -44,
          y: -12,
          width: 88,
          height: 24,
          rx: 7,
          fill: "#14120f",
          stroke: col,
          "stroke-width": 1.3,
        })
      );
      const lbl = makeSvg("text", {
        x: 0,
        y: 4.5,
        "text-anchor": "middle",
        fill: col,
        "font-family": "Cascadia Mono, Consolas, monospace",
        "font-size": 11.5,
        "font-weight": "700",
      });
      lbl.textContent = isSelf ? `+${e.mult}\u00b2 Loop` : isBrake ? `${e.mult} Brake` : `+${e.mult} Push`;
      bG.appendChild(lbl);
      gE.appendChild(bG);
      gEdges.appendChild(gE);
    });

    // Draw nodes with their individual staggered reveal alphas
    coords.forEach((pt, idx) => {
      const a = nodeAlphas[idx];
      if (a <= 0.01) return;
      const z = clamp01(zVals[idx]);
      const active = z >= 0.5;
      const gN = makeSvg("g", {
        transform: `translate(${pt.x}, ${pt.y})`,
        opacity: a.toFixed(3),
      });
      if (active) {
        gN.appendChild(
          makeSvg("circle", {
            r: R + 9,
            fill: "none",
            stroke: "#ff9429",
            "stroke-width": 2.4,
            opacity: 0.72,
            filter: "url(#warmGlow)",
          })
        );
      }
      gN.appendChild(
        makeSvg("circle", {
          r: R,
          fill: active ? "rgba(38, 23, 9, 0.94)" : "rgba(20, 18, 15, 0.94)",
          stroke: active ? "#ff9429" : "#564f46",
          "stroke-width": active ? 3.2 : 2.2,
        })
      );
      gN.appendChild(
        makeSvg("circle", {
          r: Math.round(R * Math.sqrt(0.5)),
          fill: "none",
          stroke: active ? "rgba(255, 213, 164, 0.45)" : "rgba(154, 141, 122, 0.34)",
          "stroke-width": 1.2,
          "stroke-dasharray": "4,3",
        })
      );
      const vt = makeSvg("text", {
        x: 0,
        y: 6,
        "text-anchor": "middle",
        fill: active ? "#ffd8a8" : "#bfb4a3",
        "font-family": "Cascadia Mono, Consolas, monospace",
        "font-size": 17,
        "font-weight": "700",
      });
      vt.textContent = z.toFixed(2);
      gN.appendChild(vt);

      const nt = makeSvg("text", {
        x: 0,
        y: R + 25,
        "text-anchor": "middle",
        fill: "#f2e9dc",
        "font-size": 15,
        "font-weight": "700",
      });
      nt.textContent = labels[idx];
      gN.appendChild(nt);

      if (idx === 0 && snap.u0 > 0.05) {
        const ut = makeSvg("text", {
          x: 0,
          y: R + 43,
          "text-anchor": "middle",
          fill: "#ff9e44",
          "font-family": "Cascadia Mono, Consolas, monospace",
          "font-size": 11.5,
        });
        ut.textContent = `Outside Input: ${snap.u0.toFixed(1)}`;
        gN.appendChild(ut);
      }
      gNodes.appendChild(gN);
    });
  }

  function renderFilmScene() {
    const gBack = $("stageBackdrop");
    const gEdges = $("stageEdges");
    const gPulses = $("stagePulses");
    const gNodes = $("stageNodes");
    const gCall = $("stageCallouts");
    gBack.innerHTML = "";
    gEdges.innerHTML = "";
    gPulses.innerHTML = "";
    gNodes.innerHTML = "";
    gCall.innerHTML = "";

    const t = Math.max(0, Math.min(FILM_DURATION, film.t));
    const snap = sampleFilmAt(t);

    // Determine active world skin during Movement IV (57.5s..72.0s)
    let activeWorld = 0;
    let worldCrossAlpha = 0.0;
    if (t >= 57.5) {
      if (film.overrideWorld !== null) {
        activeWorld = film.overrideWorld;
        worldCrossAlpha = 1.0;
      } else if (t < 62.3) {
        activeWorld = 1;
        worldCrossAlpha = smoothstep(57.5, 58.9, t);
      } else if (t < 67.1) {
        activeWorld = 2;
        worldCrossAlpha = smoothstep(62.3, 63.7, t);
      } else {
        activeWorld = 3;
        worldCrossAlpha = smoothstep(67.1, 68.5, t);
      }
    }

    // Fade physical flywheel away once world substitutions begin at 57.5s (unless user picked Flywheel pill 0)
    const flywheelFadeOut = activeWorld === 0 ? 0.0 : smoothstep(57.5, 59.0, t);
    const blueprintDim = Math.max(snap.theiaCoreAlpha, flywheelFadeOut * 1.39);
    if (activeWorld === 0 || t < 59.2) {
      drawPhysicalApparatus(gBack, snap, activeWorld === 0 ? snap.theiaCoreAlpha : blueprintDim);
    }
    if (activeWorld > 0) {
      drawSubstitutedWorldSilhouette(gBack, activeWorld, worldCrossAlpha);
    }

    const skin = WORLD_SKINS[activeWorld] || WORLD_SKINS[0];
    drawOneByOneTheiaOverlay(gEdges, gNodes, snap, skin.labels);

    // Museum single-line caption update
    const cap = captionForFilmTime(t, film.overrideWorld);
    $("filmKicker").textContent = cap.kicker;
    if (film.lastCaptionText !== cap.line) {
      film.lastCaptionText = cap.line;
      $("filmCaption").textContent = cap.line;
    }

    // Endcap world-substitution pills & big "Try It Hands-On ->" invitation appear during Movement IV
    const showEndcap = t >= 57.5;
    $("filmEndcapRow").classList.toggle("visible", showEndcap);
    if (showEndcap) {
      document.querySelectorAll(".world-pill").forEach((b) => {
        b.classList.toggle("active", Number(b.getAttribute("data-fworld")) === activeWorld);
      });
    }

    // Scrubber & movement highlight sync
    $("filmScrubber").value = String(Math.round((t / FILM_DURATION) * 1000));
    $("filmTimeLbl").textContent = `${formatTime(t)} / ${formatTime(FILM_DURATION)}`;
    const movBtns = document.querySelectorAll(".film-mov-btn");
    const movIdx = t < 28.0 ? 0 : t < 45.5 ? 1 : t < 57.5 ? 2 : 3;
    movBtns.forEach((b, idx) => b.classList.toggle("active", idx === movIdx));
  }

  /* ============================================================================
   * MODE SWITCHING: MUSEUM FILM <-> FULL-SCREEN HANDS-ON EXHIBIT
   * ============================================================================ */
  function enterFilmMode(restartFromZero) {
    stopAutoPlay();
    state.mode = "film";
    $("topFloat").classList.add("film-quiet");
    $("btnBackToFilm").style.display = "none";
    $("stepRail").classList.remove("visible");
    $("sandboxFloat").classList.remove("visible");
    $("historyFloat").classList.remove("visible");
    $("exhibitPlaqueWrap").classList.remove("visible");
    $("filmFooter").classList.add("visible");

    if (restartFromZero) {
      film.t = 0.0;
      film.overrideWorld = null;
    }
    film.playing = true;
    syncFilmButtons();
    startFilmLoop();
  }

  function enterHandsOnMode(stepIdx) {
    stopFilmLoop();
    state.mode = "handson";
    $("topFloat").classList.remove("film-quiet");
    $("btnBackToFilm").style.display = "inline-block";
    $("stepRail").classList.add("visible");
    $("filmFooter").classList.remove("visible");
    $("exhibitPlaqueWrap").classList.add("visible");
    loadLesson(stepIdx !== undefined ? stepIdx : state.lessonIdx);
  }

  /* ============================================================================
   * HANDS-ON INTERACTIVE EXHIBIT ENGINE (MODE B)
   * ============================================================================ */
  function stopAutoPlay() {
    if (state.autoTimer) {
      clearInterval(state.autoTimer);
      state.autoTimer = null;
    }
    const btn = $("btnAutoPlay");
    if (btn) btn.textContent = "\u25b6 Auto-Step";
  }

  function recordHistory() {
    state.history.push(state.nodes.map((nd) => clamp01(Number(nd.z) || 0)));
    if (state.history.length > 48) state.history.shift();
  }

  function triggerWirePulses() {
    const g = $("stagePulses");
    if (!g) return;
    g.innerHTML = "";
    state.edges.forEach((e) => {
      const srcIdx = e.factors[0];
      const src = state.nodes[srcIdx];
      const dst = state.nodes[e.target];
      if (!src || !dst) return;
      if ((Number(src.z) || 0) < 0.03 || srcIdx === e.target) return;
      const col = e.sign === 0 ? "#ff8c2b" : "#8ec07c";
      const dot = makeSvg("circle", { cx: src.x, cy: src.y, r: 6, fill: col, filter: "url(#warmGlow)" });
      g.appendChild(dot);
      const t0 = performance.now();
      const dur = 360;
      function anim(now) {
        const p = Math.min(1, (now - t0) / dur);
        dot.setAttribute("cx", String(src.x + (dst.x - src.x) * p));
        dot.setAttribute("cy", String(src.y + (dst.y - src.y) * p));
        dot.setAttribute("opacity", String(1 - 0.45 * p));
        if (p < 1) requestAnimationFrame(anim);
        else dot.remove();
      }
      requestAnimationFrame(anim);
    });
  }

  function doStep(count) {
    const steps = Math.max(1, Number(count) || 1);
    triggerWirePulses();
    for (let k = 0; k < steps; k++) {
      stepCircuitOnce(state.nodes, state.edges);
      state.tick += 1;
      recordHistory();
    }
    renderHandsOnAll();
  }

  function loadLesson(idx) {
    stopAutoPlay();
    state.lessonIdx = Math.max(0, Math.min(LESSONS.length - 1, idx));
    const les = LESSONS[state.lessonIdx];

    $("stageBackdrop").innerHTML = "";
    $("stageCallouts").innerHTML = "";
    $("stagePulses").innerHTML = "";

    const built = les.build();
    state.nodes = built.nodes.map((n) => Object.assign({ theta: 0.5, u: 0.0, z: 0.0 }, n));
    state.edges = built.edges.map((e) => ({
      target: e.target,
      sign: e.sign,
      mult: e.mult,
      factors: e.factors.slice(),
      editable: Boolean(e.editable),
    }));
    state.selectedNode = 0;
    state.tick = 0;
    state.completed = state.completedByLesson[state.lessonIdx];
    state.pendingWireSign = null;
    state.pendingWireSource = null;
    state.history = [];
    recordHistory();

    $("lessonKicker").textContent = les.kicker;
    $("lessonTitle").textContent = les.title;
    $("lessonProse").innerHTML = les.prose;
    $("transportWrap").classList.toggle("visible", Boolean(les.showTransport));
    $("btnAutoPlay").style.display = les.showAutoPlay ? "inline-block" : "none";
    $("historyFloat").classList.toggle("visible", Boolean(les.showChart));
    $("sandboxFloat").classList.toggle("visible", Boolean(les.showSandbox));

    const actHost = $("tryActions");
    actHost.innerHTML = "";
    (les.actions || []).forEach((act) => {
      const b = document.createElement("button");
      b.textContent = act.label;
      b.onclick = () => {
        act.run(state, doStep);
        renderHandsOnAll();
      };
      actHost.appendChild(b);
    });

    $("btnPrevLesson").textContent = state.lessonIdx === 0 ? "\u2190 Film" : "\u2190 Back";
    $("btnNextLesson").textContent =
      state.lessonIdx === LESSONS.length - 1 ? "Open Full Workbench \u2192" : "Next \u2192";

    renderDoorsStrip();
    renderHandsOnAll();
  }

  function openFullWorkbench(querySuffix) {
    try {
      sessionStorage.setItem("theia_workbench_unlocked", "1");
    } catch (_e) {}
    const q = querySuffix ? `&${querySuffix}` : "";
    window.location.href = `/workbench?mode=workbench${q}`;
  }

  function renderStepRail() {
    const host = $("stepRail");
    host.innerHTML = "";
    LESSONS.forEach((les, idx) => {
      const b = document.createElement("button");
      const isCur = idx === state.lessonIdx;
      const isDone = state.completedByLesson[idx] && !isCur;
      b.className = "step-pill" + (isCur ? " active" : "") + (isDone ? " done" : "");
      b.title = `${idx + 1}. ${les.shortTitle}`;
      b.textContent = isCur ? `${idx + 1} · ${les.shortTitle}` : String(idx + 1);
      b.onclick = () => loadLesson(idx);
      host.appendChild(b);
    });
  }

  function renderDoorsStrip() {
    const host = $("doorsStrip");
    const isLast = state.lessonIdx === LESSONS.length - 1;
    host.classList.toggle("visible", isLast);
    if (!isLast) {
      host.innerHTML = "";
      return;
    }
    const cards = [
      {
        title: "Cross-Domain Twins",
        sub: "Aquifer vs. team burnout side by side",
        go: () => openFullWorkbench("tab=morph"),
      },
    ];
    const spokeById = {};
    SPOKES.forEach((s) => {
      spokeById[s.spoke_id] = s;
    });
    if (spokeById.communities) {
      cards.push({
        title: "Communities & Teams",
        sub: "Audit project CSV/JSONL logs early",
        go: () => openFullWorkbench("spoke=communities"),
      });
    }
    if (spokeById.swarms) {
      cards.push({
        title: "AI Swarms & Oversight",
        sub: "Compress agent runs into 12-node maps",
        go: () => openFullWorkbench("spoke=swarms"),
      });
    }
    if (spokeById.silicon) {
      cards.push({
        title: "Silicon & Bloat Stripper",
        sub: "Compile Python FSMs & export Verilog",
        go: () => openFullWorkbench("spoke=silicon"),
      });
    }
    cards.push({
      title: "Full Engineering Workbench \u2192",
      sub: "All presets, return maps & dual-screen",
      go: () => openFullWorkbench(""),
    });

    host.innerHTML = "";
    cards.forEach((c) => {
      const btn = document.createElement("button");
      btn.className = "door-chip";
      btn.innerHTML = `<span class="dc-t">${c.title}</span><span class="dc-s">${c.sub}</span>`;
      btn.onclick = c.go;
      host.appendChild(btn);
    });
  }

  function renderSliders() {
    const les = LESSONS[state.lessonIdx];
    const host = $("slidersWrap");
    host.innerHTML = "";

    let specs = les.sliders ? les.sliders.slice() : [];
    if (les.showSandbox && state.nodes[state.selectedNode]) {
      const si = state.selectedNode;
      const sn = state.nodes[si];
      specs = [
        { node: si, field: "z", label: `${sn.label} · Level`, min: 0, max: 0.99, step: 0.01 },
        { node: si, field: "u", label: `${sn.label} · Outside Input`, min: 0, max: 3.0, step: 0.1, outside: true },
      ];
    }

    specs.forEach((sp) => {
      const nd = state.nodes[sp.node];
      if (!nd) return;
      const pill = document.createElement("div");
      pill.className = "slider-pill" + (sp.outside ? " outside" : "");

      const lbl = document.createElement("span");
      lbl.className = "slider-lbl";
      lbl.textContent = sp.label;

      const inp = document.createElement("input");
      inp.type = "range";
      inp.min = String(sp.min);
      inp.max = String(sp.max);
      inp.step = String(sp.step);
      const curVal = Number(nd[sp.field]) || 0;
      inp.value = String(curVal);

      const valBox = document.createElement("span");
      valBox.className = "slider-val";
      valBox.textContent = curVal.toFixed(2);

      inp.oninput = () => {
        const v = Number(inp.value);
        nd[sp.field] = v;
        valBox.textContent = v.toFixed(2);
        if (sp.field === "z" && state.history.length > 0) {
          state.history[state.history.length - 1][sp.node] = clamp01(v);
        }
        renderHandsOnStage();
        renderHistoryChart();
      };

      pill.appendChild(lbl);
      pill.appendChild(inp);
      pill.appendChild(valBox);
      host.appendChild(pill);
    });
  }

  function renderHandsOnStage() {
    const les = LESSONS[state.lessonIdx];
    const gEdges = $("stageEdges");
    const gNodes = $("stageNodes");
    gEdges.innerHTML = "";
    gNodes.innerHTML = "";

    const R = 56;

    state.edges.forEach((e) => {
      const srcIdx = e.factors[0];
      const src = state.nodes[srcIdx];
      const dst = state.nodes[e.target];
      if (!src || !dst) return;
      const isBrake = e.sign === 0;
      const col = isBrake ? "#ff8c2b" : "#8ec07c";
      const isSelf = srcIdx === e.target;
      const isSquared = e.factors.length === 2 && e.factors[0] === e.factors[1];

      let bx = 0;
      let by = 0;
      if (isSelf) {
        const x = src.x;
        const y = src.y - R;
        const d = `M ${x - 24} ${y + 6} C ${x - 70} ${y - 88}, ${x + 70} ${y - 88}, ${x + 24} ${y + 6}`;
        gEdges.appendChild(
          makeSvg("path", {
            d,
            fill: "none",
            stroke: col,
            "stroke-width": 3.2,
            "marker-end": isBrake ? "url(#shArrBrake)" : "url(#shArrPush)",
          })
        );
        bx = x;
        by = y - 66;
      } else {
        const dx = dst.x - src.x;
        const dy = dst.y - src.y;
        const dist = Math.max(1, Math.hypot(dx, dy));
        const ux = dx / dist;
        const uy = dy / dist;
        const x1 = src.x + ux * (R + 5);
        const y1 = src.y + uy * (R + 5);
        const x2 = dst.x - ux * (R + 11);
        const y2 = dst.y - uy * (R + 11);
        gEdges.appendChild(
          makeSvg("line", {
            x1,
            y1,
            x2,
            y2,
            stroke: col,
            "stroke-width": 3.2,
            "stroke-dasharray": isBrake ? "8,6" : "none",
            "marker-end": isBrake ? "url(#shArrBrake)" : "url(#shArrPush)",
          })
        );
        bx = (x1 + x2) * 0.5;
        by = (y1 + y2) * 0.5 - 16;
      }

      const badgeW = e.editable ? 104 : 90;
      const badgeG = makeSvg("g", { transform: `translate(${bx}, ${by})` });
      badgeG.appendChild(
        makeSvg("rect", {
          x: -badgeW / 2,
          y: -13,
          width: badgeW,
          height: 26,
          rx: 7,
          fill: "#14120f",
          stroke: col,
          "stroke-width": 1.3,
        })
      );
      const txtLabel = isSelf
        ? `+${e.mult}${isSquared ? "\u00b2" : ""} Loop`
        : isBrake
          ? `${e.mult} Brake`
          : `+${e.mult} Push`;
      const txt = makeSvg("text", {
        x: 0,
        y: 4.5,
        "text-anchor": "middle",
        fill: col,
        "font-family": "Cascadia Mono, Consolas, monospace",
        "font-size": 12,
        "font-weight": "700",
      });
      txt.textContent = txtLabel;
      badgeG.appendChild(txt);

      if (e.editable) {
        const minusBtn = makeSvg("text", {
          x: -badgeW / 2 + 12,
          y: 5,
          "text-anchor": "middle",
          fill: "#f2e9dc",
          "font-family": "monospace",
          "font-size": 15,
          "font-weight": "700",
          style: "cursor:pointer",
        });
        minusBtn.textContent = "\u2212";
        minusBtn.addEventListener("click", (ev) => {
          ev.stopPropagation();
          e.mult = Math.max(1, e.mult - 1);
          renderHandsOnStage();
        });

        const plusBtn = makeSvg("text", {
          x: badgeW / 2 - 12,
          y: 5,
          "text-anchor": "middle",
          fill: "#f2e9dc",
          "font-family": "monospace",
          "font-size": 15,
          "font-weight": "700",
          style: "cursor:pointer",
        });
        plusBtn.textContent = "+";
        plusBtn.addEventListener("click", (ev) => {
          ev.stopPropagation();
          e.mult = Math.min(12, e.mult + 1);
          renderHandsOnStage();
        });

        badgeG.appendChild(minusBtn);
        badgeG.appendChild(plusBtn);
      }
      gEdges.appendChild(badgeG);
    });

    state.nodes.forEach((nd, idx) => {
      const z = clamp01(Number(nd.z) || 0);
      const u = Number(nd.u) || 0;
      const th = Number(nd.theta) || 0.5;
      const active = z >= th;
      const isSel = les.showSandbox && idx === state.selectedNode;

      const g = makeSvg("g", {
        transform: `translate(${nd.x}, ${nd.y})`,
        style: les.showSandbox ? "cursor:grab" : "cursor:ns-resize",
      });

      if (isSel || state.pendingWireSource === idx) {
        g.appendChild(
          makeSvg("circle", {
            r: R + 15,
            fill: "none",
            stroke: state.pendingWireSource === idx ? "#8ec07c" : "#cfa75e",
            "stroke-width": 1.6,
            "stroke-dasharray": "5,4",
          })
        );
      }

      if (active) {
        g.appendChild(
          makeSvg("circle", {
            r: R + 10,
            fill: "none",
            stroke: "#ff9429",
            "stroke-width": 2.4,
            opacity: 0.75,
            filter: "url(#warmGlow)",
          })
        );
      }

      g.appendChild(
        makeSvg("circle", {
          r: R,
          fill: active ? "#261709" : "#151311",
          stroke: active ? "#ff9429" : "#564f46",
          "stroke-width": active ? 3.4 : 2.3,
        })
      );

      if (z > 0.01) {
        g.appendChild(
          makeSvg("circle", {
            r: Math.max(5, R * Math.sqrt(z)),
            fill: active ? "#ff8c2b" : "#9a8d7a",
            opacity: active ? 0.28 : 0.13,
          })
        );
      }

      g.appendChild(
        makeSvg("circle", {
          r: Math.max(16, R * Math.sqrt(th)),
          fill: "none",
          stroke: active ? "rgba(255, 213, 164, 0.46)" : "rgba(154, 141, 122, 0.34)",
          "stroke-width": 1.2,
          "stroke-dasharray": "4,3",
        })
      );

      const valTxt = makeSvg("text", {
        x: 0,
        y: 6,
        "text-anchor": "middle",
        fill: active ? "#ffd8a8" : "#bfb4a3",
        "font-family": "Cascadia Mono, Consolas, monospace",
        "font-size": 18,
        "font-weight": "700",
      });
      valTxt.textContent = z.toFixed(2);
      g.appendChild(valTxt);

      const nameTxt = makeSvg("text", {
        x: 0,
        y: R + 26,
        "text-anchor": "middle",
        fill: "#f2e9dc",
        "font-size": 15,
        "font-weight": "600",
      });
      nameTxt.textContent = nd.label;
      g.appendChild(nameTxt);

      if (u > 0.01) {
        const uTxt = makeSvg("text", {
          x: 0,
          y: R + 45,
          "text-anchor": "middle",
          fill: "#ff9e44",
          "font-family": "Cascadia Mono, Consolas, monospace",
          "font-size": 12,
        });
        uTxt.textContent = `Outside Input: ${u.toFixed(1)}`;
        g.appendChild(uTxt);
      }

      if (state.lessonIdx === 0 && !state.completed && z < 0.05) {
        const hint = makeSvg("text", {
          x: R + 24,
          y: 5,
          fill: "#cfa75e",
          "font-size": 14,
          "font-weight": "600",
        });
        hint.textContent = "\u2195 Drag vertically inside the circle";
        g.appendChild(hint);
      }

      g.addEventListener("pointerdown", (ev) => {
        ev.stopPropagation();
        if (state.pendingWireSign !== null) {
          if (state.pendingWireSource === null) {
            state.pendingWireSource = idx;
            $("sandboxHint").textContent = `Source: ${nd.label} — now click the Target part.`;
            renderHandsOnStage();
          } else {
            state.edges.push({
              target: idx,
              sign: state.pendingWireSign,
              mult: state.pendingWireSign === 0 ? 6 : 5,
              factors: [state.pendingWireSource],
              editable: true,
            });
            state.pendingWireSign = null;
            state.pendingWireSource = null;
            $("sandboxHint").textContent = "Wire connected. Click Step 1 Tick to test it.";
            renderHandsOnStage();
          }
          return;
        }

        state.selectedNode = idx;
        if (les.showSandbox) {
          state.draggingPosNode = idx;
          renderSliders();
          renderHandsOnStage();
        } else {
          state.draggingLevelNode = idx;
          state.dragStartY = ev.clientY;
          state.dragStartZ = z;
        }
      });

      gNodes.appendChild(g);
    });

    $("lblTickCount").textContent = String(state.tick);
    const obs = les.observe(state);
    if (state.completed) {
      state.completedByLesson[state.lessonIdx] = true;
    }
    $("tryDonePill").classList.toggle("show", Boolean(state.completedByLesson[state.lessonIdx]));
    const obsEl = $("liveObserver");
    obsEl.className = "observer-line" + (obs.tone ? ` ${obs.tone}` : "");
    obsEl.textContent = obs.text;
    renderStepRail();
  }

  function renderHistoryChart() {
    const les = LESSONS[state.lessonIdx];
    if (!les.showChart) return;
    const svg = $("historySvg");
    const leg = $("chartLegend");
    svg.innerHTML = "";
    leg.innerHTML = "";

    const W = 300;
    const H = 88;
    const padL = 28;
    const padR = 10;
    const padT = 8;
    const padB = 10;
    const plotW = W - padL - padR;
    const plotH = H - padT - padB;

    const yHalf = padT + plotH * 0.5;
    svg.appendChild(
      makeSvg("line", {
        x1: padL,
        y1: yHalf,
        x2: W - padR,
        y2: yHalf,
        stroke: "rgba(207, 167, 94, 0.3)",
        "stroke-width": 1,
        "stroke-dasharray": "4,4",
      })
    );
    const lblHalf = makeSvg("text", { x: 2, y: yHalf + 3, fill: "#9a8d7a", "font-family": "monospace", "font-size": 9 });
    lblHalf.textContent = "0.5";
    svg.appendChild(lblHalf);

    const palette = ["#ff8c2b", "#8ec07c", "#ffd5a4", "#7ec8f2"];
    const hist = state.history;
    const maxCols = Math.max(8, hist.length - 1);

    state.nodes.forEach((nd, nIdx) => {
      const low = nd.label.toLowerCase();
      const col =
        low.includes("trust") || low.includes("reserve") || low.includes("momentum") || low.includes("aquifer") || low.includes("capacity")
          ? "#8ec07c"
          : low.includes("strain") || low.includes("pressure") || low.includes("load") || low.includes("pumping") || low.includes("flood")
            ? "#ff8c2b"
            : palette[nIdx % palette.length];

      const item = document.createElement("span");
      item.style.color = col;
      item.textContent = `\u25cf ${nd.label.split(" ")[0]}`;
      leg.appendChild(item);

      const pts = [];
      for (let t = 0; t < hist.length; t++) {
        const val = hist[t][nIdx] !== undefined ? hist[t][nIdx] : 0;
        const px = padL + (t / maxCols) * plotW;
        const py = padT + (1.0 - clamp01(val)) * plotH;
        pts.push(`${px.toFixed(1)},${py.toFixed(1)}`);
      }
      if (pts.length >= 2) {
        svg.appendChild(makeSvg("polyline", { fill: "none", stroke: col, "stroke-width": 2.3, points: pts.join(" ") }));
      }
    });
  }

  function renderHandsOnAll() {
    renderSliders();
    renderHandsOnStage();
    renderHistoryChart();
  }

  /* Pointer & Keyboard Events */
  window.addEventListener("pointermove", (ev) => {
    if (state.mode !== "handson") return;
    if (state.draggingLevelNode !== null) {
      const nd = state.nodes[state.draggingLevelNode];
      if (!nd) return;
      const dy = state.dragStartY - ev.clientY;
      nd.z = clamp01(state.dragStartZ + dy / 190.0);
      if (state.history.length > 0) {
        state.history[state.history.length - 1][state.draggingLevelNode] = nd.z;
      }
      renderHandsOnAll();
    } else if (state.draggingPosNode !== null) {
      const svg = $("museumSvg");
      const rect = svg.getBoundingClientRect();
      if (rect.width <= 0 || rect.height <= 0) return;
      const sx = ((ev.clientX - rect.left) / rect.width) * 1280;
      const sy = ((ev.clientY - rect.top) / rect.height) * 720;
      const nd = state.nodes[state.draggingPosNode];
      if (nd) {
        nd.x = Math.max(110, Math.min(1170, sx));
        nd.y = Math.max(115, Math.min(435, sy));
        renderHandsOnStage();
      }
    }
  });

  window.addEventListener("pointerup", () => {
    state.draggingLevelNode = null;
    state.draggingPosNode = null;
  });

  window.addEventListener("keydown", (ev) => {
    if (ev.key === " " && state.mode === "film") {
      ev.preventDefault();
      $("btnFilmPlayPause").click();
    }
  });

  /* Film Controls */
  $("btnFilmPlayPause").onclick = () => {
    if (film.t >= FILM_DURATION - 0.05) {
      film.t = 0.0;
      film.overrideWorld = null;
      film.playing = true;
    } else {
      film.playing = !film.playing;
    }
    syncFilmButtons();
  };
  $("btnFilmReplay").onclick = () => {
    film.t = 0.0;
    film.overrideWorld = null;
    film.playing = true;
    syncFilmButtons();
  };
  $("filmScrubber").oninput = () => {
    film.t = (Number($("filmScrubber").value) / 1000.0) * FILM_DURATION;
    film.overrideWorld = null;
    film.playing = false;
    syncFilmButtons();
    renderFilmScene();
  };
  document.querySelectorAll(".film-mov-btn").forEach((btn) => {
    btn.onclick = () => {
      film.overrideWorld = null;
      film.t = Number(btn.getAttribute("data-jump")) || 0;
      film.playing = true;
      syncFilmButtons();
    };
  });
  document.querySelectorAll(".world-pill").forEach((btn) => {
    btn.onclick = () => {
      const w = Number(btn.getAttribute("data-fworld"));
      film.overrideWorld = w;
      if (film.t < 57.5) film.t = 59.0;
      film.playing = false;
      syncFilmButtons();
      renderFilmScene();
    };
  });
  $("btnSkipToHandsOn").onclick = () => enterHandsOnMode(0);
  $("btnEnterHandsOn").onclick = () => enterHandsOnMode(0);
  $("btnBackToFilm").onclick = () => enterFilmMode(true);

  /* Hands-On Controls */
  $("btnStepOnce").onclick = () => doStep(1);
  $("btnResetLesson").onclick = () => loadLesson(state.lessonIdx);
  $("btnAutoPlay").onclick = () => {
    if (state.autoTimer) {
      stopAutoPlay();
    } else {
      $("btnAutoPlay").textContent = "\u23f8 Pause";
      state.autoTimer = setInterval(() => doStep(1), 460);
    }
  };
  $("btnPrevLesson").onclick = () => {
    if (state.lessonIdx === 0) {
      enterFilmMode(false);
    } else {
      loadLesson(state.lessonIdx - 1);
    }
  };
  $("btnNextLesson").onclick = () => {
    if (state.lessonIdx < LESSONS.length - 1) {
      loadLesson(state.lessonIdx + 1);
    } else {
      openFullWorkbench("");
    }
  };
  $("btnSkipWorkbench").onclick = () => openFullWorkbench("");

  /* Sandbox Builder Controls (Step 8) */
  $("btnSbAddNode").onclick = () => {
    const idx = state.nodes.length;
    const x = 320 + ((idx * 185) % 680);
    const y = 165 + ((idx * 95) % 210);
    state.nodes.push({ label: `Part ${idx + 1}`, x, y, z: 0.0, u: 0.0, theta: 0.5 });
    state.history.forEach((row) => row.push(0.0));
    state.selectedNode = idx;
    $("sandboxHint").textContent = `Added Part ${idx + 1}. Connect a Green Push or Orange Brake above.`;
    renderHandsOnAll();
  };
  $("btnSbPush").onclick = () => {
    state.pendingWireSign = 1;
    state.pendingWireSource = null;
    $("sandboxHint").textContent = "GREEN PUSH: Click Source first, then Target.";
    renderHandsOnStage();
  };
  $("btnSbBrake").onclick = () => {
    state.pendingWireSign = 0;
    state.pendingWireSource = null;
    $("sandboxHint").textContent = "ORANGE BRAKE: Click Braking part first, then Target.";
    renderHandsOnStage();
  };
  $("btnSbMemory").onclick = () => {
    const idx = state.selectedNode;
    const existing = state.edges.findIndex(
      (e) => e.target === idx && e.sign === 1 && e.factors.length === 2 && e.factors[0] === idx && e.factors[1] === idx
    );
    if (existing >= 0) {
      state.edges.splice(existing, 1);
      $("sandboxHint").textContent = `Removed self-loop from ${state.nodes[idx].label}.`;
    } else {
      state.edges.push({ target: idx, sign: 1, mult: 8, factors: [idx, idx], editable: false });
      $("sandboxHint").textContent = `Added +8\u00b2 self-loop to ${state.nodes[idx].label}. Push past 0.25 and step.`;
    }
    renderHandsOnStage();
  };
  $("btnSbClear").onclick = () => {
    stopAutoPlay();
    state.nodes = [{ label: "Part 1", x: 640, y: 260, z: 0.0, u: 0.0, theta: 0.5 }];
    state.edges = [];
    state.selectedNode = 0;
    state.tick = 0;
    state.history = [[0.0]];
    state.pendingWireSign = null;
    state.pendingWireSource = null;
    $("sandboxHint").textContent = "Clean 1-part slate.";
    renderHandsOnAll();
  };

  setInterval(() => {
    fetch("/api/heartbeat", { method: "POST", body: "{}" }).catch(() => {});
  }, 3000);

  enterFilmMode(true);
})();
/* ============================================================================
 * CONSTRUCTIVE-FIRST 4-MOVEMENT SCIENCE MUSEUM CONTROLLER (`/start` DEFAULT)
 * ============================================================================ */
(function initConstructiveFourMovementMuseum() {
  "use strict";
  const G = 11.0 / 32.0;
  const GL = 0.5;
  const TAU = 1.0 / 1048576.0;
  const SVG_NS = ["http:", "", "www.w3.org", "2000", "svg"].join("/");
  const CATALOG = window.THEIA_MUSEUM_CATALOG || { movements: [] };
  const MOVEMENTS = Array.isArray(CATALOG.movements) ? CATALOG.movements : [];

  function softShrink(y) {
    return y > TAU ? y - TAU : (y < -TAU ? y + TAU : 0.0);
  }

  function computeThreeChannelReadout(nodes, edges, targetIdx) {
    const zPrev = nodes.map((nd) => {
      const v = Number(nd.z) || 0.0;
      return nd.signed ? Math.max(-0.999, Math.min(0.999, v)) : Math.max(0.0, Math.min(0.999, v));
    });
    let nPos = 0.0;
    let nNeg = 0.0;
    let dZero = 0.0;
    for (let eIdx = 0; eIdx < edges.length; eIdx++) {
      const e = edges[eIdx];
      if (e.target !== targetIdx) continue;
      let prod = 1.0;
      for (let f = 0; f < e.factors.length; f++) {
        prod *= zPrev[e.factors[f]] || 0.0;
      }
      const m = Number(e.mult) || 1;
      const sg = Number(e.sign) || 0;
      const signedTerm = sg * m * prod;
      const absTerm = m * Math.abs(prod);
      if (sg === 0) dZero += absTerm;
      else if (signedTerm > 0) nPos += signedTerm;
      else if (signedTerm < 0) nNeg += -signedTerm;
    }
    const s = nPos - nNeg;
    const d = nPos + nNeg + dZero;
    const u = Number(nodes[targetIdx] ? nodes[targetIdx].u : 0.0) || 0.0;
    const den = GL + Math.abs(u) + G * d;
    const y = den > 0 ? (u + G * s) / den : 0.0;
    const balanceResidual = (u - y * (GL + Math.abs(u))) + G * (s - y * d);
    return { nPos, nNeg, dZero, s, d, y, zTarget: softShrink(y), balanceResidual };
  }

  function stepMuseumNodes(nodes, edges) {
    const n = nodes.length;
    const zPrev = nodes.map((nd) => {
      const v = Number(nd.z) || 0.0;
      if (nd.signed) return Math.max(-0.999, Math.min(0.999, v));
      return Math.max(0.0, Math.min(0.999, v));
    });
    const zNext = new Array(n).fill(0.0);
    for (let i = 0; i < n; i++) {
      const nd = nodes[i];
      if (nd.pinned) {
        zNext[i] = zPrev[i];
        continue;
      }
      const u = Number(nd.u) || 0.0;
      let sSum = 0.0;
      let dSum = 0.0;
      for (let eIdx = 0; eIdx < edges.length; eIdx++) {
        const e = edges[eIdx];
        if (e.target !== i) continue;
        let prod = 1.0;
        for (let f = 0; f < e.factors.length; f++) {
          prod *= zPrev[e.factors[f]] || 0.0;
        }
        const m = Number(e.mult) || 1;
        const signedTerm = (Number(e.sign) || 0) * m * prod;
        const absTerm = m * Math.abs(prod);
        sSum += signedTerm;
        dSum += absTerm;
      }
      const num = u + G * sSum;
      const den = GL + Math.abs(u) + G * dSum;
      const y = den > 0 ? softShrink(num / den) : 0.0;
      const r = nd.rate !== undefined ? Number(nd.rate) : 1.0;
      const raw = (1.0 - r) * zPrev[i] + r * y;
      zNext[i] = nd.signed ? Math.max(-0.999, Math.min(0.999, raw)) : Math.max(0.0, Math.min(0.999, raw));
    }
    for (let i = 0; i < n; i++) nodes[i].z = zNext[i];
  }

  function applyExhibitAction(actionKind, nodes, edges, stepFn) {
    const history = [];
    const doStep = () => {
      stepFn();
      history.push(nodes.map((nd) => Number(nd.z)));
    };
    const k = actionKind;
    if (k === "pulse_then_dark") {
      nodes[0].u = 0.9;
      for (let i = 0; i < 4; i++) doStep();
      nodes[0].u = 0.0;
      nodes[0].z = 0.0;
      for (let i = 0; i < 6; i++) doStep();
    } else if (k === "nudge_ring") {
      for (let i = 0; i < nodes.length; i++) {
        nodes[i].u = 0.0;
        nodes[i].z = i === 0 ? 0.82 : 0.28;
      }
      for (let i = 0; i < 14; i++) doStep();
    } else if (k === "zero_premise") {
      nodes[1].u = 0.0;
      nodes[1].z = 0.0;
      for (let i = 0; i < 4; i++) doStep();
    } else if (k === "brake_surge") {
      nodes[1].u = 2.4;
      for (let i = 0; i < 4; i++) doStep();
    } else if (k === "ignite_wave") {
      nodes[0].z = 0.85;
      nodes[1].z = 0.0;
      nodes[2].z = 0.0;
      for (let i = 0; i < 6; i++) doStep();
    } else if (k === "break_symmetry") {
      nodes[0].z = 0.80;
      nodes[1].z = 0.10;
      for (let i = 0; i < 6; i++) doStep();
    } else if (k === "drop_vote") {
      const dropIdx = nodes.length >= 16 ? 8 : 2;
      nodes[dropIdx].u = 0.0;
      nodes[dropIdx].z = 0.0;
      for (let i = 0; i < 4; i++) doStep();
    } else if (k === "knock_copy") {
      nodes[1].z = 0.0;
      for (let i = 0; i < 6; i++) doStep();
    } else if (k === "push_pull_lock") {
      nodes[0].u = 2.0;
      nodes[1].u = 2.0;
      nodes[2].u = 1.5;
      for (let i = 0; i < 4; i++) doStep();
    } else if (k === "probe_k3") {
      const hasBackEdge = edges.some((e) => e.target === 0 && e.factors.length === 1 && e.factors[0] === 2);
      if (!hasBackEdge) {
        edges.push({ target: 0, sign: 1, mult: 8, factors: [2] });
      }
      nodes[0].z = 0.82;
      nodes[1].z = 0.0;
      nodes[2].z = 0.0;
      for (let i = 0; i < 6; i++) doStep();
    } else if (k === "do_mute_branch") {
      nodes[1].z = 0.0;
      nodes[1].pinned = true;
      for (let i = 0; i < 4; i++) doStep();
    } else if (k === "wrong_medicine") {
      nodes[0].u = 2.4;
      for (let i = 0; i < 16; i++) doStep();
    } else if (k === "compare_tails") {
      nodes[0].z = 0.90;
      for (let i = 0; i < 16; i++) doStep();
    } else if (k === "sleep_shunt") {
      nodes[0].z = 0.25;
      for (let i = 0; i < 16; i++) doStep();
    } else if (k === "erode_core") {
      nodes[0].u = 2.4;
      for (let i = 0; i < 14; i++) doStep();
      nodes[0].u = 0.08;
      for (let i = 0; i < 8; i++) doStep();
    } else if (k === "clear_scar") {
      nodes[0].u = 2.4;
      for (let i = 0; i < 6; i++) doStep();
      nodes[0].u = 0.0;
      nodes[0].z = 0.0;
      for (let i = 0; i < 6; i++) doStep();
    } else {
      for (let i = 0; i < 4; i++) doStep();
    }
    return history;
  }

  let mvIdx = 0;
  let exIdx = 0;
  let curNodes = [];
  let curEdges = [];
  let curTick = 0;
  let autoTimer = null;

  window.THEIA_MUSEUM_ENGINE = {
    G,
    GL,
    TAU,
    softShrink,
    stepMuseumNodes,
    computeThreeChannelReadout,
    applyExhibitAction,
    movements: MOVEMENTS,
    getLiveState: () => ({
      mvIdx,
      exIdx,
      tick: curTick,
      nodes: curNodes.map((nd) => Object.assign({}, nd)),
      edges: curEdges.map((e) => Object.assign({}, e, { factors: e.factors.slice() })),
    }),
  };

  const shell = document.getElementById("museumShell");
  const mvRail = document.getElementById("mvRail");
  if (!shell || !mvRail || MOVEMENTS.length === 0) return;

  const btnModeMuseum = document.getElementById("btnModeMuseum");
  const btnModeHandsOn = document.getElementById("btnModeHandsOn");
  const btnModeFilm = document.getElementById("btnModeFilm");
  const topFloat = document.getElementById("topFloat");

  function stopAuto() {
    if (autoTimer !== null) {
      clearInterval(autoTimer);
      autoTimer = null;
    }
    const b = document.getElementById("btnMvAuto");
    if (b) b.innerHTML = "&#9654; Auto-Step";
  }

  function setMode(mode) {
    stopAuto();
    if (btnModeMuseum) btnModeMuseum.classList.toggle("active", mode === "museum");
    if (btnModeHandsOn) btnModeHandsOn.classList.toggle("active", mode === "handson");
    if (btnModeFilm) btnModeFilm.classList.toggle("active", mode === "film");
    if (mode === "museum") {
      shell.classList.add("visible");
      if (topFloat) topFloat.classList.remove("film-quiet");
      const btnPause = document.getElementById("btnFilmPlayPause");
      if (btnPause && btnPause.textContent && btnPause.textContent.indexOf("Pause") >= 0) {
        btnPause.click();
      }
      renderExhibit();
    } else if (mode === "handson") {
      shell.classList.remove("visible");
      const btnSkip = document.getElementById("btnSkipToHandsOn");
      if (btnSkip) btnSkip.click();
    } else if (mode === "film") {
      shell.classList.remove("visible");
      const btnBack = document.getElementById("btnBackToFilm");
      if (btnBack) btnBack.click();
    }
  }

  if (btnModeMuseum) btnModeMuseum.addEventListener("click", () => setMode("museum"));
  if (btnModeHandsOn) btnModeHandsOn.addEventListener("click", () => setMode("handson"));
  if (btnModeFilm) btnModeFilm.addEventListener("click", () => setMode("film"));

  function makeSvg(tag, attrs) {
    const el = document.createElementNS(SVG_NS, tag);
    Object.keys(attrs || {}).forEach((k) => el.setAttribute(k, String(attrs[k])));
    return el;
  }

  function currentEx() {
    return MOVEMENTS[mvIdx].exhibits[exIdx];
  }

  function loadExhibit(mi, ei) {
    stopAuto();
    mvIdx = mi;
    exIdx = ei;
    const ex = currentEx();
    curNodes = ex.nodes.map((nd) => Object.assign({}, nd));
    curEdges = ex.edges.map((e) => Object.assign({}, e, { factors: e.factors.slice() }));
    curTick = 0;
    renderRail();
    renderExhibitList();
    renderExhibit();
  }

  function renderRail() {
    mvRail.innerHTML = "";
    MOVEMENTS.forEach((mv, idx) => {
      const btn = document.createElement("button");
      btn.className = "mv-tab" + (idx === mvIdx ? " active" : "");
      btn.setAttribute("data-movement-id", mv.id);
      btn.innerHTML = `<span class="mv-k">MOVEMENT ${mv.numeral}</span><span class="mv-t">${mv.title}</span>`;
      btn.addEventListener("click", () => loadExhibit(idx, 0));
      mvRail.appendChild(btn);
    });
  }

  function renderExhibitList() {
    const mv = MOVEMENTS[mvIdx];
    const sub = document.getElementById("mvSubtitle");
    if (sub) sub.textContent = mv.subtitle;
    const listEl = document.getElementById("mvExhibitList");
    if (!listEl) return;
    listEl.innerHTML = "";
    mv.exhibits.forEach((ex, idx) => {
      const btn = document.createElement("button");
      btn.className = "ex-card-btn" + (idx === exIdx ? " active" : "");
      btn.setAttribute("data-exhibit-id", ex.id);
      btn.innerHTML = `<span class="ex-c">${ex.code}</span><span class="ex-t">${ex.title}</span><span class="ex-h">${ex.headline}</span>`;
      btn.addEventListener("click", () => loadExhibit(mvIdx, idx));
      listEl.appendChild(btn);
    });
  }

  function renderGraph() {
    const eg = document.getElementById("mvEdgesG");
    const ng = document.getElementById("mvNodesG");
    if (!eg || !ng) return;
    eg.innerHTML = "";
    ng.innerHTML = "";
    const drawnPairs = new Set();
    curEdges.forEach((e) => {
      const tgt = curNodes[e.target];
      for (let fIdx = 0; fIdx < e.factors.length; fIdx++) {
        const srcIdx = e.factors[fIdx];
        const src = curNodes[srcIdx];
        if (!tgt || !src) continue;
        const key = `${srcIdx}->${e.target}:${e.sign}`;
        if (drawnPairs.has(key)) continue;
        drawnPairs.add(key);
        const col = e.sign > 0 ? "#8ec07c" : (e.sign < 0 ? "#e05a47" : "#ff8c2b");
        const marker = e.sign > 0 ? "url(#mvArrPush)" : (e.sign < 0 ? "url(#mvArrPull)" : "url(#mvArrBrake)");
        if (srcIdx === e.target) {
          eg.appendChild(makeSvg("path", {
            d: `M ${tgt.x - 16} ${tgt.y - 22} C ${tgt.x - 38} ${tgt.y - 68}, ${tgt.x + 38} ${tgt.y - 68}, ${tgt.x + 16} ${tgt.y - 22}`,
            fill: "none", stroke: col, "stroke-width": 2.2, "marker-end": marker,
            "stroke-dasharray": e.sign === 0 ? "5 4" : "",
          }));
        } else {
          const dx = tgt.x - src.x;
          const dy = tgt.y - src.y;
          const dist = Math.max(1, Math.hypot(dx, dy));
          const rPad = curNodes.length > 12 ? 15 : (curNodes.length > 6 ? 20 : 32);
          const x1 = src.x + (dx / dist) * rPad;
          const y1 = src.y + (dy / dist) * rPad;
          const x2 = tgt.x - (dx / dist) * (rPad + 4);
          const y2 = tgt.y - (dy / dist) * (rPad + 4);
          eg.appendChild(makeSvg("line", {
            x1, y1, x2, y2, stroke: col, "stroke-width": curNodes.length > 12 ? 1.8 : 2.4,
            "stroke-dasharray": e.sign === 0 ? "6 4" : "",
            "marker-end": marker, opacity: 0.88,
          }));
        }
      }
    });

    const nodeR = curNodes.length > 12 ? 14 : (curNodes.length > 6 ? 19 : 31);
    curNodes.forEach((nd) => {
      const z = Number(nd.z) || 0.0;
      const lit = Math.abs(z) >= 0.45;
      const g = makeSvg("g", {});
      g.appendChild(makeSvg("circle", {
        cx: nd.x, cy: nd.y, r: nodeR,
        fill: lit ? "rgba(66, 42, 20, 0.92)" : "rgba(24, 21, 17, 0.94)",
        stroke: lit ? "#ff8c2b" : "#786c5c",
        "stroke-width": lit ? 2.6 : 1.7,
      }));
      const valTxt = makeSvg("text", {
        x: nd.x, y: nd.y + 3.5, "text-anchor": "middle",
        fill: lit ? "#ffd5a4" : "#f2e9dc",
        "font-family": "Cascadia Mono, Consolas, monospace",
        "font-size": curNodes.length > 12 ? 8.5 : (curNodes.length > 6 ? 10 : 12.5),
        "font-weight": 700,
      });
      valTxt.textContent = z.toFixed(2);
      g.appendChild(valTxt);
      const lblTxt = makeSvg("text", {
        x: nd.x, y: nd.y + nodeR + (curNodes.length > 12 ? 11 : 15), "text-anchor": "middle",
        fill: "#d9cebe", "font-size": curNodes.length > 12 ? 8.5 : (curNodes.length > 6 ? 10 : 11.5), "font-weight": 600,
      });
      lblTxt.textContent = nd.label;
      g.appendChild(lblTxt);
      ng.appendChild(g);
    });
  }

  function renderExhibit() {
    const mv = MOVEMENTS[mvIdx];
    const ex = currentEx();
    const setTxt = (id, v) => { const el = document.getElementById(id); if (el) el.textContent = v; };
    setTxt("mvExKicker", `MOVEMENT ${mv.numeral} · ${ex.code} · ${mv.title.toUpperCase()}`);
    setTxt("mvExTitle", ex.title);
    setTxt("mvExProse", ex.plain_english);
    setTxt("mvScopeText", ex.mathematical_scope);
    setTxt("mvTickLbl", String(curTick));
    const actBtn = document.getElementById("btnMvAction");
    if (actBtn) actBtn.textContent = ex.action_label;
    const pills = document.getElementById("mvTheoremPills");
    if (pills) {
      pills.innerHTML = ex.theorem_anchors.map((a) => `<span class="thm-pill">${a}</span>`).join("");
    }
    const readout = document.getElementById("mvReadoutLine");
    if (readout) {
      if (ex.id === "m3_three_channel_readout") {
        const ch = computeThreeChannelReadout(curNodes, curEdges, 3);
        readout.textContent = `Observed=${Number(curNodes[3].z).toFixed(2)}  |  N+=${ch.nPos.toFixed(2)}  N-=${ch.nNeg.toFixed(2)}  D0=${ch.dZero.toFixed(2)}  (residual=0)`;
      } else {
        const picks = curNodes.length <= 4
          ? curNodes
          : [curNodes[0], curNodes[1], curNodes[curNodes.length - 2], curNodes[curNodes.length - 1]];
        const summary = picks.map((nd) => `${nd.label}=${Number(nd.z).toFixed(2)}`).join("  |  ");
        readout.textContent = `Exact soft-shrinkage step (tau=2^-20): ${summary}`;
      }
    }
    renderGraph();
  }

  function stepOnce() {
    stepMuseumNodes(curNodes, curEdges);
    curTick += 1;
    renderExhibit();
  }

  function runAction() {
    const ex = currentEx();
    applyExhibitAction(ex.action_kind, curNodes, curEdges, stepOnce);
  }

  const bind = (id, fn) => { const el = document.getElementById(id); if (el) el.addEventListener("click", fn); };
  bind("btnMvStep", stepOnce);
  bind("btnMvAction", runAction);
  bind("btnMvReset", () => loadExhibit(mvIdx, exIdx));
  bind("btnMvAuto", () => {
    const b = document.getElementById("btnMvAuto");
    if (autoTimer !== null) {
      stopAuto();
    } else {
      if (b) b.innerHTML = "&#10074;&#10074; Stop";
      autoTimer = setInterval(stepOnce, 450);
    }
  });
  bind("btnMvOpenWorkbench", () => {
    const ex = currentEx();
    const preset = encodeURIComponent(ex.workbench_preset || "memory_latch_tipping");
    window.location.href = `/workbench?mode=workbench&preset=${preset}`;
  });

  loadExhibit(0, 0);
  setMode("museum");
})();
