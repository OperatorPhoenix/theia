"""Standalone `unittest` suite verifying THEIA's 4-Movement `/start` Museum:
  1. Canonical soft-shrinkage JS parity (`start_here.js` vs `arche_dynamics.shrink_tau_exact`),
  2. `OL2` `Nodup` legality & exact `0/1` rational force-balance across all 16 exhibits,
  3. Trajectory-level & UI-intervention acceptance tests executing the ACTUAL JavaScript
     implementation (`start_here.js`) under Node.js across all 16 exhibits + JS-vs-Python parity,
  4. Compiled public theorem-anchor resolution (`32 / 32` anchors in `Arche` + `Theia` indexes),
  5. Zero external CDN URLs and live ephemeral-port HTTP `/start` + `/api/museum` verification.

`-I -P -B -O`-safe (zero bare `assert` statements; uses `unittest.TestCase` assertions only).
"""
from __future__ import annotations

from fractions import Fraction
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import threading
import unittest
from urllib import request as urllib_request

import arche_dynamics as arche
from theia_dynamics.studio.museum_catalog import MUSEUM_CATALOG_PAYLOAD, MUSEUM_MOVEMENTS
from theia_dynamics.studio.server import create_studio_server, render_start_here_html, render_studio_html

_NODE_HARNESS_JS = r"""
const fs = require("fs");
const vm = require("vm");

const catalog = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const jsText = fs.readFileSync(process.argv[3], "utf8");

function makeRunner() {
  const els = {};
  function makeNode(id) {
    let _ih = "";
    return {
      id, textContent: "", value: "0", style: {}, children: [],
      get innerHTML() { return _ih; },
      set innerHTML(v) { _ih = v; if (v === "") this.children = []; },
      listeners: {}, onclick: null, oninput: null,
      classList: { add: () => {}, remove: () => {}, toggle: () => {} },
      setAttribute: function(k, v) { this[k] = v; },
      getAttribute: function(k) { return this[k] || null; },
      appendChild: function(c) { this.children.push(c); return c; },
      addEventListener: function(ev, fn) { this.listeners[ev] = fn; },
      click: function() { if (this.listeners.click) this.listeners.click(); if (this.onclick) this.onclick(); },
      getBoundingClientRect: () => ({ left: 0, top: 0, width: 860, height: 390 }),
    };
  }
  function getEl(id) { if (!els[id]) els[id] = makeNode(id); return els[id]; }
  const ctx = {
    requestAnimationFrame: () => 1, cancelAnimationFrame: () => {},
    fetch: () => Promise.resolve({ json: () => Promise.resolve({}) }),
    window: {
      THEIA_MUSEUM_CATALOG: catalog, THEIA_SPOKE_META: [], location: { href: "" },
      addEventListener: () => {}, requestAnimationFrame: () => 1, cancelAnimationFrame: () => {},
    },
    document: {
      getElementById: getEl,
      querySelectorAll: () => [],
      createElement: (t) => makeNode("_el_" + t),
      createElementNS: (ns, t) => makeNode("_svg_" + t),
      addEventListener: () => {},
    },
    performance: { now: () => 0 },
    Math, Number, Array, Object, Set, String, Boolean, parseFloat, parseInt, isFinite,
    setInterval: () => 1, clearInterval: () => {}, setTimeout: () => 1, clearTimeout: () => {},
  };
  vm.createContext(ctx);
  vm.runInContext(jsText, ctx);
  return { els, eng: ctx.window.THEIA_MUSEUM_ENGINE };
}

const { eng } = makeRunner();
const out = {};
catalog.movements.forEach((mv, mi) => {
  mv.exhibits.forEach((ex, ei) => {
    const fn = ex.nodes.map((n) => Object.assign({}, n));
    const fe = ex.edges.map((e) => Object.assign({}, e, { factors: e.factors.slice() }));
    const freeHist = [fn.map((n) => n.z)];
    for (let t = 0; t < 36; t++) {
      eng.stepMuseumNodes(fn, fe);
      freeHist.push(fn.map((n) => n.z));
    }

    let subHist = null;
    if (ex.id === "m2_travelling_waves_3phase") {
      const sn = ex.nodes.map((n) => Object.assign({}, n, { z: 0.15 }));
      const se = ex.edges.map((e) => Object.assign({}, e, { factors: e.factors.slice() }));
      subHist = [sn.map((n) => n.z)];
      for (let t = 0; t < 6; t++) {
        eng.stepMuseumNodes(sn, se);
        subHist.push(sn.map((n) => n.z));
      }
    }

    const ui = makeRunner();
    ui.els["mvRail"].children[mi].click();
    ui.els["mvExhibitList"].children[ei].click();

    const an = ex.nodes.map((n) => Object.assign({}, n));
    const ae = ex.edges.map((e) => Object.assign({}, e, { factors: e.factors.slice() }));
    const actTrace = eng.applyExhibitAction(ex.action_kind, an, ae, () => eng.stepMuseumNodes(an, ae));

    ui.els["btnMvAction"].click();
    const stAfter = ui.eng.getLiveState();
    const postHist = [stAfter.nodes.map((n) => n.z)];
    for (let t = 0; t < 18; t++) {
      ui.els["btnMvStep"].click();
      postHist.push(ui.eng.getLiveState().nodes.map((n) => n.z));
    }

    let threeChCalm = null;
    let threeChLock = null;
    if (ex.id === "m3_three_channel_readout") {
      threeChCalm = eng.computeThreeChannelReadout(
        ex.nodes.map((n) => Object.assign({}, n)),
        ex.edges,
        3
      );
      threeChLock = ui.eng.computeThreeChannelReadout(stAfter.nodes, stAfter.edges, 3);
    }

    out[ex.id] = {
      freeHist,
      actTrace,
      afterAct: postHist[0],
      postHist,
      subHist,
      threeChCalm,
      threeChLock,
    };
  });
});
console.log(JSON.stringify(out));
"""


class TestMuseumPhysicsAndMovements(unittest.TestCase):
    def _ui_js_path(self) -> Path:
        return Path(__file__).resolve().parent.parent / "src" / "theia_dynamics" / "studio" / "ui" / "start_here.js"

    def test_1_start_here_js_canonical_soft_shrinkage_fix(self) -> None:
        js_text = self._ui_js_path().read_text(encoding="utf-8")
        self.assertNotIn("Math.abs(y) <= TAU ? 0.0 : y", js_text)
        self.assertIn("y > TAU ? y - TAU : (y < -TAU ? y + TAU : 0.0)", js_text)

        tau_q = arche.TAU_EXACT
        tau_f = float(tau_q)
        for yq in (Fraction(0, 1), tau_q / 2, -tau_q / 2, tau_q, -tau_q, tau_q * 5, -tau_q * 5, Fraction(3, 4), Fraction(-3, 4)):
            py_val = float(arche.shrink_tau_exact(tau_q, yq))
            y = float(yq)
            js_val = y - tau_f if y > tau_f else (y + tau_f if y < -tau_f else 0.0)
            self.assertAlmostEqual(py_val, js_val, places=12)

    def test_2_all_sixteen_exhibits_ol2_nodup_and_theorem_anchors(self) -> None:
        self.assertEqual(MUSEUM_CATALOG_PAYLOAD["n_movements"], 4)
        self.assertEqual(MUSEUM_CATALOG_PAYLOAD["n_exhibits"], 16)

        theia_root = Path(__file__).resolve().parent.parent
        theia_idx_path = theia_root / "public_theorem_index.json"
        arche_candidates = [
            Path(os.environ["THEIA_ARCHE_THEOREM_INDEX"]) if os.environ.get("THEIA_ARCHE_THEOREM_INDEX") else None,
            theia_root / ".lake" / "packages" / "arche" / "public_theorem_index.json",
            theia_root.parent / "arche_run1" / "public_theorem_index.json",
            theia_root.parent / "arche-dynamics" / "public_theorem_index.json",
            theia_root.parent.parent / "arche_pilot_sandbox" / "arche-dynamics" / "public_theorem_index.json",
        ]
        arche_idx_path = next((p for p in arche_candidates if p is not None and p.is_file()), None)

        compiled_theorems: set[str] | None = None
        if theia_idx_path.is_file() and arche_idx_path is not None:
            t_entries = json.loads(theia_idx_path.read_text(encoding="utf-8"))["entries"]
            a_entries = json.loads(arche_idx_path.read_text(encoding="utf-8"))["entries"]
            compiled_theorems = {
                e["name"]
                for e in (t_entries + a_entries)
                if not e.get("is_compiler_auxiliary", False) and e.get("kind") == "theorem"
            }

        for mv in MUSEUM_MOVEMENTS:
            self.assertEqual(len(mv["exhibits"]), 4)
            for ex in mv["exhibits"]:
                self.assertGreaterEqual(len(ex["theorem_anchors"]), 2)
                for anchor in ex["theorem_anchors"]:
                    self.assertTrue(anchor.startswith("Arche.") or anchor.startswith("Theia."), anchor)
                    self.assertGreaterEqual(anchor.count("."), 2, f"Bare module anchor forbidden: {anchor}")
                    if compiled_theorems is not None:
                        self.assertIn(anchor, compiled_theorems, f"Unresolved theorem anchor on {ex['id']}: {anchor}")

                n_coords = len(ex["nodes"])
                incoming = [[] for _ in range(n_coords)]
                for e in ex["edges"]:
                    incoming[int(e["target"])].append((int(e["sign"]), int(e["mult"]), tuple(int(f) for f in e["factors"])))
                csr = arche.build_csr_from_incoming(n_coords=n_coords, incoming=incoming, name=ex["id"])
                arche.verify_ol2_nodup(
                    csr,
                    max_mult=8,
                    max_arity=3,
                    positive_cone=(ex["id"] != "m3_three_channel_readout"),
                )

    def test_3_actual_javascript_trajectories_and_interventions_all_16_exhibits(self) -> None:
        node_exe = shutil.which("node")
        self.assertIsNotNone(node_exe, "Node.js is required for actual-JS museum trajectory acceptance tests")
        with tempfile.TemporaryDirectory() as td:
            cat_p = Path(td) / "museum_catalog.json"
            har_p = Path(td) / "run_js_museum.js"
            cat_p.write_text(json.dumps(MUSEUM_CATALOG_PAYLOAD), encoding="utf-8")
            har_p.write_text(_NODE_HARNESS_JS, encoding="utf-8")
            proc = subprocess.run(
                [str(node_exe), str(har_p), str(cat_p), str(self._ui_js_path())],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, f"Node JS harness failed:\n{proc.stderr}")
            js_out = json.loads(proc.stdout)

        self.assertEqual(len(js_out), 16)

        # Cross-check multi-step JS free evolution against:
        # (a) exact unrounded Python Fraction physics (ticks 1..4, max_abs_balance_residual == 0), and
        # (b) full 36-tick Python float32 Physics stepper across ALL 16 exhibits!
        for mv in MUSEUM_MOVEMENTS:
            for ex in mv["exhibits"]:
                js_free = js_out[ex["id"]]["freeHist"]
                n_c = len(ex["nodes"])
                inc = [[] for _ in range(n_c)]
                inc_tuples = [[] for _ in range(n_c)]
                for e in ex["edges"]:
                    fac = tuple(int(f) for f in e["factors"])
                    inc[int(e["target"])].append(arche.HyperedgeTerm(int(e["sign"]), int(e["mult"]), fac))
                    inc_tuples[int(e["target"])].append((int(e["sign"]), int(e["mult"]), fac))
                z_py = [Fraction(str(nd["z"])) for nd in ex["nodes"]]
                u_py = [Fraction(str(nd.get("u", 0.0))) for nd in ex["nodes"]]
                r_py = [Fraction(str(nd.get("rate", 1.0))) for nd in ex["nodes"]]
                pinned = [bool(nd.get("pinned", False)) for nd in ex["nodes"]]
                for t in range(1, 5):
                    step_rec = arche.recon_step_exact(inc, z_py, u_py)
                    self.assertEqual(step_rec["max_abs_balance_residual"], 0)
                    nxt_py = []
                    for i in range(n_c):
                        if pinned[i]:
                            nxt_py.append(z_py[i])
                        else:
                            nxt_py.append((Fraction(1, 1) - r_py[i]) * z_py[i] + r_py[i] * step_rec["z_recon"][i])
                    z_py = nxt_py
                    for i in range(n_c):
                        self.assertAlmostEqual(js_free[t][i], float(z_py[i]), places=6, msg=f"{ex['id']} exact tick={t} coord={i}")

                csr_f = arche.build_csr_from_incoming(n_coords=n_c, incoming=inc_tuples, name=ex["id"])
                phys_f = arche.Physics(csr_f, rates=r_py)
                import numpy as np
                z_f = np.asarray([float(nd["z"]) for nd in ex["nodes"]], dtype=np.float32)
                u_f = np.asarray([float(nd.get("u", 0.0)) for nd in ex["nodes"]], dtype=np.float32)
                z_pin0 = z_f.copy()
                for t in range(1, 37):
                    nxt_f = phys_f.step_f32(z_f, u_f)
                    for i in range(n_c):
                        if pinned[i]:
                            nxt_f[i] = z_pin0[i]
                    z_f = nxt_f
                    for i in range(n_c):
                        self.assertAlmostEqual(js_free[t][i], float(z_f[i]), places=5, msg=f"{ex['id']} f32 tick={t} coord={i}")

        # --- Phenomenon-level trajectory & intervention assertions for ALL 16 exhibits ---
        # I.1 Wires vs Memory Latches
        r_i1 = js_out["m1_wires_and_memory_latches"]
        self.assertEqual(r_i1["freeHist"][30], [0.0, 0.0, 0.0])
        self.assertEqual(r_i1["postHist"][18][1], 0.0)
        self.assertGreater(r_i1["postHist"][18][2], 0.75)

        # I.2 11-Site Symmetry & Spontaneous Spatial Differentiation
        r_i2 = js_out["m1_11site_symmetry_differentiation"]
        for t in (1, 5, 20, 36):
            row = r_i2["freeHist"][t]
            self.assertLess(max(row) - min(row), 1e-12)
        p_i2 = r_i2["postHist"][18]
        self.assertGreater(p_i2[0], 0.75)
        self.assertLess(p_i2[1], 1e-9)
        self.assertLess(p_i2[10], 1e-9)
        self.assertGreater(max(p_i2) - min(p_i2), 0.75)

        # I.3 6-Variable Relational Inference
        r_i3 = js_out["m1_6var_relational_inference"]
        self.assertGreater(r_i3["freeHist"][10][2], 0.72)
        self.assertGreater(r_i3["freeHist"][10][5], 0.79)
        self.assertEqual(r_i3["postHist"][18][2], 0.0)
        self.assertEqual(r_i3["postHist"][18][5], 0.0)
        self.assertGreater(r_i3["postHist"][18][0], 0.70)

        # I.4 Saturating Balance Law
        r_i4 = js_out["m1_universal_balance_rule"]
        self.assertTrue(0.70 < r_i4["freeHist"][10][2] < 1.0)
        self.assertTrue(0.20 < r_i4["postHist"][18][2] < 0.50)

        # II.1 Travelling Waves & 3-Phase Oscillations (CTS_02 — Astra Finding #1!)
        r_ii1 = js_out["m2_travelling_waves_3phase"]
        self.assertEqual(r_ii1["subHist"][-1], [0.0, 0.0, 0.0])
        for t in range(12, 37):
            row = r_ii1["freeHist"][t]
            self.assertGreater(max(row), 0.75, f"Wave died or flattened at t={t}: {row}")
            self.assertEqual(min(row), 0.0, f"Wave converged to uniform floor at t={t}: {row}")
            winner = row.index(max(row))
            self.assertEqual(winner, t % 3, f"Wave failed to rotate phase at t={t}: {row}")
        for t in range(1, 19):
            prow = r_ii1["postHist"][t]
            self.assertGreater(max(prow), 0.75)
            self.assertEqual(min(prow), 0.0)

        # II.2 Broken-Symmetry TDMA Coordination (CTS_04a — Astra Finding #2!)
        r_ii2 = js_out["m2_broken_symmetry_tdma"]
        for t in range(1, 37):
            self.assertAlmostEqual(r_ii2["freeHist"][t][0], r_ii2["freeHist"][t][1], places=12)
        self.assertEqual(r_ii2["freeHist"][36], [0.0, 0.0])
        for t in range(0, 18):
            cur_s = r_ii2["postHist"][t]
            nxt_s = r_ii2["postHist"][t + 1]
            self.assertGreater(abs(cur_s[0] - cur_s[1]), 0.75, f"TDMA failed to separate slots at t={t}: {cur_s}")
            self.assertEqual(min(cur_s), 0.0)
            self.assertNotEqual(cur_s.index(max(cur_s)), nxt_s.index(max(nxt_s)), "TDMA failed to alternate turns")

        # II.3 Gain-Restored T = 2L - 1 = 3 Quorum Tree (CTS_12 — Astra Finding #3!)
        r_ii3 = js_out["m2_quorum_tree_latency"]
        self.assertEqual(r_ii3["freeHist"][0][-1], 0.0)
        self.assertEqual(r_ii3["freeHist"][1][-1], 0.0)
        self.assertEqual(r_ii3["freeHist"][2][-1], 0.0)
        self.assertGreater(r_ii3["freeHist"][3][-1], 0.60)
        self.assertGreater(r_ii3["freeHist"][36][-1], 0.60)
        self.assertEqual(r_ii3["afterAct"][-1], 0.0)
        self.assertEqual(r_ii3["postHist"][18][-1], 0.0)

        # II.4 2-Copy Native m<=8 Cubic Memory & Self-Repair vs Single m=8 Cubic Collapse (CTS_10a/b)
        r_ii4 = js_out["m2_cut_code_self_repair_and_cubic_2copy"]
        self.assertGreater(r_ii4["freeHist"][36][0], 0.85)
        self.assertGreater(r_ii4["freeHist"][36][1], 0.85)
        self.assertEqual(r_ii4["freeHist"][36][2], 0.0)
        self.assertGreater(r_ii4["postHist"][18][0], 0.85)
        self.assertGreater(r_ii4["postHist"][18][1], 0.85)

        # III.1 3-Channel (N+, N-, D0) Non-Invasive Readout
        r_iii1 = js_out["m3_three_channel_readout"]
        self.assertEqual(r_iii1["freeHist"][10][3], 0.0)
        self.assertEqual(r_iii1["postHist"][18][3], 0.0)
        self.assertEqual(r_iii1["threeChCalm"]["nPos"], 0.0)
        self.assertGreater(r_iii1["threeChLock"]["nPos"], 4.5)
        self.assertGreater(r_iii1["threeChLock"]["nNeg"], 4.5)
        self.assertGreater(r_iii1["threeChLock"]["dZero"], 3.5)
        self.assertLess(abs(r_iii1["threeChLock"]["balanceResidual"]), 1e-12)

        # III.2 Blind Forest Tomography & K_3 Cycle Closure
        r_iii2 = js_out["m3_blind_forest_tomography_k3"]
        self.assertEqual(r_iii2["freeHist"][3], [0.0, 0.0, 0.0])
        self.assertGreater(max(r_iii2["postHist"][18]), 0.80)

        # III.3 Plinko Resultants & Pearl do(X)
        r_iii3 = js_out["m3_plinko_resultants_and_do_intervention"]
        self.assertGreater(r_iii3["freeHist"][10][3], 0.75)
        self.assertGreater(r_iii3["postHist"][18][2], 0.75)
        self.assertEqual(r_iii3["postHist"][18][3], 0.0)

        # III.4 Cross-Domain Twins & Wrong-Medicine Refusal (slow reserve rate < 1 -> geometric tail < 1e-8)
        r_iii4 = js_out["m3_cross_domain_twins_and_wrong_medicine"]
        self.assertGreater(r_iii4["freeHist"][36][1], 0.67)
        self.assertLess(r_iii4["postHist"][18][1], 1e-8)

        # IV.1 Exact Delta(tau) Phase Curve & r=1 vs 0<r<1 Extinction Tails
        r_iv1 = js_out["m4_phase_transitions_delta_tau_and_tails"]
        self.assertGreater(r_iv1["freeHist"][36][1], 0.65)
        self.assertLess(abs(r_iv1["freeHist"][36][1] - r_iv1["freeHist"][36][2]), 0.005)
        self.assertEqual(r_iv1["afterAct"][1], 0.0)
        self.assertGreater(r_iv1["afterAct"][2], 0.30)
        self.assertGreater(r_iv1["postHist"][18][2], 0.0)

        # IV.2 Uniform D_sleep = 1/4 Sleep Pruning (m=6 -> 0, m=8 -> >0.68)
        r_iv2 = js_out["m4_hysteresis_and_two_regime_sleep"]
        self.assertGreater(r_iv2["freeHist"][36][1], 0.58)
        self.assertGreater(r_iv2["freeHist"][36][2], 0.75)
        self.assertEqual(r_iv2["postHist"][18][1], 0.0)
        self.assertGreater(r_iv2["postHist"][18][2], 0.68)

        # IV.3 Denominator Erosion Mirage Peak & Post-Surge Hysteretic Irreversibility
        r_iv3 = js_out["m4_denominator_erosion_cost_strain"]
        calm_dash = r_iv3["freeHist"][36][2]
        self.assertGreater(r_iv3["freeHist"][36][1], 0.67)
        peak_dash = max(row[2] for row in r_iv3["actTrace"][:4])
        self.assertGreater(peak_dash, calm_dash + 0.08)
        self.assertLess(r_iv3["postHist"][18][1], 1e-8)
        self.assertLess(r_iv3["postHist"][18][2], calm_dash - 0.30)

        # IV.4 Scar-Ratchet Recovery & Zero-Drag Sunset
        r_iv4 = js_out["m4_scar_ratchet_and_safety_interventions"]
        self.assertGreater(r_iv4["freeHist"][36][1], 0.75)
        self.assertLess(r_iv4["freeHist"][36][2], 0.27)
        self.assertLess(r_iv4["postHist"][18][0], 1e-8)
        self.assertLess(r_iv4["postHist"][18][1], 1e-8)
        self.assertGreater(r_iv4["postHist"][18][2], 0.80)

    def test_4_zero_external_cdn_urls_and_live_http_endpoints(self) -> None:
        ui_dir = self._ui_js_path().parent
        for p in sorted(ui_dir.iterdir()):
            if p.suffix in (".html", ".css", ".js"):
                txt = p.read_text(encoding="utf-8")
                self.assertIsNone(re.search(r"https?://", txt), f"External URL found in {p.name}")
        start_html = render_start_here_html(spokes=())
        wb_html = render_studio_html(spokes=())
        self.assertIsNone(re.search(r"https?://", start_html))
        self.assertIsNone(re.search(r"https?://", wb_html))

        server, _app = create_studio_server(port=0, spokes=())
        port = server.server_address[1]
        base = f"http://127.0.0.1:{port}"
        t = threading.Thread(target=server.serve_forever, daemon=True)
        t.start()
        try:
            with urllib_request.urlopen(f"{base}/start", timeout=10) as resp:
                self.assertEqual(resp.status, 200)
                start_body = resp.read().decode("utf-8")
                self.assertIn("4-Movement Museum", start_body)
                self.assertIn("THEIA_MUSEUM_CATALOG", start_body)
            with urllib_request.urlopen(f"{base}/api/museum", timeout=10) as resp:
                self.assertEqual(resp.status, 200)
                payload = json.loads(resp.read().decode("utf-8"))
                self.assertEqual(payload["n_movements"], 4)
                self.assertEqual(payload["n_exhibits"], 16)
        finally:
            server.shutdown()
            server.server_close()
            t.join(timeout=5.0)


if __name__ == "__main__":
    unittest.main()
