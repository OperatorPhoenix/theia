# `theia` (`theia-dynamics`): Technical Reference

> Package coordinates, CLI and Python API specifications, formal boundary registry (`THEIA-B01` to `THEIA-B05`), compiled Lean 4 theorem index crosswalk, and extended verification scripts for `OperatorPhoenix/theia`.

## 1. Package & Build Coordinates

| Field | Value |
| :--- | :--- |
| **GitHub Repository** | `https://github.com/OperatorPhoenix/theia` |
| **PyPI Distribution** | `theia-dynamics` (`v0.1.6`) |
| **Python Module Import** | `import theia_dynamics as theia` (`theia.__dist__ == "theia-dynamics"`) |
| **PyPI Collision Note** | Distribution and module use `theia-dynamics` / `theia_dynamics` to avoid colliding with an unrelated pre-existing PyPI package named `theia`. |
| **Console Script** | `theia-dynamics` (`theia_dynamics.cli:main`) and `python -m theia_dynamics` |
| **Python Runtime** | Python `>= 3.10` (`3.10`–`3.12` tested); `numpy >= 1.24`, `arche-dynamics >= 0.1.6, < 0.2`; optional `[cuda]` extra (`cupy`); zero `torch`, zero bare `assert`s; `-I -B -O` (Python 3.10) / `-I -P -B -O` (Python 3.11+) safe. |
| **Lean 4 Target & Toolchain** | `lake build Theia` (`24` compiled `Theia.*` modules = `23` core + `Theia.Bridges.Arche.TomographyAndImpedance`, `0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]`), built on `mathlib@v4.32.1` and `arche` (`Arche.*`). |
| **License & Manifests** | `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE`), `CITATION.cff` (`CFF v1.2.0`), `release_manifest.json` (`open-library-release-manifest/v1`), `symbol_redirects.json`, `public_theorem_index.json`. |

### Governing Canonical Update Law

Physics inherits one-way from `arche-dynamics` with zero duplicated steppers (canonical constants $g = 11/32$, $g_L = 1/2$, $1 \le m_e \le 8$, $1 \le k_e \le 3$, deadzone $\tau \ge 0$):

$$S_i(z) = \sum_{e \in \mathrm{in}(i)} s_e m_e \prod_{j \in e} z_j, \qquad D_i(z) = \sum_{e \in \mathrm{in}(i)} m_e \prod_{j \in e} |z_j|, \qquad F_i(z) = \frac{u_i + g \, S_i(z)}{g_L + |u_i| + g \, D_i(z)}, \qquad z_i^+ = \mathrm{shrink}_\tau\!\bigl(F_i(z)\bigr)$$

## 2. Public CLI & Python API Reference

### Command-Line Interface (`theia-dynamics` / `python -I -B -O -m theia_dynamics`)

```bash
# Core verification and standalone test suite
python -I -B -O -m theia_dynamics self-check
python -I -B -O -m unittest discover -s tests -v

# Diagnostic subcommands
theia-dynamics inspect --help       # 0-mutation exact + 0-ULP float32 readout
theia-dynamics stress-test --help   # Calm -> Strain -> Clear spectroscopy & 6/11 vs Delta(tau) sweep
theia-dynamics steer --help         # Closed-form 1-step inverse steering u* & multi-hop edit synthesis
theia-dynamics quotient --help      # Exact lumpability / ROBDD / Cost-Strain quotient compression
theia-dynamics tomography --help    # Blind forest tomography & K3 triangle Hodge-curl alarm
theia-dynamics zoo --help           # 24-System Cross-Domain Representation Zoo & K* = 7 morphologies
theia-dynamics spokes               # Installed `[project.entry-points."theia_dynamics.spokes"]` plugins

# Optional 100% offline, zero-CDN walkthrough & engineering workbench (Studio)
theia-dynamics start-here
theia-dynamics studio --workbench
```

### Core Python Exports (`theia_dynamics`)

- Schema and exact arithmetic: `TheiaCircuit`, `CircuitTerm`, `build_csr_from_incoming`, `coerce_circuit`, `csr_to_exact_incoming`, `load_csr_npz`, `save_csr_npz`, `coerce_exact_fraction`, `format_exact_fraction`, `clamp_unit_fraction`, `state_sha256_fingerprint`, `theia_check`, `TheiaRefusal`.
- Canonical physics and readout: `Physics` (`.step_exact`, `.step_f32`), `FastReconStepperF32` (bit-exact `0`-ULP parity against `recon_step_f32`), `recon_step_exact`, `recon_step_f32`, `audit_three_channel_unmasking`, `NonMutationGuard`, `bitwise_ulp_stats`.
- Program IR and spoke plugin host: `TheiaProgramIR`, `SSAStmt`, `VarDecl`, `VarType`, `eval_program_ir_step`, `discover_installed_spokes`, `TheiaSpoke`, `SpokeManifest`, `SpokeDrawerSpec`, `SpokeRoute`, `SpokeDemoSpec`.

Symbolic ROBDD constant-folding and Mealy bisimulation quotients emit `certificate_status = "exact"` only when `reachability_closed`, `refinement_stabilized`, and `peel_complete` all hold. Any exhausted step, class, or ROBDD node budget fails closed as `certificate_status = "bounded_incomplete"` with `incompleteness_reasons` recorded and zero unsound state merges.

### Standalone Offline Demos (`demos/`)

- `demos/demo_blinking_light_memory.py`: period-2 blinker ($\pm 7/11$), quadratic latch, `CTS_10a` single-hop cubic wall, `OL2-NODUP` fail-closed duplicate-tuple refusal, and `CTS_10b` 2-copy distinct-tuple cubic persistence.
- `demos/demo_cross_domain_twins_and_wrong_medicine.py`: exact `0/1`-drift cross-domain twin alignment vs. open-exit coercive audit backfire (`< 4/11`) and load-splitting rescue (`> 0.5`).
- `demos/demo_six_elevenths_rim_and_forest_tomography.py`: `5/11` vs. `7/11` headroom cliff, Sylvester blind forest tomography (`< 1e-11` error), and unary-invariant $K_3$ Hodge-curl defect ($+2\gamma_{01}\gamma_{12}\gamma_{20}$).

## 3. Formal Mathematical Boundaries (`THEIA-B01` to `THEIA-B05`)

| Boundary ID | Category | Formal Statement, Hypotheses & Lean Anchor |
| :--- | :--- | :--- |
| **`THEIA-B01`** | `regime_condition` | **Zero vs. Positive Deadzone Threshold & Decay Kinematics:** The canonical tipping rim $d_{\text{crit}}^0 = 6/11$ (physical conductance $D_{\text{crit}}^0 = g \cdot 6/11 = 3/16$, total dimensionless load $c_{\text{crit}} = 2$) is the smooth $\tau = 0$ limit. For every $\tau > 0$ the saddle-node shifts downward via $\Delta(\tau) = 1 + 8\tau$ ($c^*(m_s, \tau) < m_s / 4$), and nonzero $\tau > 0$ maps sub-threshold states many-to-one to $0$ unless lifted (`theia_dynamics.core.lifters`). Subcritical extinction hits exact $0$ in finite steps at $r = 1$, versus an exponential $(1 - r)^t$ positive tail for $0 < r < 1$. *(Anchors: `Arche.Phase.CTS01_05_PhaseAndQuorum.cts01a_positive_tau_multirate_saddle_node_phase_diagram`, `Arche.Phase.CTS06_09_DeadzoneAndMinsky.cts06_fractional_rate_positive_floor_and_finite_time_geometric_tail`.)* |
| **`THEIA-B02`** | `sharp_wall` | **No Single-Node All-Positive Oscillator:** A single coordinate with nonnegative couplings ($s \in \{0, +1\}$, no $s = -1$ pull wire) is order-preserving and cannot oscillate on its own. Clocks and travelling waves require either a signed pull wire or a $\ge 3$-phase ring. *(Anchor: `Arche.Phase.CTS01_05_PhaseAndQuorum.cts02_positive_tau_excitable_ring_bistability`.)* |
| **`THEIA-B03`** | `sharp_wall` | **Scalar Forest Tomography $K_3$ Loop-Curl Boundary:** Scalar unary volume/determinant probes blindly recover acyclic diagonally dominant forest widths and edge weights without bipartition knowledge. Once a $K_3$ feedback triangle forms, $\det(M) - \text{matching}(M) = +2\gamma_{01}\gamma_{12}\gamma_{20}$ is invariant under all diagonal shifts, so internal weights cannot be separated without a loop-breaking probe. *(Anchors: `Theia.Bridges.Arche.TomographyAndImpedance.ftm03_sylvester_determinant_tomography_and_jacobi_complementary_minor`, `Theia.Steering.Part10`, `Theia.Steering.Part11`.)* |
| **`THEIA-B04`** | `regime_condition` | **Fail-Closed Symbolic Quotient Closure & Refinement Stabilization:** Symbolic ROBDD constant-folding and Mealy bisimulation variable elimination certify `certificate_status = "exact"` iff `reachability_closed`, `refinement_stabilized`, and `peel_complete` all hold. Any budget exhaustion fails closed as `"bounded_incomplete"` with zero unsound eliminations. *(Anchors: `Arche.Core.CEGAR`, `Arche.Phase.CTS10_12_CubicQuotientLatency`.)* |
| **`THEIA-B05`** | `sharp_wall` | **Quorum Tree Physical Latency $T = 2L - 1$ & Native 2-Copy Cubic Memory:** Single-hop cubic memory fails for $m \le 8 < 108/11$ (`CTS_10a`), while `OL2`-legal distinct-tuple 2-copy wiring succeeds at $m = 2 \le 8$ (`CTS_10b`). Gain-restored depth-$L = \lceil \log_3 K \rceil$ quorum trees attain exact physical latency $T = 2L - 1$ (`CTS_12`). *(Anchor: `Arche.Phase.CTS10_12_CubicQuotientLatency`.)* |

**Confinement qualification:** `Arche.Core.ol1Step_abs_lt_one` certifies instantaneous single-step target confinement ($|F_i(z)| < 1$). Multi-tick trajectory confinement ($|z_i(t)| \le 1$ for all $t \ge 0$) requires convex relaxation rates $r_i \in (0, 1]$ and initial state confinement $|z_i(0)| \le 1$.

## 4. Compiled Lean 4 Theorem Anchors & Manuscript Crosswalk

Validated against `public_theorem_index.json` (`theia` `v0.1.6`): **`24` modules**, **`840` total index entries**, **`616` primary source declarations**, **`492` primary theorems** (`482` universal `law` + `10` finite `point` witnesses), `0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]`.

### Key Anchors Across Compiled `Theia.*` Modules

| Module | Representative Compiled Anchors |
| :--- | :--- |
| `Theia.Bridges.Arche.TomographyAndImpedance` | `ftm03_sylvester_determinant_tomography_and_jacobi_complementary_minor`, `csl144_wrong_medicine_iatrogenic_divergence_and_redundancy_hollowing_shock_unmasking` |
| `Theia.Steering.Part06` | `r26_actionability_iff_downstream_shunt_leverage`, `r26_perfect_readout_zero_actionability_separation`, `r26_paired_readout_plus_gate_certifies_zero_collateral_actionability` |
| `Theia.Steering.Part08` | `r35_constant_output_level_passive_scaling_gauge_wall`, `r35_persistent_excitation_passive_unique_hyperedge_recovery`, `r35_two_output_levels_break_excitatory_shunt_collinearity` |
| `Theia.Steering.Part09` | `r36_passive_kirchhoff_divider_exact_ol1Target_equivalence`, `r36_thomson_minimum_joule_heat_and_zero_dark_power_identity`, `r36_signed_negative_edge_passive_kirchhoff_impossibility`, `r36_signed_balanced_pair_standing_joule_burn_vs_zero_power_shunt` |
| `Theia.Steering.Part11` & `Part16` | `r45_landauer_pure_shunt_erasure_many_to_one_irreversibility`, `r45_active_shunt_bit_erasure_strictly_positive_kirchhoff_joule_heat`, `r65_active_ratchet_transition_universal_kirchhoff_joule_heat_lower_bound`, `r65_zero_joule_power_perpetual_ratchet_impossibility_and_dark_quiescence` |
| `Theia.Steering.Part12` | `r50_all_time_async_trajectory_noninterference_under_high_surges`, `r50_one_tick_capability_key_pure_shunt_revocation_seal` |

Additional compiled core modules include `Theia.DelayedMemory`, `Theia.Rev4Laws`, and `Theia.Steering.Part04` through `Part24` (re-exported selectively by downstream spokes `theia-silicon`, `theia-biophysics`, `theia-algorithms`, `theia-communities`, and `theia-swarms`).

### Manuscript Crosswalk & Provenance

Companion manuscripts: `P02` (*Positive-Cone Clockless Computation*), `P01` (*ARCHĒ Saturating Hypergraph Dynamics*), `P06` (*Community Behavioral Veils & Swarm Governance*), and `P07C` (*Pre-Genetic Autocatalysis & Divisive Biophysics*).

Phoenix directed the scientific questions, architectural boundaries, and adversarial falsification standards. Formal Lean 4 proofs and executable Python verifiers were co-developed with AI research agents and checked independently by the Lean 4 kernel (`0 sorry`, standard axioms) and exact rational reference suites.

## 5. Extended Verification Recipes

### Recipe 1: Exact Rational Readout & `arche-dynamics` Single-Physics Parity

```python
from fractions import Fraction
import arche_dynamics as arche
import theia_dynamics as theia

theia.theia_check(arche.__dist__ == "arche-dynamics", "UPSTREAM-DIST", "expected arche-dynamics upstream")
theia.theia_check(theia.__version__ == "0.1.6", "THEIA-VER", f"unexpected version {theia.__version__!r}")

circuit = theia.build_csr_from_incoming(
    n_coords=2,
    incoming=[[(+1, 8, (1,))], [(+1, 8, (0,))]],
    sens_idx=(0,),
    name="theia_arche_parity",
)
incoming = theia.csr_to_exact_incoming(circuit)
out_theia = theia.recon_step_exact(incoming, [Fraction(3, 4), Fraction(3, 4)], [Fraction(1, 2), Fraction(0, 1)])
out_arche = arche.recon_step_exact(incoming, [Fraction(3, 4), Fraction(3, 4)], [Fraction(1, 2), Fraction(0, 1)])

theia.theia_check(out_theia["z_recon"] == out_arche["z_recon"], "SINGLE-PHYSICS", "theia and arche diverged")
theia.theia_check(out_theia["max_abs_balance_residual"] == 0, "RESIDUAL", "nonzero exact balance residual")
print("exact parity verified:", [theia.format_exact_fraction(v) for v in out_theia["z_recon"]])
```

### Recipe 2: Headless Offline Studio & 4-Movement `/start` Walkthrough Verification

```python
import json
import theia_dynamics as theia
from theia_dynamics.studio.server import StudioApp

app = StudioApp(spokes=())
c_start, _, _ = app.handle_get("/start")
c_mus, _, b_mus = app.handle_get("/api/museum")
museum = json.loads(b_mus.decode("utf-8"))

theia.theia_check(c_start == 200 and c_mus == 200, "STUDIO-HTTP", "failed /start or /api/museum")
theia.theia_check(museum["n_movements"] == 4 and museum["n_exhibits"] == 16, "MUSEUM-COUNTS", str(museum))

c_step, step_res = app.handle_post(
    "/api/step",
    {
        "nodes": [{"label": "Latch", "x": 200, "y": 200, "z": "3/4", "u": "0", "theta": 0.5}],
        "edges": [{"target": 0, "sign": 1, "mult": 8, "factors": [0, 0]}],
        "steps": 3,
    },
)
theia.theia_check(c_step == 200 and step_res["status"] == "OK", "STUDIO-STEP", str(step_res))
theia.theia_check(step_res["max_force_balance_residual"] == "0", "STEP-RES", str(step_res))
print("offline walkthrough & /api/step verified:", museum["n_movements"], "movements,", museum["n_exhibits"], "exhibits")
```

### Recipe 3: Lean 4 Build

```bash
lake build Theia
# Offline local override build (when working from offline package cache):
# lake --packages=.lake/local_packages_override.json build Theia --wfail
```

---

---

---

### Citation and External Literature

Cite this repository via [`CITATION.cff`](CITATION.cff) (or GitHub's *Cite this repository* sidebar) as `Phoenix (2027), theia, https://github.com/OperatorPhoenix/theia`. Primary external literature engaged across this package and companion manuscript P01, P02, and P06 includes Carandini and Heeger (2012, DOI `10.1038/nrn3136`), Kemeny and Snell (1960/1976), Bryant (1986, DOI `10.1109/TC.1986.1676819`), Clarke et al. (2000, DOI `10.1007/10722167_15`), Hoel (2025, `arXiv:2503.13395`), and Pearl (2009, DOI `10.1017/CBO9780511803161`). Full bibliographic records and BibTeX templates live in [`open-library/REFERENCES.md`](https://github.com/OperatorPhoenix/open-library/blob/main/REFERENCES.md).
