# theia

**Spot hidden feedback loops, prune dead state variables, and stress-test interventions before changing a live system.**

Networks with bounded local capacity often look calm from the outside right up to collapse. Deleting a variable that appears idle on step 1 can also break a safety interlock several steps later. **THEIA** (`theia-dynamics`) is a Python and Lean 4 library for zero-mutation force readout, blind tree and forest tomography, fail-closed symbolic state reduction, and counterfactual testing. It builds one-way on the canonical saturating hypergraph law from `arche-dynamics`, so exact rational checks, fast floating-point rollouts, and formal proofs share one engine.

> For API signatures, certificate schemas, boundary rules, Lean 4 tables, and extra scripts, open [REFERENCE.md](REFERENCE.md).

## Three Diagnostic Traps Caught Upfront

Black-box monitors, smooth threshold approximations, and one-step state pruning miss three failure modes that THEIA catches by construction:

| Diagnostic Trap | What Standard Tools Miss | What THEIA Proves and Detects |
| :--- | :--- | :--- |
| **Hidden feedback cycles** | Single-node perturbation probes assume observed couplings come from acyclic paths. | Recovers every coupling weight blindly on any tree or forest. Once a 3-node loop ($K_3$) closes, an exact cycle-birth alarm fires and shows why single-node shifts cannot separate the loop curl ($+2\gamma_{01}\gamma_{12}\gamma_{20}$). |
| **Headroom cliffs & noise floors** | Smooth zero-deadzone limits predict a memory latch holds up to dimensionless load $6/11$. | Shows load $5/11$ holds while $7/11$ collapses. Proves any positive noise deadzone moves the tipping rim below $6/11$, and separates finite-time extinction ($r = 1$) from exponential tails ($0 < r < 1$). |
| **Wrong-medicine fixes & state pruning** | Borrowing a policy from another regime, or dropping a variable that looks quiet on step 1, breaks multi-step safety. | Separates structural twins from wrong-medicine backfire (coercive audit shunts push an open-exit commons below $4/11$, whereas load splitting keeps capacity above $0.5$). Refuses to drop load-bearing memory or label an unfinished reduction exact. |

## Quickstart

```bash
pip install arche-dynamics theia-dynamics
```

*(The PyPI package is `theia-dynamics` and the Python import is `theia_dynamics` to avoid a name collision with an unrelated `theia` package on PyPI.)*

```python
from fractions import Fraction
import arche_dynamics as arche
import theia_dynamics as theia

circuit = theia.build_csr_from_incoming(
    n_coords=2,
    incoming=[[(+1, 8, (1,))], [(+1, 8, (0,))]],
    sens_idx=(0,),
    name="theia_arche_parity",
)
incoming = theia.csr_to_exact_incoming(circuit)
out_theia = theia.recon_step_exact(incoming, [Fraction(3, 4), Fraction(3, 4)], [Fraction(1, 2), Fraction(0, 1)])
out_arche = arche.recon_step_exact(incoming, [Fraction(3, 4), Fraction(3, 4)], [Fraction(1, 2), Fraction(0, 1)])
if out_theia["z_recon"] != out_arche["z_recon"] or out_theia["max_abs_balance_residual"] != 0:
    raise RuntimeError("exact physics parity failed")
print("exact parity verified:", [theia.format_exact_fraction(v) for v in out_theia["z_recon"]])
```

```bash
theia-dynamics self-check
theia-dynamics tomography --help
```

Further CLI commands (`inspect`, `stress-test`, `quotient`, `steer`, `zoo`) and the optional offline visual walkthrough (`theia-dynamics start-here`) are documented in [REFERENCE.md](REFERENCE.md).

## Proof Scope and Practical Limits

Three-channel readout recomputes excitatory drive, opposing drive, and denominator load from weights and state with zero balance residual and no mutation of the caller's array. Every single-step target satisfies $|F_i(z)| < 1$ unconditionally. Keeping trajectories bounded ($|z_i(t)| \le 1$) across future ticks requires bounded initial states and convex relaxation rates $r_i \in (0, 1]$.

On an $m = 8$ quadratic latch, the smooth zero-deadzone critical shunt sits at dimensionless load $6/11$ (physical conductance $3/16$). Any positive deadzone pulls that threshold lower and collapses sub-threshold states many-to-one to zero unless they are lifted.

Single-node determinant probes recover diagonally dominant acyclic forests with zero layout knowledge. Once three nodes close into a $K_3$ feedback triangle, scalar unary probes detect the loop but cannot separate its internal weights without a loop-breaking intervention. Full passive visibility also gives no guarantee of control unless a downstream shunt path provides nonzero leverage.

Symbolic bisimulation certifies a reduced model as exact only when reachability, refinement stabilization, and peeling all close. If any step, class, or decision-diagram budget runs out, the reducer halts fail-closed as incomplete and performs zero eliminations.

A single node with nonnegative couplings ($s \in \{0, +1\}$) cannot oscillate by itself. Single-hop cubic memory fails for $m \le 8 < 108/11$ and requires distinct-tuple 2-copy wiring, while gain-restored depth-$L$ quorum trees incur physical latency $T = 2L - 1$. Exact boundary IDs and Lean 4 theorem anchors are listed in [REFERENCE.md](REFERENCE.md).

## Where These Laws Reappear

Divisive denominator loads, loop-tomography limits, and fail-closed state quotients govern systems well outside abstract dynamical networks. In hardware (`theia-silicon`), they control clockless two-rail dividers and safe register pruning. In biochemistry (`theia-biophysics`), they match conserved enzyme occupancy saturation. In human and software organizations (`theia-communities` and `theia-swarms`), they explain why an unshunted escalation shortcut collapses specialist throughput and why scarce repair budgets require deadline-first triage.

- Companion paper: [Open Library, Paper P02](https://github.com/OperatorPhoenix/open-library) (*Positive-Cone Clockless Computation*; shared substrate proofs in `P01`)
- Upstream foundation: [arche-dynamics](https://github.com/OperatorPhoenix/arche-dynamics)
- Domain spokes: [theia-silicon](https://github.com/OperatorPhoenix/theia-silicon) · [theia-biophysics](https://github.com/OperatorPhoenix/theia-biophysics) · [theia-algorithms](https://github.com/OperatorPhoenix/theia-algorithms) · [theia-communities](https://github.com/OperatorPhoenix/theia-communities) · [theia-swarms](https://github.com/OperatorPhoenix/theia-swarms)
- Technical reference and license: [REFERENCE.md](REFERENCE.md) · `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE` and `CITATION.cff`)
