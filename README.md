# Minimum-Degree Threshold for Unimodality of Domination and Total Domination Polynomials

This paper gives the sharp minimum-degree scale for unimodality of ordinary and total domination polynomials. Both thresholds are

$$U(n) = \tfrac{1}{2}\log_2 n + \log_2 \log_2 n + O(1).$$

The upper bound applies to hitting-set polynomials. Connected split and bipartite graphs give matching lower bounds for both polynomials at every sufficiently large order. At every sufficiently large even order, a connected bipartite prism at this degree scale has two strict valleys in its total domination polynomial. For total domination, the threshold for a *central mode* at $\lceil n/2 \rceil$ is $\log_2 n + \log_2 \log_2 n + O(1)$. [Theorem C of the counterexample paper](https://doi.org/10.5281/zenodo.24880133).

## Contents

- [Preprint PDF](preprint.pdf) and [Typst source](preprint.typ) — The typeset manuscript. Run `typst compile preprint.typ preprint.pdf` to rebuild the PDF.
- [references.bib](references.bib) — Bibliography for the preprint and the report.
- [REPORT.md](REPORT.md) — Manuscript with the upper bound (via product-measure thinning, Harris's inequality, and a second-moment bound on essential vertices), the matching lower bounds for both polynomials (connected split and bipartite block-expander constructions), and exact finite witnesses at minimum degrees $\delta = 3, 5, 10, 12$.
- [verify.py](verify.py) — Exact rational / directed-rounding verifier reproducing [certificates.txt](certificates.txt) (plus brute-force checks on small graphs and FLINT verification at $\delta = 3$).
- [local_bounds.py](local_bounds.py) — Explicit Fourier-inversion point-probability bounds used by `verify.py`.
- [scan.py](scan.py) — Parameter search script for finite cyclic block-graph witnesses.
- [certificates.txt](certificates.txt) — Recorded exact certificates for split and bipartite witnesses at $\delta = 3, 5, 10, 12$.
- [ordinary.py](ordinary.py) — Ordinary-domination transfer formulas, a floating-point search, and rigorous coefficient bounds for the original ordinary witnesses and smaller witnesses for both polynomials.
- [Lean project](lean/) — Proves both threshold theorems and the graph classifications. It checks the unpadded order bounds, independent blow-ups of growing size and the two-valley prism theorem. It also contains proofs of the grouped local error bound and rounded density interval, the Bernstein bounds, and the cyclic mixed-residual bound.
- [Grid certificates](grid-certificates.txt) — Python checks all 28 coefficient comparisons with Arb and Acb. Lean independently verifies all 28 comparisons and the two additional interval comparisons in [certificates.txt](certificates.txt). The Python grid check uses different grid parameters from the Lean grid proof. Neither the Python code nor its saved output is an input to the Lean proofs.
- [AUDIT.md](AUDIT.md) — Proof review, theorem locations and verification scope.

## Quick Check

```sh
uv run --with python-flint==0.9.0 python -B verify.py --integer-check | diff - certificates.txt
uv run --with python-flint==0.9.0 --with numpy python -B ordinary.py --check --certify --smaller
uv run --with python-flint==0.9.0 --with numpy python -B ordinary.py --check --grid-check | diff - grid-certificates.txt
```

Use a shell with `pipefail` enabled so that errors in the Python commands propagate. The first command compares the total domination certificates with the saved output. The second checks the transfer formulas on small graphs and reproduces the ordinary and smaller certificates at degrees $3,5,10,12$.

The third command checks all 28 cases with the second method in the paper. It compares the results with the saved output.

## Lean 4

With elan installed, run the following from the repository root. The Lean version and Mathlib revision are pinned in the project.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The checked upper bound uses the paper's neighborhood cutoff and an explicit sufficient order of $n\ge 2^{65536}$. The general proofs use only standard Lean axioms. This includes the grouped local-limit estimate, the Bernstein bounds, and the cyclic mixed-residual bound as general statements.

The finite concrete cases are separate. Six coefficient cases use integer bounds. The other coefficient cases use the Lean grid method. Two more total split examples use grid interval comparisons. Each concrete case has one integer inequality checked with `native_decide`. Those evaluations depend on Lean’s compiler and runtime. The tenfold example reuses the original degree-three split certificate. So it inherits that one native evaluation and adds no new one.

The Python calculations are independent checks. They do not replay in Lean, and Lean does not use them as inputs. The Lean general estimates prove the mathematical bounds. They do not evaluate the Python dyadic or Arb calculations for the concrete witnesses.

[Audit.lean](lean/Audit.lean) checks the transitive axiom dependencies of every theorem in the imported project modules. It rejects unexpected axioms and native comparisons outside the listed finite modules. See the [proof inventory](AUDIT.md#6-lean-proof-inventory) for the methods and their scope. See [AUDIT.md](AUDIT.md) for the current module and theorem counts.
