# Minimum degree for unimodal domination and total domination polynomials

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25492318.svg)](https://doi.org/10.5281/zenodo.25492318)
[![Verify](https://github.com/xyzzyy/domination-unimodality-threshold/actions/workflows/verify.yml/badge.svg)](https://github.com/xyzzyy/domination-unimodality-threshold/actions/workflows/verify.yml)

Code and data for the paper

> Andrew MacKenzie, *Minimum degree for unimodal domination and total domination polynomials* (2026), [doi:10.5281/zenodo.25492318](https://doi.org/10.5281/zenodo.25492318).

For both polynomials, the least minimum degree that forces unimodality on all graphs of order $n$ is

$$\tfrac{1}{2}\log_2 n + \log_2 \log_2 n + O(1).$$

The upper bound applies to hitting-set polynomials with at most $n$ tests on an $n$-element ground set. Connected split and bipartite graphs give matching lower bounds at every sufficiently large order. At every sufficiently large even order, a connected bipartite prism at this degree scale has two separated strict valleys in its total domination polynomial. The paper also gives finite counterexamples at minimum degrees 3, 5, 10, and 12. It follows [*Counterexamples to the Unimodality of Total Domination Polynomials*](https://doi.org/10.5281/zenodo.24519567).

These results are checked in Lean 4. The general theorems use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The 30 finite comparisons also use `native_decide`, so they rely on Lean's compiler and runtime.

## Layout

- `paper/`: Typst source, bibliography, and PDF.
  - `REPORT.md` is a Markdown version of the paper.
  - `make_supplement.py` builds `supplement.zip`, which the PDF includes as an attachment.
- `mathlib/`: the Mathlib formalization. [mathlib/README.md](mathlib/README.md) lists the theorem names, build commands, and scope.
- `verification/`: independent Python checks.
  - `verify.py` and `local_bounds.py` check the original total domination witnesses with directed rational bounds. `certificates.txt` is the saved output.
  - `ordinary.py` checks the ordinary and smaller witnesses. It also checks all 28 coefficient comparisons with a second method. `grid-certificates.txt` is the saved output.
  - `scan.py` is the parameter search.
  - [AUDIT.md](verification/AUDIT.md) is a step-by-step review of the proofs and the certificate code.

## Building

Lean proofs (the Lean version and Mathlib revision are pinned):

```sh
cd mathlib
lake exe cache get
lake build
lake env lean Audit.lean
```

Python checks (`uv` installs `python-flint` and NumPy):

```sh
set -o pipefail
cd verification
uv run --with python-flint==0.9.0 python -B verify.py --integer-check | diff - certificates.txt
uv run --with python-flint==0.9.0 --with numpy python -B ordinary.py --check --certify --smaller
uv run --with python-flint==0.9.0 --with numpy python -B ordinary.py --check --grid-check | diff - grid-certificates.txt
```

Paper (Typst 0.15 or later):

```sh
cd paper
python3 make_supplement.py
typst compile main.typ main.pdf
```

## License

The code is released under the [MIT License](LICENSE). The paper is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
