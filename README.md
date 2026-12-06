# Minimum-Degree Threshold for Unimodality of Domination and Total Domination Polynomials

Research repository for the follow-up paper establishing the exact minimum-degree threshold for unimodality of total domination polynomials (and set-cover / ordinary domination polynomials):

$$U(n) = \tfrac{1}{2}\log_2 n + \log_2 \log_2 n + O(1).$$

This contrasts with the minimum-degree threshold $\log_2 n + \log_2 \log_2 n + O(1)$ for forcing a *central mode* at $\lceil n/2 \rceil$ (established in *Counterexamples to the Unimodality of Total Domination Polynomials*, DOI: [10.5281/zenodo.24519567](https://doi.org/10.5281/zenodo.24519567)).

## Contents

- [REPORT.md](REPORT.md) — Draft proof of the upper bound (via product-measure thinning, Harris's inequality, and a second-moment bound on essential vertices), the matching lower bound (connected split and bipartite block-expander constructions), and exact finite witnesses at minimum degrees $\delta = 3, 5, 10, 12$.
- [verify.py](verify.py) — Exact rational / directed-rounding verifier reproducing [certificates.txt](certificates.txt) (plus brute-force checks on small graphs and FLINT verification at $\delta = 3$).
- [local_bounds.py](local_bounds.py) — Explicit Fourier-inversion point-probability bounds used by `verify.py`.
- [scan.py](scan.py) — Parameter search script for finite cyclic block-graph witnesses.
- [certificates.txt](certificates.txt) — Recorded exact certificates for split and bipartite witnesses at $\delta = 3, 5, 10, 12$.

## Quick Check

```sh
python3 verify.py
```

## Next Steps

- Independently audit every step of the upper- and lower-bound proofs in [REPORT.md](REPORT.md) (especially constants, edge cases, and the extension to ordinary domination polynomials $D(G, x)$).
- Check whether the finite witnesses at $\delta = 3, 5, 10, 12$ can be made smaller or simpler.
- Draft the Typst manuscript (`paper/main.typ`) and, optionally, formalize the main theorem(s) in Lean 4 / Mathlib.
