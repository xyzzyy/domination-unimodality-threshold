# Proof audit

Scope: independent check of the upper bound, the lower bound, the finite certificates, and the extension to ordinary domination polynomials $D(G,x)$. See [mathlib/README.md](../mathlib/README.md) for the Lean proof inventory. Notation follows [REPORT.md](../paper/REPORT.md).

**Verdict.**
- For total domination, both proofs are correct as written. Some presentation fixes are listed below; none is a gap.
- For $D(G,x)$, the upper bound transfers verbatim.
- For $D(G,x)$, the clause-copy construction gives the matching lower bound for connected split and bipartite graphs at every sufficiently large order. See Section 5.
- The finite witnesses at minimum degrees $3,5,10,12$ have certificates for both polynomials. The second search found smaller witnesses. See Section 5 for the verification method.

## 1. Reproduction

Run these commands from `verification/` with `set -o pipefail`. They are the same three commands as in Section 5 and Section 7 of `main.typ`:

```sh
uv run --with python-flint==0.9.0 python -B verify.py --integer-check \
  | diff - certificates.txt
uv run --with python-flint==0.9.0 --with numpy \
  python -B ordinary.py --check --certify --smaller
uv run --with python-flint==0.9.0 --with numpy \
  python -B ordinary.py --check --grid-check | diff - grid-certificates.txt
```

- The `verify.py --integer-check` output matches `certificates.txt` byte-for-byte (exit status 0).
- The `ordinary.py --check --grid-check` output matches `grid-certificates.txt` byte-for-byte (exit status 0). This is the second grid calculation for all 28 examples.
- `ordinary.py --check --certify --smaller` replays the original ordinary certificates and the smaller certificates. It has no saved output file. It stops with an error if a check fails. On 2026-12-21 it completed in about 9 s with exit status 0.
- `scan.py` runs in about 4 s. It reproduces the window tuples for $\delta=5,10$. It does **not** reproduce the four tuples in the main table: it finds $m=85,61,186,452$ against the certified $m=80,55,170,413$, because it uses a heuristic 4% safety factor. Both versions of the paper distinguish the parameter search from the certificate replay.
- I read the certificate logic in `verify.py` and `local_bounds.py` and found it sound:
  - Taylor/Fourier error terms, including the tail term $1/(3v(1+9v/2))$;
  - the bounds $|\cos(t/2)|\le e^{-t^2/8}$ on $[-\pi,\pi]$ and $\mathbb E|Y-\mu|^3\le w v$;
  - the Bernstein tail with $(1+z/32)^{-32}\ge e^{-z}$;
  - directed dyadic rounding (all entries are nonnegative);
  - residual = total − A − B + A∩B;
  - the bound on the residual point probability by the mode of $\mathrm{Bin}(C,1/2)$;
  - the count of $2\binom m{2j}$ mixed statuses.

## 2. Upper bound: checked step by step

| Step | Status | Notes |
| --- | --- | --- |
| Thinning expansion $1-tB+t^2(\binom B2-C)+O(t^3)$ | ✓ | Exact polynomial identity in $t$. The $t^2$ coefficient reduces to $\binom B2 - C$ after cancellation. |
| $pH'=HE_pB$, $p^2H''=HE_p[B(B-1)-2C]$ | ✓ | Needs only "thinning an invalid set leaves it invalid". |
| Harris: $\Pr(\lvert S\cap e\rvert\le r\mid\text{valid})\le\Pr(\lvert S\cap e\rvert\le r)$ | ✓ | Cite Harris (1960) or the FKG/four-functions theorem. |
| $E_pB\le U$, $E_pC\le V$ | ✓ | Uses injective witnesses and at most $n$ list members. The condition $p\ge\frac12-\frac2{\sqrt n}$ is needed only for $(1-p)^\ell\le 2\cdot2^{-\ell}$ and for $p(1-p)^{\ell-1}$ being decreasing. Monotonicity in $\lvert e\rvert$ holds for every $p$. Upper bound: $(2+4\ell)2^{-\ell}\le 8\ell2^{-\ell}$. |
| $H'/H\le3U$ and $H(p_*)\le2H(p)$ on $[p_{-2},p_2]$ of length $4/s$ | ✓ | $12U/s\le 12/768=1/64\le 1/2$, so $e^{1/64}\le 2$. |
| $F_k$ nondecreasing; $H(p_{-2})\le 2F_k$ by likelihood ratio | ✓ | $(p_*-p)(\lvert S\rvert-np_*)/(p_*(1-p_*))\ge 4$; $e^{-4}H(p_*)\le 2e^{-4}H(p)\le H(p)/2$. |
| Growth coupling: $S_r\ge\frac12 S_k$ for $k\le r\le k+3s$ | ✓ | With $r\le 7n/8$, $2M/(n-r)\le (s/48)/(n/8)=1/(6s)$; survival $\ge 1-(r-k)/(6s)\ge 1/2$. |
| Chebyshev $3/4$ on $[k,k+3\sqrt n]$ | ✓ | Needs deviation $\le\sqrt n$; the variance is $\le n/4$. |
| Mean value theorem on $(p_1,p_2)$ | ✓ | $H''(p)=s(H'(p_2)-H'(p_1))\le sH'(p_2)$ for some $p\in(p_1,p_2)$. |
| $E_kB_s^2\le 32\sqrt nU+\frac{32}3(U+2V)\le n/16+o(n)$ | ✓ | |
| Long witnesses | ✓ | $\Pr(\lvert S\rvert=k)=\Omega(n^{-1/2})$ at the binomial mode. The error term is $O(n^{-8})\cdot n^2$. |
| $B(S\cup y)\le B(S)$ for valid $S$ | ✓ | Write it out. $y$ cannot be essential because $S$ already meets every member. |
| $b_{k+1}-b_k\le\operatorname{Var}_{k+1}B/(k+1-b_{k+1})$ | ✓ | Size-biasing by $k+1-B$ gives $E_\mu B=b_{k+1}-\operatorname{Var}/E[w]\le b_k$. The bound is actually $\le 1/4+o(1)$. |
| $a_{k+1}(k+1-b_{k+1})=(n-k)a_k$; the expression $b_{k+1}-(2k+1-n)$ is strictly decreasing | ✓ | |
| $k<\lceil n/2\rceil$ nondecreasing; $k\ge\lceil3n/4\rceil$ nonincreasing | ✓ | Repairs: $(k+1)a_{k+1}\le(n-k)a_k+\binom nk\sum\lvert e\rvert4^{-\lvert e\rvert}$. |

The formal upper bound uses $n\ge 2^{65536}$. See [LogarithmicUpper.lean](../mathlib/DominationUnimodality/LogarithmicUpper.lean) for the explicit estimates. [QuantitativeUpper.lean](../mathlib/DominationUnimodality/QuantitativeUpper.lean) gives a sufficient condition with the number of tests as a separate parameter. Optimizing the additive constant and extending the logarithmic statement beyond $n$ tests remain research questions.

## 3. Lower bound: checked

All steps check out:
- the expander union bound ($4^me^{-D\epsilon^2m}<1$);
- the clause ⇔ independent-bad-set equivalence;
- both realizations (split: $\ge2$ selected variables via two disjoint clauses; bipartite: anchors must be hit because of the dummy);
- minimum degree exactly $d$, and connectivity;
- the residual bound $4\cdot(2^{1024}-1)^{-1/256}<1$;
- the mean separation $g(s,q)$ and $\Delta\sim cmd/3$;
- the variance $O(n)$, the order $\Theta(m2^d)$ and the choice of $d,m$ ($\Delta^2/n\asymp4^{C_1}$);
- the three-window Chebyshev comparison and the equal-width max/min step.

Points to check when using this construction
1. **Balancing endpoints.** The pairing argument ("left weight per bad block is at least the right weight") works per status only because, at the endpoints, **all** right counts are equal. The weight of a status divided by the weight of its reflection is $(\lambda_A/\lambda_B)^{\lvert X_L\rvert-\lvert X_R\rvert}$. Mixed counts require the separate one-block increment estimate.
2. **Mean drift.** The left phase has drift at most $(4\epsilon+o(1))\Delta$. The right phase has drift at most $(5\epsilon+o(1))\Delta$. Both are below $\Delta/32$ for large $d$.
3. **Why an expander.** With a cycle $J$, as in the finite witnesses, the residual needs $m^2\beta\lesssim1$, so $P\gtrsim2\ln m$. The order is then $\asymp4^dP^2/d^2$, which loses exactly the $\log_2\log_2n$ term.
4. **Constants.** The proof takes $D=262144$. The number of clauses is asymptotically at most $(2D+1)P^2m2^d$ before clause replication. The best additive constant is open.

## 4. Numerical cross-check (`ordinary.py`, floating point)

`ordinary.py` evaluates both polynomials of the split witnesses by an aliased FFT on the unit circle. Its transfer formulas and the FFT agree with brute force on small graphs (`--check`). The $D_t$ values fall within every bound in `certificates.txt`.

Values are scaled as in `verify.py`. "Trough depth" is the estimated relative depth between the two peaks found by the floating-point search.

| $\delta$ | $D_t$ margin at certified indices | $D_t$ trough depth | $D$ margin at same indices | $D$ trough depth |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 1.01% | 4.04% | 0.85% | 3.94% |
| 5 | 8.09% | 12.8% | 0.49% | 7.36% |
| 10 | 2.35% | 4.63% | 3.15% | 5.31% |
| 12 | 1.61% | 4.07% | 1.10% | 3.66% |

**Initial floating-point search.** Keeping $(p,q,b)$ fixed, this search found the following candidates. The smaller-witness table in [REPORT.md](../paper/REPORT.md#51-smaller-finite-witnesses) gives the later certified results.

| $\delta$ | Polynomial | Smallest $m$ | Order | Current order |
| ---: | --- | ---: | ---: | ---: |
| 3 | $D_t$ | 68 | 167,280 | 196,800 |
| 3 | $D$ | 69 | 169,740 | 196,800 |
| 5 | $D_t$ | 39 | 214,071 | 301,895 |
| 5 | $D$ | 42 | 230,538 | 301,895 |

A broad scan over $p$ at degrees $3$ and $5$ found no smaller candidates. The later search also varied $p$ and $q$ at degrees $10$ and $12$. It chose indices near the local maxima and the minimum between them. The ball arithmetic gives bounds tight enough to verify the resulting coefficient gaps.

## 5. Ordinary domination $D(G,x)$

**Upper bound.** Dominating sets meet every closed neighborhood. Each of the $n$ neighborhoods has size at least $\delta+1$. For sufficiently large $n$, $\delta\ge\frac12\log_2n+\log_2\log_2n+11$ forces unimodality of $D(G,x)$.

The [ordinary-domination lower bound in REPORT.md](../paper/REPORT.md#3-lower-bound-for-ordinary-domination) replaces each clause by a fixed number of copies. An unhit clause forces all its copies into the dominating set. The proof balances the two families by their isolated bad blocks and bounds the weight of statuses with many adjacent bad blocks.

For each bad block with a bad neighbor, the conditional number of empty bundles has an exponential tail. The proof couples the set size to the size for the independent status obtained by filling these empty bundles and making all clause choices free. The expected absolute size change is at most $2d|B|+2t(2D+1)m$, where $B$ is the set of bad blocks with a bad neighbor. When $|B|<\eta m$ and $d\eta\ge 2t(2D+1)$, this is at most $3d\eta m$.

For bipartite graphs, the report gives exact polynomial terms for the discarded selections with a proper nonempty anchor choice and for the dominating sets with no selected anchor. Adding a nonempty anchor subset to an anchor-free dominating set shows that at most a fraction $2^{-d}$ of all dominating sets have no anchor.

**Finite witnesses.** The original directed rational bound separated the degree-$3$ split coefficients. At degree $5$, the bound from the residual mass was too large. The new verifier uses a truncated roots-of-unity sum with Arb and Acb ball arithmetic. The number of free clause choices bounds the omitted terms. Two evaluations at positive arguments bound the contribution from coefficients at indices congruent to the target index. This gives rigorous coefficient bounds for the original and smaller witnesses. A second grid calculation, with different grid parameters, checks all 28 examples. Its saved output is `grid-certificates.txt`. Section 1 gives the three replay commands.

In `main.typ`, Section 5 ("Exact finite witnesses") states Theorem 5, gives the witness tables and the replay commands, and refers to Appendix A. Appendix A gives the exact error bounds, rounding intervals, grid parameters and Lean complex-ball parameters. Sections A.1, A.2 and A.3 cover the directed rational bounds, the residual and Bernstein window bounds, and the Fourier grids. [REPORT.md](../paper/REPORT.md#51-smaller-finite-witnesses) has the same organization.

**Lean status of the finite witnesses.** Section 7 of `main.typ` keeps two kinds of proof separate. The thresholds, the graph reductions and all general error bounds use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The finite witnesses of Theorem 5 also use 30 distinct `native_decide` comparisons: 6 exact integer comparisons, 22 complex grid comparisons and 2 grid interval comparisons for window masses. Each comparison is one decidable arithmetic check (each window check is a conjunction of four integer inequalities). Lean's compiler and runtime evaluate it, so these proofs also depend on that native evaluation. Of the 2,871 theorem declarations that `Audit.lean` checks, 2,820 use only the standard axioms and 51 depend on these comparisons. The Python scripts are independent checks. They are not inputs to the Lean proofs.
