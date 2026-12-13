# Proof audit and Lean coverage for Paper #2

Scope: independent check of the upper bound, the lower bound, the finite certificates, and the extension to ordinary domination polynomials $D(G,x)$. Notation follows [REPORT.md](REPORT.md).

**Verdict.**
- For total domination, both proofs are correct as written. Some presentation fixes are listed below; none is a gap.
- For $D(G,x)$, the upper bound transfers verbatim.
- For $D(G,x)$, the clause-copy construction gives the matching lower bound for connected split and bipartite graphs at every sufficiently large order. See Section 5.
- The finite witnesses at minimum degrees $3,5,10,12$ have certificates for both polynomials. The second search found smaller witnesses. See Section 5 for the verification method.

## 1. Reproduction

- `uv run --with python-flint==0.9.0 python -B verify.py --integer-check` matches `certificates.txt` byte-for-byte.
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
| $E_pB\le U$, $E_pC\le V$ | ✓ | Uses injective witnesses and at most $n$ list members. The condition $p\ge\frac12-\frac2{\sqrt n}$ is needed only for $(1-p)^\ell\le 2\cdot2^{-\ell}$ and for $p(1-p)^{\ell-1}$ being decreasing. Monotonicity in $\lvert e\rvert$ holds for every $p$. Actual tail: $(2\ell+2)2^{-\ell}\le 8\ell2^{-\ell}$. |
| $H'/H\le3U$ and $\max H\le2\min H$ on windows of length $5/\sqrt n$ | ✓ | $15U/\sqrt n\le 120/4096<\ln2$. |
| $F_k$ nondecreasing; $F_k\ge H(p_-)/2$ by tilting | ✓ | $2e^{-2+1/8}\approx0.31<1/2$. |
| Growth coupling: $\mathbb E[\mathbf 1_{\rm valid}B^2\mid r]\ge\frac12F_kE_kB_s^2$ | ✓ | Witness-hit probability $\le 2M\cdot3\sqrt n/(n/4)=o(1)$. |
| Chebyshev $3/4$ on $[k,k+3\sqrt n]$ | ✓ | Needs deviation $\le\sqrt n$; the variance is $\le n/4$. |
| Integration by parts | ✓ | Drop $-p_1^2H'(p_1)$ and $-\int2pH'$. |
| $E_kB_s^2\le 32\sqrt nU+\frac{32}3(U+2V)\le n/16+o(n)$ | ✓ | |
| Long witnesses | ✓ | $\Pr(\lvert S\rvert=k)=\Omega(n^{-1/2})$ at the binomial mode. The error term is $O(n^{-8})\cdot n^2$. |
| $B(S\cup y)\le B(S)$ for valid $S$ | ✓ | Write it out. $y$ cannot be essential because $S$ already meets every member. |
| $b_{k+1}-b_k\le\operatorname{Var}_{k+1}B/(k+1-b_{k+1})$ | ✓ | Size-biasing by $k+1-B$ gives $E_\mu B=b_{k+1}-\operatorname{Var}/E[w]\le b_k$. The bound is actually $\le 1/4+o(1)$. |
| $a_{k+1}(k+1-b_{k+1})=(n-k)a_k$; sign of $b_{k+1}-(2k+1-n)$ is strictly decreasing | ✓ | |
| $k<\lceil n/2\rceil$ nondecreasing; $k\ge\lceil3n/4\rceil$ nonincreasing | ✓ | Repairs: $(k+1)a_{k+1}\le(n-k)a_k+\binom nk\sum\lvert e\rvert4^{-\lvert e\rvert}$. |

The formal upper bound uses $n\ge 2^{65536}$. See [LogarithmicUpper.lean](lean/DominationUnimodality/LogarithmicUpper.lean) for the explicit estimates. [QuantitativeUpper.lean](lean/DominationUnimodality/QuantitativeUpper.lean) gives a sufficient condition with the number of tests as a separate parameter. Optimizing the additive constant and extending the logarithmic statement beyond $n$ tests remain research questions.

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

Values are scaled as in `verify.py`. "Trough depth" is the depth of the true minimum between the two true peaks.

| $\delta$ | $D_t$ margin at certified indices | $D_t$ trough depth | $D$ margin at same indices | $D$ trough depth |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 1.01% | 4.04% | 0.85% | 3.94% |
| 5 | 8.09% | 12.8% | 0.49% | 7.36% |
| 10 | 2.35% | 4.63% | 3.15% | 5.31% |
| 12 | 1.61% | 4.07% | 1.10% | 3.66% |

**Initial floating-point search.** Keeping $(p,q,b)$ fixed, this search found the following candidates. The smaller-witness table in [REPORT.md](REPORT.md#smaller-finite-witnesses) gives the later certified results.

| $\delta$ | Polynomial | Smallest $m$ | Order | Current order |
| ---: | --- | ---: | ---: | ---: |
| 3 | $D_t$ | 68 | 167,280 | 196,800 |
| 3 | $D$ | 69 | 169,740 | 196,800 |
| 5 | $D_t$ | 39 | 214,071 | 301,895 |
| 5 | $D$ | 42 | 230,538 | 301,895 |

A broad scan over $p$ at degrees $3$ and $5$ found no smaller candidates. The later search also varied $p$ and $q$ at degrees $10$ and $12$. It chose indices near the local maxima and the minimum between them. The ball arithmetic gives bounds tight enough to verify the resulting coefficient gaps.

## 5. Ordinary domination $D(G,x)$

**Upper bound.** Dominating sets meet every closed neighborhood. Each of the $n$ neighborhoods has size at least $\delta+1$. For sufficiently large $n$, $\delta\ge\frac12\log_2n+\log_2\log_2n+11$ forces unimodality of $D(G,x)$.

The [ordinary-domination lower bound in REPORT.md](REPORT.md#lower-bound-for-ordinary-domination) replaces each clause by a fixed number of copies. An unhit clause forces all its copies into the dominating set. The proof balances the two families by their isolated bad blocks and bounds the weight of statuses with many adjacent bad blocks.

For each bad block with a bad neighbor, the conditional number of empty bundles has an exponential tail. The proof couples the set size to the size for the independent status obtained by filling these empty bundles and making all clause choices free. The expected absolute size change is at most $2d|B|+2t(2D+1)m$, where $B$ is the set of bad blocks with a bad neighbor. When $|B|<\eta m$ and $d\eta\ge 2t(2D+1)$, this is at most $3d\eta m$.

For bipartite graphs, the report gives exact polynomial terms for the discarded selections with a proper nonempty anchor choice and for the dominating sets with no selected anchor. Adding a nonempty anchor subset to an anchor-free dominating set shows that at most a fraction $2^{-d}$ of all dominating sets have no anchor.

**Finite witnesses.** The original directed rational bound separated the degree-$3$ split coefficients. At degree $5$, the bound from the residual mass was too large. The new verifier uses a truncated roots-of-unity sum with Arb and Acb ball arithmetic. The number of free clause choices bounds the omitted terms. Two evaluations at positive arguments bound the contribution from coefficients at indices congruent to the target index. This gives rigorous coefficient bounds for the original and smaller witnesses. The full proof and parameters are in [REPORT.md](REPORT.md#smaller-finite-witnesses).

## 6. Lean proof inventory

The [project entry point](lean/DominationUnimodality.lean) imports the results below. Run the [verification commands](README.md#quick-check) to reproduce the Python and Lean checks.

| Result | Lean proof |
| --- | --- |
| Unimodality for at most $n$ tests of size at least $\lceil\tfrac12\log_2n+\log_2\log_2n+12\rceil$ for $n\ge2^{65536}$ | [LogarithmicUpper.lean](lean/DominationUnimodality/LogarithmicUpper.lean), `unimodal_hits_of_logarithmicCutoff` |
| Bounds for the least forcing degree for each polynomial | [DegreeThreshold.lean](lean/DominationUnimodality/DegreeThreshold.lean), `minimumDegreeThreshold_total_bounds` and `minimumDegreeThreshold_ordinary_bounds` |
| Connected split and bipartite witnesses at every sufficiently large order | [GraphClasses.lean](lean/DominationUnimodality/GraphClasses.lean), `exists_class_witnesses`, using [TotalLowerBound.lean](lean/DominationUnimodality/TotalLowerBound.lean) and [OrdinaryLowerBound.lean](lean/DominationUnimodality/OrdinaryLowerBound.lean) |
| Unpadded total witnesses at every $d\ge42$ and independent blow-ups at every $t\ge14$ | [GrowingBlowUp.lean](lean/DominationUnimodality/GrowingBlowUp.lean), `exists_unpadded_total` and `ExpanderBlowUp.exists_growing` |
| Central mode criterion and the tenfold example | [CentralMode.lean](lean/DominationUnimodality/CentralMode.lean), `centralMode_dominationPolynomial` and `degreeThreeSplit_blowUp` |
| Independent and clique blow-up formulas, exact degrees and the two double blow-ups of an edge | [BlowUps.lean](lean/DominationUnimodality/BlowUps.lean), [BlowUpExample.lean](lean/DominationUnimodality/BlowUpExample.lean) |
| Prism identity, degree increase and two-valley criterion | [Prism.lean](lean/DominationUnimodality/Prism.lean) and [PrismWindows.lean](lean/DominationUnimodality/PrismWindows.lean) |
| Connected bipartite prisms with two strict valleys at the sharp degree scale for every sufficiently large even order | [PrismLowerBound.lean](lean/DominationUnimodality/PrismLowerBound.lean), `exists_prism_twoValleys` |
| Complete bipartite graphs and log-concavity under convolution | [UnimodalExamples.lean](lean/DominationUnimodality/UnimodalExamples.lean) and [LogConcave.lean](lean/DominationUnimodality/LogConcave.lean) |

**Ordinary domination and the prism.** Lean uses 48 copies per clause. The [conditional law](lean/DominationUnimodality/SoftConditionalLaw.lean) and [tail estimate](lean/DominationUnimodality/DefectTail.lean) bound the number of empty bundles in each defect block. The [phase estimate](lean/DominationUnimodality/ExpanderSoftWeights.lean) puts at least $12/25$ of the reference weight in each light family. The [variance proof](lean/DominationUnimodality/SoftVariance.lean) and the [size comparison](lean/DominationUnimodality/SoftWindow.lean) use a variance bound of $4n$ and $\Delta^2\ge409600n$. The probabilities of the two errors are each at most $1/100$. At least $49/50$ of each light family stays within $3\Delta/32$ of its reference mean, including the drift.

The [transfer proof](lean/DominationUnimodality/OrdinaryTransfer.lean) converts these weights to counts. The [anchor correction](lean/DominationUnimodality/OrdinaryWindowCorrections.lean) bounds the actual count by $32/31$ times the reference count. Hence $(12/25)(49/50)(31/32)>9/20$ of all dominating sets lie in each of two disjoint intervals. [PrismPhases.lean](lean/DominationUnimodality/PrismPhases.lean) proves the integer endpoint bounds and applies the square identity. The prism theorem uses this paper’s own ordinary witnesses.

**Finite certificates.** The 28 coefficient comparisons comprise 16 original cases and 12 smaller cases. The smaller cases cover both graph types for total domination and split graphs for ordinary domination. All 28 are verified in Lean. Minimality of the orders is open.

- Four original degree-three comparisons and the original total degree-five pair use integer bounds. See [total split](lean/DominationUnimodality/DegreeThreeWitness.lean), [total bipartite](lean/DominationUnimodality/DegreeThreeBipartite.lean), [ordinary split](lean/DominationUnimodality/CyclicOrdinaryTransfer.lean), [ordinary bipartite](lean/DominationUnimodality/OrdinaryBipartiteFinite.lean) and [degree five](lean/DominationUnimodality/FiniteCertificate.lean).
- The other 22 comparisons use [GridWitness.lean](lean/DominationUnimodality/GridWitness.lean). The concrete declarations are in [GridTotal.lean](lean/DominationUnimodality/GridTotal.lean), [GridOrdinary3.lean](lean/DominationUnimodality/GridOrdinary3.lean), [GridOrdinary5.lean](lean/DominationUnimodality/GridOrdinary5.lean), [GridOrdinary10.lean](lean/DominationUnimodality/GridOrdinary10.lean) and [GridOrdinary12.lean](lean/DominationUnimodality/GridOrdinary12.lean).
- [FourierCertificate.lean](lean/DominationUnimodality/FourierCertificate.lean) proves the roots-of-unity filter and bounds the errors from omitted frequencies and aliasing. [CyclicGrid.lean](lean/DominationUnimodality/CyclicGrid.lean) applies the bounds to the four graph families. [GridBall.lean](lean/DominationUnimodality/GridBall.lean), [GridRootBall.lean](lean/DominationUnimodality/GridRootBall.lean) and [GridTransfer.lean](lean/DominationUnimodality/GridTransfer.lean) certify the complex arithmetic and matrix evaluations. [GridCheck.lean](lean/DominationUnimodality/GridCheck.lean) proves that a positive integer margin implies both strict inequalities. Each comparison recomputes the margin from the graph and grid parameters.
- Two more total split examples have orders $4664621$ and $1008246932$. [GridSupplement.lean](lean/DominationUnimodality/GridSupplement.lean) verifies the six reported relative mass bounds from [certificates.txt](certificates.txt) and the resulting strict valleys. [GridIntervals.lean](lean/DominationUnimodality/GridIntervals.lean) uses a geometric series of length $4039$ or $61117$. [GridIntervalBounds.lean](lean/DominationUnimodality/GridIntervalBounds.lean) bounds the three sums relative to the larger pure family.

## 7. Verification scope

[Audit.lean](lean/Audit.lean) checks that the entry point imports all 132 proof files, directly or indirectly. It checks the axiom dependencies of 2,880 theorem declarations across 133 modules, including the entry point. Of these, 2,829 use only the standard axioms `propext`, `Classical.choice` and `Quot.sound` or a subset of them. The other 51 depend on 30 distinct `native_decide` comparisons. This includes the tenfold example, which reuses the original degree-three split result. The threshold theorems, the growing blow-up theorem and the prism theorem have no native dependencies.

The finite comparisons require trust in Lean’s compiler and runtime. The arithmetic, error estimates and implications from the comparisons to the graph results have proofs in Lean. The [Python grid check](grid-certificates.txt) uses Arb and Acb with different grid parameters. Neither Python nor its saved output is an input to the Lean proofs.

The Lean upper bound uses a finite rank likelihood comparison and a mean value estimate. The finite proofs use integer comparisons or the grid method. Lean also proves the general estimates used in the independent Python calculations.

- [LocalLimit.lean](lean/DominationUnimodality/LocalLimit.lean) proves the grouped point probability error and the rounded interval for sums with at least nine fair terms. [LocalRounding.lean](lean/DominationUnimodality/LocalRounding.lean) relates the scaled square root to integer arithmetic for rational variances.
- [Bernstein.lean](lean/DominationUnimodality/Bernstein.lean) proves the one-sided tail bound and its rational upper bound.
- [CyclicNormalization.lean](lean/DominationUnimodality/CyclicNormalization.lean) connects the transfer matrix to the mixed mass estimate in [CyclicResidual.lean](lean/DominationUnimodality/CyclicResidual.lean). It proves the exact transition count for positive cycle lengths and bounds the residual after correction for the intersection.

Lean does not execute the Python calculations or the parameter searches. Results cited from other papers are background. The exact additive constants and least witness orders remain open.
