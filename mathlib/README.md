# Degree thresholds for unimodality in Mathlib

This project proves both degree thresholds of the paper, the graph constructions, and the finite certificates.

## Build

Use Lean `v4.36.0` and Mathlib revision `fc4f59e`. From this directory, run:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` checks the axioms of every theorem in the project. It also checks that the entry point imports every proof file.

## Results

The [project entry point](DominationUnimodality.lean) imports the results below. The [root README](../README.md) gives the Python commands.

| Result | Lean proof |
| --- | --- |
| Unimodality for at most $n$ tests of size at least $\lceil\tfrac12\log_2n+\log_2\log_2n+12\rceil$ for $n\ge2^{65536}$ | [LogarithmicUpper.lean](DominationUnimodality/LogarithmicUpper.lean), `unimodal_hits_of_logarithmicCutoff` |
| Bounds for the least forcing degree for each polynomial | [DegreeThreshold.lean](DominationUnimodality/DegreeThreshold.lean), `minimumDegreeThreshold_total_bounds` and `minimumDegreeThreshold_ordinary_bounds` |
| Connected split and bipartite witnesses at every sufficiently large order | [GraphClasses.lean](DominationUnimodality/GraphClasses.lean), `exists_class_witnesses`, using [TotalLowerBound.lean](DominationUnimodality/TotalLowerBound.lean) and [OrdinaryLowerBound.lean](DominationUnimodality/OrdinaryLowerBound.lean) |
| Unpadded total witnesses at every $d\ge42$ and independent blow-ups at every $t\ge14$ | [GrowingBlowUp.lean](DominationUnimodality/GrowingBlowUp.lean), `exists_unpadded_total` and `ExpanderBlowUp.exists_growing` |
| Central mode criterion and the tenfold example | [CentralMode.lean](DominationUnimodality/CentralMode.lean), `centralMode_dominationPolynomial` and `degreeThreeSplit_blowUp` |
| Independent and clique blow-up formulas, exact degrees and the two double blow-ups of an edge | [BlowUps.lean](DominationUnimodality/BlowUps.lean), [BlowUpExample.lean](DominationUnimodality/BlowUpExample.lean) |
| Prism identity, degree increase and two-valley criterion | [Prism.lean](DominationUnimodality/Prism.lean) and [PrismWindows.lean](DominationUnimodality/PrismWindows.lean) |
| Connected bipartite prisms with two strict valleys at the sharp degree scale for every sufficiently large even order | [PrismLowerBound.lean](DominationUnimodality/PrismLowerBound.lean), `exists_prism_twoValleys` |
| Complete bipartite graphs and log-concavity under convolution | [UnimodalExamples.lean](DominationUnimodality/UnimodalExamples.lean) and [LogConcave.lean](DominationUnimodality/LogConcave.lean) |

**Ordinary domination and the prism.** Lean uses 48 copies per clause. The [conditional law](DominationUnimodality/SoftConditionalLaw.lean) and [tail estimate](DominationUnimodality/DefectTail.lean) bound the number of empty bundles in each defect block. The [phase estimate](DominationUnimodality/ExpanderSoftWeights.lean) puts at least $12/25$ of the reference weight in each light family. The [variance proof](DominationUnimodality/SoftVariance.lean) and the [size comparison](DominationUnimodality/SoftWindow.lean) use a variance bound of $4n$ and $\Delta^2\ge409600n$. The probabilities of the two errors are each at most $1/100$. At least $49/50$ of each light family stays within $3\Delta/32$ of its reference mean, including the drift.

The [transfer proof](DominationUnimodality/OrdinaryTransfer.lean) converts these weights to counts. The [anchor correction](DominationUnimodality/OrdinaryWindowCorrections.lean) bounds the actual count by $32/31$ times the reference count. Hence $(12/25)(49/50)(31/32)>9/20$ of all dominating sets lie in each of two disjoint intervals. [PrismPhases.lean](DominationUnimodality/PrismPhases.lean) proves the integer endpoint bounds and applies the square identity. The prism theorem uses this paper’s own ordinary witnesses.

**Finite certificates.** The 28 coefficient comparisons comprise 16 original cases and 12 smaller cases. The smaller cases cover both graph types for total domination and split graphs for ordinary domination. All 28 are verified in Lean. Minimality of the orders is open.

- Four original degree-three comparisons and the original total degree-five pair use integer bounds. See [total split](DominationUnimodality/DegreeThreeWitness.lean), [total bipartite](DominationUnimodality/DegreeThreeBipartite.lean), [ordinary split](DominationUnimodality/CyclicOrdinaryTransfer.lean), [ordinary bipartite](DominationUnimodality/OrdinaryBipartiteFinite.lean) and [degree five](DominationUnimodality/FiniteCertificate.lean).
- The other 22 comparisons use [GridWitness.lean](DominationUnimodality/GridWitness.lean). The concrete declarations are in [GridTotal.lean](DominationUnimodality/GridTotal.lean), [GridOrdinary3.lean](DominationUnimodality/GridOrdinary3.lean), [GridOrdinary5.lean](DominationUnimodality/GridOrdinary5.lean), [GridOrdinary10.lean](DominationUnimodality/GridOrdinary10.lean) and [GridOrdinary12.lean](DominationUnimodality/GridOrdinary12.lean).
- [FourierCertificate.lean](DominationUnimodality/FourierCertificate.lean) proves the roots-of-unity filter and bounds the errors from omitted frequencies and aliasing. [CyclicGrid.lean](DominationUnimodality/CyclicGrid.lean) applies the bounds to the four graph families. [GridBall.lean](DominationUnimodality/GridBall.lean), [GridRootBall.lean](DominationUnimodality/GridRootBall.lean) and [GridTransfer.lean](DominationUnimodality/GridTransfer.lean) certify the complex arithmetic and matrix evaluations. [GridCheck.lean](DominationUnimodality/GridCheck.lean) proves that a positive integer margin implies both strict inequalities. Each comparison recomputes the margin from the graph and grid parameters.
- Two more total split examples have orders $4664621$ and $1008246932$. [GridSupplement.lean](DominationUnimodality/GridSupplement.lean) verifies the six reported relative mass bounds from [certificates.txt](../verification/certificates.txt) and the resulting strict valleys. [GridIntervals.lean](DominationUnimodality/GridIntervals.lean) uses a geometric series of length $4039$ or $61117$. [GridIntervalBounds.lean](DominationUnimodality/GridIntervalBounds.lean) bounds the three sums relative to the larger pure family.

## Verification scope

[Audit.lean](Audit.lean) checks that the entry point imports all 132 proof files, directly or indirectly. It checks the axiom dependencies of 2,880 theorem declarations across 133 modules, including the entry point. Of these, 2,829 use only the standard axioms `propext`, `Classical.choice` and `Quot.sound` or a subset of them. The other 51 depend on 30 distinct `native_decide` comparisons. This includes the tenfold example, which reuses the original degree-three split result. The threshold theorems, the growing blow-up theorem and the prism theorem have no native dependencies.

The finite comparisons require trust in Lean’s compiler and runtime. The arithmetic, error estimates and implications from the comparisons to the graph results have proofs in Lean. The [Python grid check](../verification/grid-certificates.txt) uses Arb and Acb with different grid parameters. Neither Python nor its saved output is an input to the Lean proofs.

The Lean upper bound uses a finite rank likelihood comparison and a mean value estimate. The finite proofs use integer comparisons or the grid method. Lean also proves the general estimates used in the independent Python calculations.

- [LocalLimit.lean](DominationUnimodality/LocalLimit.lean) proves the grouped point probability error and the rounded interval for sums with at least nine fair terms. [LocalRounding.lean](DominationUnimodality/LocalRounding.lean) relates the scaled square root to integer arithmetic for rational variances.
- [Bernstein.lean](DominationUnimodality/Bernstein.lean) proves the one-sided tail bound and its rational upper bound.
- [CyclicNormalization.lean](DominationUnimodality/CyclicNormalization.lean) connects the transfer matrix to the mixed mass estimate in [CyclicResidual.lean](DominationUnimodality/CyclicResidual.lean). It proves the exact transition count for positive cycle lengths and bounds the residual after correction for the intersection.

Lean does not execute the Python calculations or the parameter searches. Results cited from other papers are background. The exact additive constants and least witness orders remain open.
