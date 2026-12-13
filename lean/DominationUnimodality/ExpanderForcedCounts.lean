module

public import DominationUnimodality.LowerGraphs
public import DominationUnimodality.ClauseCounts

/-! Count the forced ordinary clauses in the concrete expander realization. -/

@[expose] public section

open Finset
set_option synthInstance.maxSize 512

namespace DominationUnimodality

variable {m a b q t : ℕ} {r : Fin m → ℕ}

def leftExpanderEmptyBundles (s : Finset (ExpanderVariables m a b q r)) (i : Fin m) : Finset (Fin q) :=
  univ.filter fun j => ∀ x, leftBundleVertex r i j x ∉ s

def rightExpanderEmptyBundles (s : Finset (ExpanderVariables m a b q r)) (i : Fin m) : Finset (Fin (r i)) :=
  univ.filter fun j => ∀ x, rightExpanderBundleVertex r i j x ∉ s

/-- An edge forces exactly t copies for each pair of empty bundles. -/
theorem card_expanderForcedClauses (E : Finset (Fin m × Fin m))
    (s : Finset (ExpanderVariables m a b q r)) :
    (forcedClauses (expanderNeighborhood (E:=E) (t:=t)) s).card =
      ∑ e ∈ E, (leftExpanderEmptyBundles s e.1).card * (rightExpanderEmptyBundles s e.2).card * t := by
  classical
  let choices (e : E) := (leftExpanderEmptyBundles s e.1.1) ×ˢ
    ((rightExpanderEmptyBundles s e.1.2) ×ˢ (univ : Finset (Fin t)))
  have shape : forcedClauses (expanderNeighborhood (E:=E) (t:=t)) s =
      (univ : Finset E).sigma choices := by
    ext c
    simp only [forcedClauses, mem_filter, mem_univ, true_and, mem_sigma, choices, mem_product]
    rw [← not_iff_not, not_disjoint_iff, hits_expanderNeighborhood_iff, not_and_or]
    simp only [leftExpanderEmptyBundles, rightExpanderEmptyBundles, mem_filter, mem_univ,
      true_and, and_true, not_forall, not_not]
  rw [shape, card_sigma, ← sum_attach E]
  simp [choices, card_product, Nat.mul_assoc]

/-- The ordinary split polynomial for a covered, unpadded expander graph
uses the exact forced-clause count for each variable selection. -/
theorem ordinaryDominationPolynomial_expanderSplit
    (E : Finset (Fin m × Fin m)) (covered : ∀ v : ExpanderVariables m a b q r,
      ∃ c : ExpanderClauses E q r t, v ∈ expanderNeighborhood c) :
    dominationPolynomial (splitClauseGraph
      (expanderNeighborhood (E:=E) (t:=t) (a:=a) (b:=b) (q:=q) (r:=r))) true =
      ∑ s : Finset (ExpanderVariables m a b q r),
        let h := ∑ e ∈ E, (leftExpanderEmptyBundles s e.1).card * (rightExpanderEmptyBundles s e.2).card * t
        (Polynomial.X : Polynomial ℕ)^(s.card+h) * (1+Polynomial.X)^(Fintype.card (ExpanderClauses E q r t)-h) := by
  rw [ordinaryDominationPolynomial_splitClauseGraph _ covered]
  simp_rw [card_expanderForcedClauses]

end DominationUnimodality
