module

public import DominationUnimodality.BlowUps
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! The two double blow-ups of the single edge differ at rank two. -/

@[expose] public section

namespace DominationUnimodality

open Finset Polynomial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem edge_double_blowUp (clique : Bool) :
    dominationPolynomial (graphBlowUp (⊤ : SimpleGraph Bool) 2 clique) false =
      C (if clique then 6 else 4) * X^2 + C 4 * X^3 + X^4 := by
  ext k
  rw [dominationPolynomial_coeff, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
    coeff_X_pow, coeff_X_pow, coeff_X_pow]
  by_cases h : k ≤ 4
  · cases clique <;> interval_cases k <;> decide +kernel
  · have large : 4 < k := by omega
    have z : ∀ s : Finset (Σ _ : Bool, Fin 2), s.card < k := by
      intro s
      exact lt_of_le_of_lt (card_le_univ _) (by simpa using large)
    have empty : (univ : Finset (Σ _ : Bool, Fin 2)).powersetCard k = ∅ := by
      ext s
      simp [mem_powersetCard,(z s).ne]
    simp [rankCount,rank,empty,show k ≠ 2 by omega,show k ≠ 3 by omega,show k ≠ 4 by omega]

end DominationUnimodality
