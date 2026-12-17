module

public import DominationUnimodality.SoftCountVectors
public import DominationUnimodality.DefectTail
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact one-block law after fixing the counts at all other blocks. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Sum of the opposite endpoint counts over the edges incident to one block. -/
def incidentCount (E : Finset (I × I)) (u : I → ℕ) (j : I) : ℝ :=
  ∑ e ∈ E.filter (fun e => e.1 = j ∨ e.2 = j),
    if e.1 = j then (u e.2 : ℝ) else (u e.1 : ℝ)

omit [Fintype I] in
/-- The interaction exponent is affine in the empty count at one block. -/
theorem interaction_update (E : Finset (I × I)) (loopless : ∀ e ∈ E, e.1 ≠ e.2)
    (u : I → ℕ) (j : I) (k : ℕ) :
    (∑ e ∈ E, (Function.update u j k e.1 : ℝ) * (Function.update u j k e.2 : ℝ)) =
      (∑ e ∈ E.filter (fun e => e.1 ≠ j ∧ e.2 ≠ j), (u e.1 : ℝ) * (u e.2 : ℝ)) +
        (k : ℝ) * incidentCount E u j := by
  let v := Function.update u j k
  have h := sum_filter_add_sum_filter_not (s := E) (fun e => e.1 ≠ j ∧ e.2 ≠ j)
    (fun e => (v e.1 : ℝ)*(v e.2 : ℝ))
  rw [← h, incidentCount, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro e he
    obtain ⟨left, right⟩ := (mem_filter.mp he).2
    simp only [v, Function.update_of_ne left, Function.update_of_ne right]
  · have eq : E.filter (fun e => ¬ (e.1 ≠ j ∧ e.2 ≠ j)) =
        E.filter (fun e => e.1 = j ∨ e.2 = j) := by
      ext e
      simp only [mem_filter]
      tauto
    rw [eq]
    apply sum_congr rfl
    intro e he
    have noLoop := loopless e (mem_filter.mp he).1
    by_cases left : e.1 = j
    · have right : e.2 ≠ j := fun h => noLoop (left.trans h.symm)
      simp [v, left, Function.update_of_ne right]
    · have right := ((mem_filter.mp he).2).resolve_left left
      simp [v, right, left, mul_comm]

/-- Count-vector weight for the soft clause-copy model. -/
noncomputable def countVectorWeight (E : Finset (I × I)) (q : I → ℕ) (z : I → ℝ)
    (t : ℝ) (u : I → ℕ) : ℝ :=
  (∏ i, ((q i).choose (u i) : ℝ) * z i ^ u i) *
    (1/2 : ℝ)^(t * ∑ e ∈ E, (u e.1 : ℝ) * (u e.2 : ℝ))

/-- When the other counts are fixed, the local weight is a binomial
weight with the exact adjusted empty-to-nonempty ratio. -/
theorem countVectorWeight_update (E : Finset (I × I)) (loopless : ∀ e ∈ E, e.1 ≠ e.2)
    (q : I → ℕ) (z : I → ℝ) (t : ℝ) (u : I → ℕ) (j : I) (k : ℕ) :
    let factor := (∏ i ∈ univ.erase j, ((q i).choose (u i) : ℝ) * z i ^ u i) *
      (1/2 : ℝ)^(t * ∑ e ∈ E.filter (fun e => e.1 ≠ j ∧ e.2 ≠ j), (u e.1 : ℝ) * (u e.2 : ℝ))
    let y := z j * (1/2 : ℝ)^(t * incidentCount E u j)
    countVectorWeight E q z t (Function.update u j k) = factor * ((q j).choose k : ℝ) * y^k := by
  let v := Function.update u j k
  have rest : (∏ i ∈ univ.erase j, ((q i).choose (v i) : ℝ)* z i ^ v i) =
      ∏ i ∈ univ.erase j, ((q i).choose (u i) : ℝ)* z i ^ u i := by
    apply prod_congr rfl
    intro i hi
    simp only [v, Function.update_of_ne (mem_erase.mp hi).1]
  dsimp only
  unfold countVectorWeight
  rw [interaction_update E loopless u j k, mul_add,
    Real.rpow_add (by norm_num), ← mul_prod_erase univ
      (fun i => ((q i).choose (v i) : ℝ)* z i ^ v i) (mem_univ j), rest]
  simp only [v, Function.update_self, mul_pow]
  have h : (1/2 : ℝ)^(t*((k:ℝ)*incidentCount E u j)) =
      ((1/2 : ℝ)^(t*incidentCount E u j))^k := by
    rw [show t * ((k : ℝ)*incidentCount E u j) = (t*incidentCount E u j)*(k:ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [h]
  ring

theorem positive_binomial_weights_sum (q : ℕ) (y : ℝ) :
    ∑ k ∈ range q, (q.choose (k+1):ℝ)*y^(k+1) = (1+y)^q-1 := by
  have e := add_pow y (1:ℝ) q
  simp only [one_pow, mul_comm (y ^ _)] at e
  rw [sum_range_succ'] at e
  rw [add_comm (1:ℝ) y, e]
  simp [mul_comm]

/-- The conditional mass of the count at a bad block is exactly the
positive binomial law, with the penalty absorbed into the local ratio. -/
theorem countVectorConditionalMass_eq (E : Finset (I × I)) (loopless : ∀ e ∈ E, e.1 ≠ e.2)
    (q : I → ℕ) (z : I → ℝ) (t : ℝ) (u : I → ℕ) (j : I) (k : ℕ)
    (zPos : ∀ v, 0 < z v) (valid : ∀ v, u v ≤ q v) :
    let y := z j * (1/2 : ℝ)^(t * incidentCount E u j)
    countVectorWeight E q z t (Function.update u j (k+1)) /
      (∑ i ∈ range (q j), countVectorWeight E q z t (Function.update u j (i+1))) =
      defectCountMass (q j) y (k+1) := by
  let y := z j * (1/2 : ℝ)^(t * incidentCount E u j)
  let factor := (∏ i ∈ univ.erase j, ((q i).choose (u i) : ℝ) * z i ^ u i) *
    (1/2 : ℝ)^(t * ∑ e ∈ E.filter (fun e => e.1 ≠ j ∧ e.2 ≠ j), (u e.1 : ℝ) * (u e.2 : ℝ))
  have factorPos : 0 < factor := by
    apply mul_pos _ (Real.rpow_pos_of_pos (by norm_num) _)
    apply prod_pos
    intro i _
    exact mul_pos (by exact_mod_cast Nat.choose_pos (valid i)) (pow_pos (zPos i) _)
  have entry (i : ℕ) :
      countVectorWeight E q z t (Function.update u j (i+1)) =
        factor * ((q j).choose (i+1) : ℝ) * y^(i+1) :=
    countVectorWeight_update E loopless q z t u j (i+1)
  change _ = defectCountMass (q j) y (k+1)
  simp_rw [entry, mul_assoc]
  rw [← mul_sum, positive_binomial_weights_sum, mul_div_mul_left _ _ factorPos.ne']
  rfl

end DominationUnimodality
