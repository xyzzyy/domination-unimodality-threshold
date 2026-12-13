module

public import DominationUnimodality.SoftConditionalLaw
public import DominationUnimodality.ConditionalCoordinate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integrated first moments and edge products for positive defect counts. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- A defective block has a positive total count at adjacent blocks. -/
theorem incidentCount_one_le (E : Finset (I × I))
    (u : I → ℕ) (uPos : ∀ v, 0 < u v) {j : I} (defect : j ∈ defectVertices E) :
    1 ≤ incidentCount E u j := by
  unfold defectVertices at defect
  have edge : ∃ e ∈ E, e.1 = j ∨ e.2 = j := by
    rcases mem_union.mp defect with hl | hr
    · obtain ⟨e, he, h⟩ := mem_image.mp hl
      exact ⟨e, he, Or.inl h⟩
    · obtain ⟨e, he, h⟩ := mem_image.mp hr
      exact ⟨e, he, Or.inr h⟩
  obtain ⟨e, he, inc⟩ := edge
  unfold incidentCount
  set deg := if e.1=j then (u e.2:ℝ) else (u e.1:ℝ)
  have one : 1 ≤ deg := by
    by_cases h : e.1=j
    · simpa [deg,h] using (show (1:ℝ) ≤ u e.2 by exact_mod_cast uPos e.2)
    · simpa [deg,h] using (show (1:ℝ) ≤ u e.1 by exact_mod_cast uPos e.1)
  exact one.trans (single_le_sum
    (f := fun c => if c.1 = j then (u c.2 : ℝ) else (u c.1 : ℝ))
    (fun c _ => by split <;> positivity) (mem_filter.mpr ⟨he,inc⟩))

omit [DecidableEq I] in
theorem countVectorWeight_pos (E : Finset (I × I)) (q : I → ℕ) (z : I → ℝ) (t : ℝ)
    (u : I → ℕ) (positive : ∀ v, 0 < z v) (valid : ∀ v, u v ≤ q v) :
    0 < countVectorWeight E q z t u := by
  unfold countVectorWeight
  apply mul_pos _ (Real.rpow_pos_of_pos (by norm_num) _)
  apply prod_pos
  intro v _
  exact mul_pos (by exact_mod_cast Nat.choose_pos (valid v)) (pow_pos (positive v) _)

/-- Conditional expectations of the positive counts at a defect block are
bounded by two. -/
theorem defectConditional_count_le_two (E : Finset (I × I)) (loopless : ∀ e ∈ E, e.1 ≠ e.2)
    (q : I → ℕ) (z : I → ℝ) {t : ℝ} (u : I → ℕ) (j : I)
    (copies : 48 ≤ t) (positive : ∀ v, 0 < z v) (valid : ∀ v, u v ≤ q v)
    (uPos : ∀ v, 0 < u v) (unpenalized : (q j : ℝ)*z j ≤ 712) (defect : j ∈ defectVertices E) :
    (∑ i ∈ range (q j), countVectorWeight E q z t (Function.update u j (i+1)) * (i+1 : ℕ)) ≤
      2 * ∑ i ∈ range (q j), countVectorWeight E q z t (Function.update u j (i+1)) := by
  let y := z j * (1/2 : ℝ)^(t*incidentCount E u j)
  let w (i : ℕ) := countVectorWeight E q z t (Function.update u j (i+1))
  let mass := ∑ i ∈ range (q j), w i
  have one := incidentCount_one_le E u uPos defect
  have qPos : 0 < q j := (uPos j).trans_le (valid j)
  have t0 : 0 ≤ t := by linarith
  have exponent : 48 ≤ t*incidentCount E u j := by
    exact copies.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left one t0)
  have yPos : 0 < y := mul_pos (positive j) (Real.rpow_pos_of_pos (by norm_num) _)
  have ySmall : (q j : ℝ)*y ≤ 1/4 := calc
    _ ≤ ((q j : ℝ)*z j)*(1/2 : ℝ)^48 := by
      dsimp only [y]
      rw [← mul_assoc, ← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by exact_mod_cast exponent)) (mul_nonneg (Nat.cast_nonneg _) (positive j).le)
    _ ≤ 712*(1/2 : ℝ)^48 := mul_le_mul_of_nonneg_right unpenalized (by positivity)
    _ ≤ _ := by norm_num
  have wPos (i : ℕ) (hi : i ∈ range (q j)) : 0 < w i := by
    apply countVectorWeight_pos E q z t _ positive
    intro v
    by_cases h : v = j
    · subst v; simpa using Nat.succ_le_of_lt (mem_range.mp hi)
    · simpa [Function.update_of_ne h] using valid v
  have massPos : 0 < mass := sum_pos' (fun i hi => (wPos i hi).le) ⟨0, mem_range.mpr qPos,
    wPos 0 (mem_range.mpr qPos)⟩
  have expect := (defectCountMass_first_moment qPos yPos ySmall).le
  have exactAt (i : ℕ) : defectCountMass (q j) y (i+1) = w i / mass :=
    (countVectorConditionalMass_eq E loopless q z t u j i positive valid).symm
  simp_rw [exactAt, ← mul_div_assoc] at expect
  rw [← sum_div, div_le_iff₀ massPos] at expect
  simpa only [w, mass, Nat.cast_succ, mul_comm] using expect

end DominationUnimodality
