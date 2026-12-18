module

public import DominationUnimodality.SoftConditionalLaw
public import DominationUnimodality.DefectExpectations
public import DominationUnimodality.ConditionalCoordinate
public import DominationUnimodality.SoftPhases
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integrated empty-count moments on one support fiber of the soft
count-vector law. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The count-vector weight restricted to vectors with a prescribed support. -/
noncomputable def countVectorSupportWeight (E : Finset (I × I)) (q : I → ℕ) (z : I → ℝ)
    (t : ℝ) (X : Finset I) (u : I → ℕ) : ℝ :=
  countVectorWeight E q z t u * (if ∀ v, 0 < u v ↔ v ∈ X then 1 else 0)

theorem countVectorSupportWeight_nonneg (E : Finset (I × I)) (q : I → ℕ) (z : I → ℝ)
    (t : ℝ) (X : Finset I) (u : I → ℕ) (positive : ∀ v, 0 < z v) :
    0 ≤ countVectorSupportWeight E q z t X u := by
  unfold countVectorSupportWeight
  apply mul_nonneg _ (by split <;> norm_num)
  unfold countVectorWeight
  apply mul_nonneg _ (Real.rpow_nonneg (by norm_num) _)
  apply prod_nonneg
  intro v _
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (positive v).le _)

omit [Fintype I] in
/-- A defective block has a positive incident count when the other blocks
of the support have positive counts. -/
theorem incidentCount_one_le_of_support (E : Finset (I × I))
    (loopless : ∀ e ∈ E, e.1 ≠ e.2) (X : Finset I) (u : I → ℕ) (j : I)
    (defect : j ∈ defectsInStatus E X)
    (hpos : ∀ v ∈ X, v ≠ j → 0 < u v) :
    1 ≤ incidentCount E u j := by
  have hedge : ∃ e ∈ internalEdges E X, e.1 = j ∨ e.2 = j := by
    have h := defect
    simp only [defectsInStatus, defectVertices, mem_union, mem_image] at h
    rcases h with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩
  obtain ⟨e, he, inc⟩ := hedge
  obtain ⟨heE, hfX, hsX⟩ := mem_filter.mp he
  have hloop : e.1 ≠ e.2 := loopless e heE
  unfold incidentCount
  have hterm : (1:ℝ) ≤ (if e.1 = j then (u e.2 : ℝ) else (u e.1 : ℝ)) := by
    by_cases h1 : e.1 = j
    · rw [ite_eq_left h1]
      have hne : e.2 ≠ j := fun h => hloop (h1.trans h.symm)
      exact_mod_cast hpos e.2 hsX hne
    · have h2 : e.2 = j := inc.resolve_left h1
      rw [ite_eq_right h1]
      have hne : e.1 ≠ j := h1
      exact_mod_cast hpos e.1 hfX hne
  refine hterm.trans (single_le_sum (f := fun c => if c.1 = j then (u c.2 : ℝ) else (u c.1 : ℝ))
    (fun c _ => by split <;> positivity) (mem_filter.mpr ⟨heE, inc⟩))

/-- The conditional empty-count expectation at a defective block on a
support fiber is at most two. -/
theorem defectConditional_count_le_two_support (E : Finset (I × I))
    (loopless : ∀ e ∈ E, e.1 ≠ e.2) (q : I → ℕ) (z : I → ℝ) {t : ℝ} (X : Finset I)
    (u : I → ℕ) (j : I) (hq : 0 < q j)
    (copies : 48 ≤ t) (positive : ∀ v, 0 < z v) (valid : ∀ v, u v ≤ q v)
    (hpos : ∀ v ∈ X, v ≠ j → 0 < u v) (unpenalized : (q j : ℝ) * z j ≤ 712)
    (defect : j ∈ defectsInStatus E X) :
    (∑ i ∈ range (q j), countVectorWeight E q z t (Function.update u j (i+1)) * (i+1 : ℕ)) ≤
      2 * ∑ i ∈ range (q j), countVectorWeight E q z t (Function.update u j (i+1)) := by
  let y := z j * (1/2 : ℝ)^(t*incidentCount E u j)
  let w (i : ℕ) := countVectorWeight E q z t (Function.update u j (i+1))
  let mass := ∑ i ∈ range (q j), w i
  have one := incidentCount_one_le_of_support E loopless X u j defect hpos
  have t0 : 0 ≤ t := by linarith
  have exponent : 48 ≤ t*incidentCount E u j :=
    copies.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left one t0)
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
  have massPos : 0 < mass := sum_pos' (fun i hi => (wPos i hi).le) ⟨0, mem_range.mpr hq,
    wPos 0 (mem_range.mpr hq)⟩
  have expect := (defectCountMass_first_moment hq yPos ySmall).le
  have exactAt (i : ℕ) : defectCountMass (q j) y (i+1) = w i / mass :=
    (countVectorConditionalMass_eq E loopless q z t u j i positive valid).symm
  simp_rw [exactAt, ← mul_div_assoc] at expect
  rw [← sum_div, div_le_iff₀ massPos] at expect
  simpa only [w, mass, Nat.cast_succ, mul_comm] using expect

variable (E : Finset (I × I)) (loopless : ∀ e ∈ E, e.1 ≠ e.2) (q : I → ℕ) (z : I → ℝ)
  {t : ℝ} (copies : 48 ≤ t) (positive : ∀ v, 0 < z v)
  (unpenalized : ∀ v, (q v : ℝ) * z v ≤ 712)

omit [Fintype I] in
private theorem supportWeight_update_val (x : (∀ v, Fin (q v + 1))) (j : I)
    (a : Fin (q j + 1)) :
    (fun v => ((Function.update x j a) v).val) =
      Function.update (fun v => (x v).val) j a.val := by
  funext v
  by_cases h : v = j
  · subst v; simp
  · simp [Function.update_of_ne h]

include loopless copies positive unpenalized in
/-- The one-coordinate conditional bound on a support fiber, in the form
required by `weighted_coordinate_conditional_bound`. -/
theorem countVectorSupport_conditional_bound (X : Finset I) (j : I) (hq : 0 < q j)
    (defect : j ∈ defectsInStatus E X) (x : ∀ v, Fin (q v + 1)) :
    (∑ a : Fin (q j + 1),
      countVectorSupportWeight E q z t X (fun v => ((Function.update x j a) v).val) * (a.val : ℝ)) ≤
      2 * ∑ a : Fin (q j + 1),
        countVectorSupportWeight E q z t X (fun v => ((Function.update x j a) v).val) := by
  classical
  let u : I → ℕ := fun v => (x v).val
  have hjX : j ∈ X := defectsInStatus_subset E X defect
  have hupd (a : Fin (q j + 1)) :
      (fun v => ((Function.update x j a) v).val) = Function.update u j a.val :=
    supportWeight_update_val q x j a
  by_cases hsupp : ∀ v, v ≠ j → (0 < u v ↔ v ∈ X)
  · have hpos : ∀ v ∈ X, v ≠ j → 0 < u v := fun v hv hne => (hsupp v hne).mpr hv
    have hvalid : ∀ v, u v ≤ q v := fun v => Nat.le_of_lt_succ (x v).isLt
    have hweight (k : ℕ) :
        countVectorSupportWeight E q z t X (Function.update u j k) =
          if 0 < k then countVectorWeight E q z t (Function.update u j k) else 0 := by
      by_cases hk : 0 < k
      · have hall : ∀ v, 0 < Function.update u j k v ↔ v ∈ X := by
          intro v
          by_cases hv : v = j
          · subst v; simp [hk, hjX]
          · simp [Function.update_of_ne hv, hsupp v hv]
        unfold countVectorSupportWeight
        rw [ite_eq_left hall, ite_eq_left hk, mul_one]
      · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
        subst k
        have hnot : ¬ (∀ v, 0 < Function.update u j 0 v ↔ v ∈ X) := by
          intro hall
          have hj := hall j
          rw [Function.update_self] at hj
          exact absurd (hj.mpr hjX) (lt_irrefl 0)
        unfold countVectorSupportWeight
        rw [ite_eq_right hnot, ite_eq_right hk, mul_zero]
    have hsum (F : ℕ → ℝ) :
        (∑ a : Fin (q j + 1),
          countVectorSupportWeight E q z t X (Function.update u j a.val) * F a.val) =
          ∑ i ∈ range (q j), countVectorWeight E q z t (Function.update u j (i+1)) * F (i+1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => countVectorSupportWeight E q z t X
        (Function.update u j k) * F k) (q j + 1), sum_range_succ']
      simp_rw [hweight]
      simp
    have hsumF := hsum (fun k => (k : ℝ))
    have hsum1 : (∑ a : Fin (q j + 1),
        countVectorSupportWeight E q z t X (Function.update u j a.val)) =
        ∑ i ∈ range (q j), countVectorWeight E q z t (Function.update u j (i+1)) := by
      have h := hsum (fun _ => (1:ℝ))
      simpa using h
    simp_rw [hupd]
    rw [hsumF, hsum1]
    exact defectConditional_count_le_two_support E loopless q z X u j hq copies positive
      hvalid hpos (unpenalized j) defect
  · push Not at hsupp
    obtain ⟨v, hvj, hfail⟩ := hsupp
    have hz (a : Fin (q j + 1)) :
        countVectorSupportWeight E q z t X (fun w => ((Function.update x j a) w).val) = 0 := by
      rw [hupd a]
      unfold countVectorSupportWeight
      have hnot : ¬ (∀ w, 0 < Function.update u j a.val w ↔ w ∈ X) := by
        intro hall
        have hv := hall v
        rw [Function.update_of_ne hvj] at hv
        rcases hfail with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (hv.mp h1)
        · exact absurd (hv.mpr h2) (by omega)
      rw [ite_eq_right hnot, mul_zero]
    simp [hz]

include loopless copies positive unpenalized in
/-- Integrated expectation of the empty count at a defective block on a
support fiber. -/
theorem countVectorSupport_expectation_le_two (X : Finset I) (j : I) (hq : 0 < q j)
    (defect : j ∈ defectsInStatus E X) :
    (∑ u : (∀ v, Fin (q v + 1)),
      countVectorSupportWeight E q z t X (fun v => (u v).val) * ((u j).val : ℝ)) ≤
      2 * ∑ u : (∀ v, Fin (q v + 1)), countVectorSupportWeight E q z t X (fun v => (u v).val) := by
  classical
  have h := weighted_coordinate_conditional_bound
    (fun u : (∀ v, Fin (q v + 1)) => countVectorSupportWeight E q z t X (fun v => (u v).val))
    (fun _ => (1:ℝ)) j (fun a : Fin (q j + 1) => (a.val : ℝ)) 2 (fun _ => by norm_num)
    (fun x a => rfl) (fun x =>
      countVectorSupport_conditional_bound E loopless q z copies positive unpenalized X j hq
        defect x)
  simpa using h

include loopless copies positive unpenalized in
/-- Integrated expectation of a product of adjacent empty counts on a
support fiber. -/
theorem countVectorSupport_edge_expectation_le_four (X : Finset I) {e : I × I}
    (he : e ∈ internalEdges E X) (hq1 : 0 < q e.1) (hq2 : 0 < q e.2) :
    (∑ u : (∀ v, Fin (q v + 1)),
      countVectorSupportWeight E q z t X (fun v => (u v).val) *
        ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) ≤
      4 * ∑ u : (∀ v, Fin (q v + 1)), countVectorSupportWeight E q z t X (fun v => (u v).val) := by
  classical
  obtain ⟨heE, hfX, hsX⟩ := mem_filter.mp he
  have hloop : e.1 ≠ e.2 := loopless e heE
  have defect1 : e.1 ∈ defectsInStatus E X := by
    unfold defectsInStatus defectVertices
    exact mem_union_left _ (mem_image.mpr ⟨e, he, rfl⟩)
  have defect2 : e.2 ∈ defectsInStatus E X := by
    unfold defectsInStatus defectVertices
    exact mem_union_right _ (mem_image.mpr ⟨e, he, rfl⟩)
  have h := weighted_coordinate_conditional_bound
    (fun u : (∀ v, Fin (q v + 1)) => countVectorSupportWeight E q z t X (fun v => (u v).val))
    (fun u : (∀ v, Fin (q v + 1)) => ((u e.2).val : ℝ)) e.1
    (fun a : Fin (q e.1 + 1) => (a.val : ℝ)) 2
    (fun u => Nat.cast_nonneg _) (fun x a => by simp [Function.update_of_ne (Ne.symm hloop)])
    (fun x =>
      countVectorSupport_conditional_bound E loopless q z copies positive unpenalized X e.1 hq1
        defect1 x)
  have h2 := countVectorSupport_expectation_le_two E loopless q z copies positive unpenalized
    X e.2 hq2 defect2
  have hsum2 : (∑ u : (∀ v, Fin (q v + 1)),
      ((u e.2).val : ℝ) * countVectorSupportWeight E q z t X (fun v => (u v).val)) ≤
      2 * ∑ u : (∀ v, Fin (q v + 1)), countVectorSupportWeight E q z t X (fun v => (u v).val) := by
    have congr : (∑ u : (∀ v, Fin (q v + 1)),
        ((u e.2).val : ℝ) * countVectorSupportWeight E q z t X (fun v => (u v).val)) =
        ∑ u : (∀ v, Fin (q v + 1)),
          countVectorSupportWeight E q z t X (fun v => (u v).val) * ((u e.2).val : ℝ) := by
      apply sum_congr rfl
      intro u _
      ring
    rw [congr]
    exact h2
  have hcongr : (∑ u : (∀ v, Fin (q v + 1)),
      ((u e.2).val : ℝ) * (countVectorSupportWeight E q z t X (fun v => (u v).val) *
        ((u e.1).val : ℝ))) =
      ∑ u : (∀ v, Fin (q v + 1)),
        countVectorSupportWeight E q z t X (fun v => (u v).val) *
          ((u e.1).val : ℝ) * ((u e.2).val : ℝ) := by
    apply sum_congr rfl
    intro u _
    ring
  rw [hcongr] at h
  linarith only [h, hsum2]

end DominationUnimodality
