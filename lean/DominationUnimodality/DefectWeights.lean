module

public import DominationUnimodality.DefectTail
public import DominationUnimodality.ProductMoments
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Factor the soft interaction bound into separate defect-block contributions. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [DecidableEq I]

/-- The blocks incident to an edge between two bad blocks. -/
def defectVertices (edges : Finset (I × I)) : Finset I :=
  edges.image Prod.fst ∪ edges.image Prod.snd

/-- The sum over distinct incident blocks is at most the sum over incidences. -/
theorem sum_defectVertices_le (edges : Finset (I × I)) (u : I → ℝ) (nonneg : ∀ v, 0 ≤ u v) :
    ∑ v ∈ defectVertices edges, u v ≤ ∑ e ∈ edges, (u e.1 + u e.2) := by
  unfold defectVertices
  rw [sum_add_distrib]
  calc
    _ ≤ (∑ v ∈ edges.image Prod.fst, u v) + (∑ v ∈ edges.image Prod.snd, u v) := by
      have both := sum_union_inter (s₁ := edges.image Prod.fst) (s₂ := edges.image Prod.snd) (f := u)
      have h : 0 ≤ ∑ v ∈ edges.image Prod.fst ∩ edges.image Prod.snd, u v :=
        sum_nonneg fun v _ => nonneg v
      linarith only [both, h]
    _ ≤ _ := add_le_add
      (sum_image_le_of_nonneg (fun v _ => nonneg v))
      (sum_image_le_of_nonneg (fun v _ => nonneg v))

/-- Charge at least half the empty count of each defective block to the
penalty from the unhit clauses. -/
theorem defect_penalty_le_product (edges : Finset (I × I)) (u : I → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (nonneg : ∀ v, 0 ≤ u v)
    (incident : ∀ e ∈ edges, 1 ≤ u e.1 ∧ 1 ≤ u e.2) :
    (1 / 2 : ℝ) ^ (t * ∑ e ∈ edges, u e.1 * u e.2) ≤
      ∏ v ∈ defectVertices edges, (1 / 2 : ℝ) ^ (t * u v / 2) := by
  rw [← Real.rpow_sum_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
  apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
  have pair :
      ∑ e ∈ edges, ((u e.1 + u e.2) / 2) ≤ ∑ e ∈ edges, u e.1 * u e.2 := by
    apply sum_le_sum
    intro e he
    obtain ⟨hi, hj⟩ := incident e he
    nlinarith only [hi, hj, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)]
  rw [← sum_div] at pair
  have total : (∑ v ∈ defectVertices edges, u v) / 2 ≤ ∑ e ∈ edges, u e.1 * u e.2 :=
    (div_le_div_of_nonneg_right (sum_defectVertices_le edges u nonneg) (by norm_num)).trans pair
  rw [← sum_div, ← mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left total ht

variable [Fintype I]
variable {C : I → Type*} [∀ v, Fintype (C v)]

/-- In a fixed status, the exact soft interaction may be replaced by a
product of local defect penalties. Summation then factors over the blocks. -/
theorem soft_status_weight_le (edges : Finset (I × I)) (w u : ∀ v, C v → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (w0 : ∀ v x, 0 ≤ w v x) (u0 : ∀ v x, 0 ≤ u v x)
    (incident : ∀ e ∈ edges, (∀ x, 1 ≤ u e.1 x) ∧ (∀ x, 1 ≤ u e.2 x)) :
    (∑ X : (∀ v, C v),
      productWeight w X * (1 / 2 : ℝ)^
        (t * ∑ e ∈ edges, u e.1 (X e.1) * u e.2 (X e.2))) ≤
      ∏ v, ∑ x : C v,
        w v x * (if v ∈ defectVertices edges then (1 / 2 : ℝ)^(t * u v x / 2) else 1) := by
  let localWeight (v : I) (x : C v) :=
    w v x * (if v ∈ defectVertices edges then (1 / 2 : ℝ)^(t * u v x / 2) else 1)
  calc
    _ ≤ ∑ X : (∀ v, C v), productWeight localWeight X := by
      apply sum_le_sum
      intro X _
      have factors :
          productWeight localWeight X = productWeight w X *
            ∏ v ∈ defectVertices edges, (1 / 2 : ℝ)^(t * u v (X v) / 2) := by
        unfold productWeight localWeight
        rw [prod_mul_distrib, prod_ite]
        simp
      rw [factors]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun v _ => w0 v (X v))
      exact defect_penalty_le_product edges (fun v => u v (X v)) ht
        (fun v => u0 v (X v)) (fun e he => ⟨(incident e he).1 _, (incident e he).2 _⟩)
    _ = _ := sum_productWeight localWeight

end DominationUnimodality
