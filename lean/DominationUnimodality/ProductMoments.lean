module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact means, variances, and deviations for finite weighted products. -/

@[expose] public section

open Finset

namespace DominationUnimodality

section Products
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {F : I → Type*} [∀ i, Fintype (F i)]

/-- The unnormalized weight of one outcome in a product of finite spaces. -/
noncomputable def productWeight (w : ∀ i, F i → ℝ) (x : ∀ i, F i) : ℝ :=
  ∏ i, w i (x i)

theorem sum_productWeight (w : ∀ i, F i → ℝ) :
    ∑ x : (∀ i, F i), productWeight w x = ∏ i, ∑ u : F i, w i u :=
  (Fintype.prod_sum w).symm

omit [∀ i, Fintype (F i)] in
private theorem productWeight_update_mul (w : ∀ i, F i → ℝ) (j : I)
    (g : F j → ℝ) (x : ∀ i, F i) :
    productWeight (Function.update w j (fun u => w j u * g u)) x =
      productWeight w x * g (x j) := by
  let update := Function.update w j (fun u => w j u * g u)
  have rest : ∏ i ∈ (univ : Finset I).erase j, update i (x i) =
      ∏ i ∈ (univ : Finset I).erase j, w i (x i) := by
    apply prod_congr rfl
    intro i hi
    simp only [update, Function.update_of_ne (mem_erase.mp hi).1]
  change (∏ i, update i (x i)) = (∏ i, w i (x i)) * g (x j)
  rw [← mul_prod_erase univ (fun i => update i (x i)) (mem_univ j),
    ← mul_prod_erase univ (fun i => w i (x i)) (mem_univ j), rest]
  simp only [update, Function.update_self]
  ring

/-- Under normalized product weights, a single coordinate has its original marginal weights. -/
theorem productWeight_single_mean (w : ∀ i, F i → ℝ)
    (normalized : ∀ i, ∑ u : F i, w i u = 1) (j : I) (g : F j → ℝ) :
    ∑ x : (∀ i, F i), productWeight w x * g (x j) = ∑ u : F j, w j u * g u := by
  simp_rw [← productWeight_update_mul, sum_productWeight]
  rw [prod_eq_single j]
  · simp [Function.update_self]
  · intro i _ hi
    simp [Function.update_of_ne hi, normalized]
  · simp

private theorem productWeight_cross_zero (w f : ∀ i, F i → ℝ)
    {i j : I} (distinct : j ≠ i) (centered : ∑ u : F j, w j u * f j u = 0) :
    ∑ x : (∀ k, F k), productWeight w x * f i (x i) * f j (x j) = 0 := by
  simp_rw [← productWeight_update_mul, sum_productWeight]
  apply prod_eq_zero (mem_univ j)
  simp [Function.update_self, Function.update_of_ne distinct, centered]

/-- The raw second moment of a sum of centered, independent coordinates
is the sum of their raw second moments. -/
theorem productWeight_centered_sum_sq (w f : ∀ i, F i → ℝ)
    (normalized : ∀ i, ∑ u : F i, w i u = 1)
    (centered : ∀ i, ∑ u : F i, w i u * f i u = 0) :
    ∑ x : (∀ i, F i), productWeight w x * (∑ i, f i (x i))^2 =
      ∑ i, ∑ u : F i, w i u * (f i u)^2 := by
  calc
    _ = ∑ x : (∀ i, F i), ∑ i, ∑ j, productWeight w x * f i (x i) * f j (x j) := by
      apply sum_congr rfl
      intro x _
      simp only [pow_two, mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    _ = ∑ i, ∑ j, ∑ x : (∀ i, F i), productWeight w x * f i (x i) * f j (x j) := by
      rw [sum_comm (s := univ) (t := (univ : Finset I))]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single i]
      · simp only [mul_assoc, ← pow_two]
        exact productWeight_single_mean w normalized i (fun u => (f i u)^2)
      · intro j _ h
        exact productWeight_cross_zero w f h (centered j)
      · simp

end Products

/-- The finite weighted Chebyshev bound. The center can be any prescribed
number and the weights can be unnormalized. -/
theorem weighted_mass_far_le {Ω : Type*} [Fintype Ω]
    (w f : Ω → ℝ) (nonneg : ∀ x, 0 ≤ w x) (center t : ℝ) (ht : 0 < t) :
    ∑ x ∈ univ with t ≤ |f x - center|, w x ≤
      (∑ x, w x * (f x - center)^2) / t^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ x ∈ univ with t ≤ |f x - center|, w x * (f x - center)^2 := by
      apply sum_le_sum
      intro x hx
      have sep := (mem_filter.mp hx).2
      apply mul_le_mul_of_nonneg_left _ (nonneg x)
      simpa only [sq_abs] using pow_le_pow_left₀ ht.le sep 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x _ _ => mul_nonneg (nonneg x) (sq_nonneg _))

end DominationUnimodality
