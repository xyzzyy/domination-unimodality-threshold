module

public import DominationUnimodality.ProductMoments
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Aggregate perturbation estimates for the ordinary-domination coupling. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {Ω I E : Type*} [Fintype Ω]

/-- Sum the expected size changes from filled bundles and freed clause
copies. Only a bound on the total number of block edges is required. -/
theorem defectCoupling_mean_bound (weight S Y : Ω → ℝ) (B : Finset I) (edges : Finset E)
    (u : I → Ω → ℝ) (v : E → Ω → ℝ) {d t : ℝ}
    (w0 : ∀ x, 0 ≤ weight x) (d0 : 0 ≤ d)
    (changes : ∀ x, |S x - Y x| ≤ d * (∑ i ∈ B, u i x) + ∑ e ∈ edges, v e x)
    (emptyMean : ∀ i ∈ B, ∑ x, weight x * u i x ≤ 2)
    (clauseMean : ∀ e ∈ edges, ∑ x, weight x * v e x ≤ 2*t) :
    ∑ x, weight x * |S x - Y x| ≤ 2*d*B.card + 2*t*edges.card := by
  calc
    _ ≤ ∑ x, weight x * (d * (∑ i ∈ B, u i x) + ∑ e ∈ edges, v e x) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (changes x) (w0 x)
    _ = d * (∑ i ∈ B, ∑ x, weight x * u i x) + ∑ e ∈ edges, ∑ x, weight x * v e x := by
      simp only [mul_add, sum_add_distrib, mul_left_comm _ d, mul_sum]
      rw [sum_comm (s := univ) (t := B), sum_comm (s := univ) (t := edges)]
    _ ≤ d * (∑ _i ∈ B, (2:ℝ)) + ∑ _e ∈ edges, 2*t := by
      exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum emptyMean) d0) (sum_le_sum clauseMean)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- Finite weighted Markov inequality applied to the absolute difference
of two coupled sizes. -/
theorem defectCoupling_tail_le (weight S Y : Ω → ℝ) (w0 : ∀ x, 0 ≤ weight x)
    {radius : ℝ} (positive : 0 < radius) :
    ∑ x ∈ univ.filter (fun x => radius < |S x-Y x|), weight x ≤
      (∑ x, weight x * |S x-Y x|) / radius := by
  apply (le_div_iff₀ positive).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ x ∈ univ.filter (fun x => radius < |S x-Y x|), weight x * |S x-Y x| := by
      apply sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le (w0 x)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x _ _ => mul_nonneg (w0 x) (abs_nonneg _))

/-- With at most m/1024 defective blocks, the size perturbation exceeds
one thirty-second of the phase gap with probability at most one percent. -/
theorem defectCoupling_small_tail (weight S Y : Ω → ℝ) (w0 : ∀ x, 0 ≤ weight x)
    {d m defect edgeCount t gap : ℝ}
    (d0 : 0 < d) (m0 : 0 < m) (hDef : defect ≤ m/1024)
    (edgeBudget : 2*t*edgeCount ≤ d*m/1024) (separation : 100*m*d ≤ gap)
    (meanBound : ∑ x, weight x * |S x-Y x| ≤ 2*d*defect + 2*t*edgeCount) :
    ∑ x ∈ univ.filter (fun x => gap/32 < |S x-Y x|), weight x ≤ 1/100 := by
  have gapPos : 0 < gap := (show 0 < 100*m*d by positivity).trans_le separation
  have radius : 0 < gap/32 := by positivity
  have moment : ∑ x, weight x * |S x-Y x| ≤ (1/100) * (gap/32) := by
    nlinarith only [mul_le_mul_of_nonneg_left hDef (show 0 ≤ 2*d by positivity),
      edgeBudget, separation, meanBound, mul_nonneg d0.le m0.le]
  exact (defectCoupling_tail_le weight S Y w0 radius).trans ((div_le_iff₀ radius).mpr moment)

end DominationUnimodality
