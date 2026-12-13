module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds for the number of empty bundles at a defect block. -/

@[expose] public section

open Finset

namespace DominationUnimodality

/-- Each clause-copy penalty controls both incident defect counts. -/
theorem defect_edge_penalty {t u v : ℝ} (ht : 0 ≤ t) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (1 / 2 : ℝ) ^ (t * u * v) ≤ (1 / 2 : ℝ) ^ (t * (u + v) / 2) := by
  apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
  have lower : (u + v) / 2 ≤ u * v := by
    nlinarith only [hu, hv, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  nlinarith only [mul_le_mul_of_nonneg_left lower ht]

/-- A binomial weight of positive size with empty-to-nonempty ratio y.
The denominator is the sum of all positive-size weights. -/
noncomputable def defectCountMass (q : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  (q.choose k : ℝ) * y^k / ((1 + y)^q - 1)

theorem defectCountMass_nonneg {q k : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ defectCountMass q y k := by
  have denominator : 0 ≤ (1 + y)^q - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  unfold defectCountMass
  positivity

/-- The size-one term bounds the normalizer by q*y, and the elementary
binomial coefficient bound gives the factorial decay. -/
theorem defectCountMass_succ_le {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : 0 < y) (j : ℕ) :
    defectCountMass q y (j + 1) ≤ ((q : ℝ) * y)^j / ((j + 1).factorial : ℝ) := by
  have qy : 0 < (q : ℝ) * y := mul_pos (by exact_mod_cast hq) hy
  have lower : (q : ℝ) * y ≤ (1 + y)^q - 1 := by
    linarith only [one_add_mul_le_pow (n := q) (show -2 ≤ y by linarith)]
  have positive : 0 < (1 + y)^q - 1 := qy.trans_le lower
  have choose := (Nat.choose_le_pow_div (α := ℝ) (j + 1) q)
  have fac : 0 < ((j + 1).factorial : ℝ) := by positivity
  unfold defectCountMass
  calc
    _ ≤ ((q : ℝ) ^ (j + 1) / (j + 1).factorial) * y^(j + 1) /
        ((1 + y)^q - 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right choose (by positivity)) positive.le
    _ = (((q : ℝ) * y)^(j + 1) / (j + 1).factorial) / ((1 + y)^q - 1) := by
      rw [mul_pow]
      ring
    _ ≤ (((q : ℝ) * y)^(j + 1) / (j + 1).factorial) / ((q : ℝ) * y) :=
      div_le_div_of_nonneg_left (by positivity) qy lower
    _ = _ := by rw [pow_succ]; field_simp

/-- If q*y is at most 1/4, the tail above K has the bound (4/3) 4^(-K). -/
theorem defectCountMass_tail {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : 0 < y)
    (small : (q : ℝ) * y ≤ 1 / 4) (K : ℕ) :
    ∑ j ∈ Ico K q, defectCountMass q y (j + 1) ≤ (4 / 3) * (1 / 4 : ℝ)^K := by
  calc
    _ ≤ ∑ j ∈ Ico K q, (1 / 4 : ℝ)^j := by
      apply sum_le_sum
      intro j _
      have denom : (1 : ℝ) ≤ (j + 1).factorial := by
        exact_mod_cast Nat.factorial_pos (j + 1)
      have power : ((q : ℝ) * y)^j ≤ (1 / 4 : ℝ)^j :=
        pow_le_pow_left₀ (by positivity) small j
      exact (defectCountMass_succ_le hq hy j).trans ((div_le_self (by positivity) denom).trans power)
    _ ≤ (1 / 4 : ℝ)^K / (1 - 1 / 4) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by ring

/-- The first moment of the defect count is bounded by exp(q*y), which is
less than two in the parameter range used in the construction. -/
theorem defectCountMass_first_moment {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : 0 < y)
    (small : (q : ℝ) * y ≤ 1 / 4) :
    ∑ j ∈ range q, ((j : ℝ) + 1) * defectCountMass q y (j + 1) < 2 := by
  calc
    _ ≤ ∑ j ∈ range q, ((q : ℝ) * y)^j / (j.factorial : ℝ) := by
      apply sum_le_sum
      intro j _
      refine (mul_le_mul_of_nonneg_left (defectCountMass_succ_le hq hy j) (by positivity)).trans_eq ?_
      rw [Nat.factorial_succ]
      push_cast
      have pos : (j.factorial : ℝ) > 0 := by positivity
      field_simp
    _ ≤ Real.exp ((q : ℝ) * y) := Real.sum_le_exp_of_nonneg (by positivity) q
    _ ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr small
    _ ≤ (2 + 1 / 4) / (2 - 1 / 4) := Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)
    _ < _ := by norm_num

end DominationUnimodality
