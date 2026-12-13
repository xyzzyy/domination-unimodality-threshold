module

public import DominationUnimodality.SoftPhases
public import DominationUnimodality.BlockPhases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adding one bundle changes the normalized soft weight by at most one
small factor. This gives the quantitative first-crossing argument. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Relative weight of a specific pattern of empty bundles. -/
noncomputable def emptyPatternWeight (E : Finset (I × I)) (z : I → ℝ)
    (t : ℝ) (u : I → ℕ) : ℝ :=
  (∏ i, z i ^ u i) * (1/2 : ℝ)^(t * ∑ e ∈ E, (u e.1 : ℝ) * (u e.2 : ℝ))

omit [DecidableEq I] in
theorem emptyPatternWeight_nonneg (E : Finset (I × I)) (z : I → ℝ) (z0 : ∀ i, 0 ≤ z i)
    (t : ℝ) (u : I → ℕ) : 0 ≤ emptyPatternWeight E z t u := by
  unfold emptyPatternWeight
  apply mul_nonneg (prod_nonneg fun i _ => pow_nonneg (z0 i) _)
  exact Real.rpow_nonneg (by norm_num) _

/-- Each new empty bundle introduces a factor z at its block and can only
decrease the interaction factor. -/
theorem emptyPatternWeight_update_le (E : Finset (I × I)) (z : I → ℝ) (z0 : ∀ i, 0 ≤ z i)
    {t : ℝ} (t0 : 0 ≤ t) (u : I → ℕ) (j : I) :
    emptyPatternWeight E z t (Function.update u j (u j+1)) ≤ z j * emptyPatternWeight E z t u := by
  let v := Function.update u j (u j+1)
  have inc (i : I) : u i ≤ v i := by
    by_cases h : i = j
    · subst i
      simp [v]
    · simp [v, Function.update_of_ne h]
  have coarse : ∑ e ∈ E, (u e.1 : ℝ) * (u e.2 : ℝ) ≤ ∑ e ∈ E, (v e.1 : ℝ) * (v e.2 : ℝ) := by
    exact sum_le_sum fun e _ => mul_le_mul (by exact_mod_cast inc e.1) (by exact_mod_cast inc e.2)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have unchanged : ∏ i ∈ univ.erase j, z i ^ v i = ∏ i ∈ univ.erase j, z i ^ u i := by
    apply prod_congr rfl
    intro i hi
    rw [show v i = u i from Function.update_of_ne (mem_erase.mp hi).1 _ _]
  have factor : ∏ i, z i ^ v i = z j * ∏ i, z i ^ u i := by
    rw [← mul_prod_erase univ (fun i => z i ^ v i) (mem_univ j),
      ← mul_prod_erase univ (fun i => z i ^ u i) (mem_univ j), unchanged]
    simp only [v, Function.update_self, pow_succ]
    ring
  change emptyPatternWeight E z t v ≤ _
  unfold emptyPatternWeight
  rw [factor, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (z0 j)
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => pow_nonneg (z0 i) _)
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (mul_le_mul_of_nonneg_left coarse t0)

/-- Adding one new binary choice preserves all old contributions. Each
new contribution is bounded by the old total times the local multiplier. -/
theorem family_weight_after_adding {S : Type*} [Fintype S] (w extra : S → ℝ)
    (old new : S → Prop) [DecidablePred old] [DecidablePred new] {z : ℝ}
    (extra0 : ∀ s, 0 ≤ extra s) (extra_le : ∀ s, extra s ≤ z * w s) :
    let oldSum := ∑ s ∈ univ.filter old, w s
    let newSum := oldSum + ∑ s ∈ univ.filter new, extra s
    oldSum ≤ newSum ∧ newSum - oldSum ≤ z * ∑ s, w s := by
  have extraTotal : ∑ s ∈ univ.filter new, extra s ≤ z * ∑ s, w s := calc
    _ ≤ ∑ s, extra s := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s _ _ => extra0 s)
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun s _ => extra_le s
  dsimp only
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun s _ => extra0 s)
  · rwa [add_sub_cancel_left]

end DominationUnimodality
