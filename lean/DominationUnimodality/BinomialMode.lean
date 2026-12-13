module

public import DominationUnimodality.FixedSizes
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A lower bound for the probability of the target rank at its mean sampling rate. -/

@[expose] public section

open Finset

namespace DominationUnimodality

/-- Balance adjacent binomial masses by the numbers of possible insertions and deletions. -/
theorem binomialMass_adjacent (n : ℕ) (p : ℝ) {j : ℕ} (hj : j < n) :
    ((j : ℝ) + 1) * (1 - p) * binomialMass n p (j + 1) =
      ((n : ℝ) - j) * p * binomialMass n p j := by
  have balance := congrArg (Nat.cast : ℕ → ℝ) (rank_card_balance n j)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le] at balance
  unfold binomialMass
  rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ p, pow_succ (1 - p)]
  linear_combination (p^j * p * (1 - p)^(n - (j + 1)) * (1 - p)) * balance

/-- At rate k/n, rank k is a binomial mode. -/
theorem binomialMass_le_at_target (n : ℕ) {k j : ℕ} (hk : k < n) (hj : j ≤ n) :
    binomialMass n ((k : ℝ) / n) j ≤ binomialMass n ((k : ℝ) / n) k := by
  let p : ℝ := (k : ℝ) / n
  have npos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have nonneg : 0 ≤ p := by dsimp [p]; positivity
  have under : p < 1 := (div_lt_one npos).mpr (by exact_mod_cast hk)
  have ph : p * (n : ℝ) = k := by dsimp [p]; field_simp
  have cmp (i : ℕ) : ((n : ℝ) - i) * p - ((i : ℝ) + 1) * (1 - p) =
      (k : ℝ) - i - 1 + p := by
    linear_combination ph
  have before (i : ℕ) (hi : i < k) : binomialMass n p i ≤ binomialMass n p (i + 1) := by
    have factorPos : 0 < ((i : ℝ) + 1) * (1 - p) := by positivity
    apply (mul_le_mul_iff_of_pos_left factorPos).mp
    rw [binomialMass_adjacent n p (hi.trans hk)]
    have ineq : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right (by linarith only [cmp i, ineq, nonneg])
      (binomialMass_nonneg nonneg under.le)
  have after (i : ℕ) (hi : k ≤ i) (hin : i < n) :
      binomialMass n p (i + 1) ≤ binomialMass n p i := by
    have factorPos : 0 < ((i : ℝ) + 1) * (1 - p) := by positivity
    apply (mul_le_mul_iff_of_pos_left factorPos).mp
    rw [binomialMass_adjacent n p hin]
    have ineq : (k : ℝ) ≤ i := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right (by linarith only [cmp i, ineq, under.le])
      (binomialMass_nonneg nonneg under.le)
  obtain h | h := le_total j k
  · have rise (r : ℕ) (lo : j ≤ r) (hi : r ≤ k) :
        binomialMass n p j ≤ binomialMass n p r := by
      induction r, lo using Nat.le_induction with
      | base => rfl
      | succ r _ ih => exact (ih (by omega)).trans (before r (by omega))
    exact rise k h le_rfl
  · induction j, h using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact (after j h (by omega)).trans (ih (by omega))

/-- A window of radius ceil(sqrt n) contains at least 3/4 of the binomial
mass at rate k/n. Its number of ranks bounds the probability at the mode. -/
theorem binomialMass_target_lower (n : ℕ) {k : ℕ} (hk : k < n) :
    (3 / 4) / (2 * (⌈Real.sqrt n⌉₊ : ℕ) + 1 : ℝ) ≤
      binomialMass n ((k : ℝ) / n) k := by
  let p : ℝ := (k : ℝ) / n
  let radius := ⌈Real.sqrt n⌉₊
  let good (j : ℕ) := k - radius ≤ j ∧ j ≤ k + radius
  let window := (range (n + 1)).filter good
  have npos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp' : p ≤ 1 := (div_le_one npos).mpr (by exact_mod_cast hk.le)
  have center : (n : ℝ) * p = k := by dsimp [p]; field_simp
  have hrad : Real.sqrt n ≤ (radius : ℝ) := Nat.le_ceil _
  have mass : 3 / 4 ≤ ∑ j ∈ window, binomialMass n p j := by
    apply three_quarters_le_binomialMass_window n hp hp' (Real.sqrt_pos.2 npos)
      (Real.sq_sqrt npos.le).ge good
    intro j _ outside
    rw [center]
    have separated : j < k - radius ∨ k + radius < j := by
      simpa only [good, not_and_or, not_le] using outside
    obtain low | high := separated
    · have step : (j : ℝ) + (radius : ℝ) ≤ k := by exact_mod_cast (show j + radius ≤ k by omega)
      exact hrad.trans (by rw [abs_of_nonpos (by linarith)]; linarith)
    · have step : (k : ℝ) + (radius : ℝ) ≤ j := by exact_mod_cast (show k + radius ≤ j by omega)
      exact hrad.trans (by rw [abs_of_nonneg (by linarith)]; linarith)
  have windowBound : window.card ≤ 2 * radius + 1 := by
    have contain : window ⊆ Icc (k - radius) (k + radius) :=
      fun _ h => mem_Icc.mpr (mem_filter.mp h).2
    apply (card_le_card contain).trans
    rw [Nat.card_Icc]
    omega
  change (3 / 4) / (2 * (radius : ℝ) + 1) ≤ binomialMass n p k
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ j ∈ window, binomialMass n p j := mass
    _ ≤ ∑ _j ∈ window, binomialMass n p k := by
      apply sum_le_sum
      intro j hj
      exact binomialMass_le_at_target n hk
        (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      have cardBound : (window.card : ℝ) ≤ 2 * (radius : ℝ) + 1 := by exact_mod_cast windowBound
      exact mul_le_mul_of_nonneg_left cardBound (binomialMass_nonneg hp hp')

end DominationUnimodality
