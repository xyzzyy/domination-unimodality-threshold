module

public import DominationUnimodality.FixedSizes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The conditional moments of bundle sizes used in the lower bound and the
finite certificates. -/

@[expose] public section

open Finset

namespace DominationUnimodality

/-- The chance that at least one vertex of a width-s bundle is selected. -/
noncomputable def bundleHitMass (s : ℕ) : ℝ := 1 - (1 / 2 : ℝ)^s

private theorem bundleHitMass_pos {s : ℕ} (hs : 0 < s) :
    0 < bundleHitMass s := by
  apply sub_pos.mpr
  exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hs)

/-- Sum an observable over nonempty subsets, with the conditional weights. -/
noncomputable def nonemptyBundleMean (s : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ k ∈ (range (s + 1)).erase 0, binomialMass s (1 / 2) k * f k) / bundleHitMass s

private theorem sum_nonempty_eq_total (s : ℕ) (f : ℕ → ℝ) (zero : f 0 = 0) :
    ∑ k ∈ (range (s + 1)).erase 0, binomialMass s (1 / 2) k * f k =
      ∑ k ∈ range (s + 1), binomialMass s (1 / 2) k * f k := by
  rw [sum_erase_eq_sub (mem_range.mpr (Nat.succ_pos s)), zero, mul_zero, sub_zero]

theorem nonemptyBundleMean_one {s : ℕ} (hs : 0 < s) :
    nonemptyBundleMean s (fun _ => 1) = 1 := by
  unfold nonemptyBundleMean
  simp only [mul_one]
  rw [sum_erase_eq_sub (mem_range.mpr (Nat.succ_pos s)), sum_binomialMass]
  have zero : binomialMass s (1 / 2) 0 = (1 / 2 : ℝ)^s := by
    unfold binomialMass
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    simp
  rw [zero, ← bundleHitMass]
  exact div_self (bundleHitMass_pos hs).ne'

/-- The mean size of a uniform nonempty subset of a width-s bundle. -/
theorem nonemptyBundleMean_size (s : ℕ) :
    nonemptyBundleMean s (fun k => k) = (s : ℝ) / (2 * bundleHitMass s) := by
  unfold nonemptyBundleMean
  rw [sum_nonempty_eq_total s _ Nat.cast_zero, sum_binomialMass_mul_rank]
  ring

/-- The second raw moment of the size of a uniform nonempty subset. -/
theorem nonemptyBundleMean_size_sq (s : ℕ) :
    nonemptyBundleMean s (fun k => (k : ℝ)^2) = ((s : ℝ)^2 + s) / (4 * bundleHitMass s) := by
  unfold nonemptyBundleMean
  rw [sum_nonempty_eq_total s _ (by simp)]
  have expand : ∑ k ∈ range (s + 1), binomialMass s (1 / 2) k * (k : ℝ)^2 =
      ∑ k ∈ range (s + 1), binomialMass s (1 / 2) k * (k : ℝ) * ((k : ℝ) - 1) +
        ∑ k ∈ range (s + 1), binomialMass s (1 / 2) k * (k : ℝ) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [expand, sum_binomialMass_mul_rank_mul_pred, sum_binomialMass_mul_rank]
  ring

/-- Conditioning a fair bundle to be nonempty keeps its variance at most s/4. -/
theorem nonemptyBundle_variance_le {s : ℕ} (hs : 0 < s) :
    nonemptyBundleMean s (fun k => (k : ℝ)^2) -
      (nonemptyBundleMean s (fun k => k))^2 ≤ (s : ℝ)/4 := by
  rw [nonemptyBundleMean_size_sq, nonemptyBundleMean_size]
  have pos := bundleHitMass_pos hs
  let r : ℝ := (1 / 2 : ℝ)^s
  have hr : 0 ≤ r := by positivity
  have width : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have algebra :
      ((s : ℝ)^2 + s) / (4 * bundleHitMass s) - ((s : ℝ) / (2 * bundleHitMass s))^2 =
        (s : ℝ)/4 + (s * r * (1 - r - s)) / (4 * bundleHitMass s ^ 2) := by
    have hmass : bundleHitMass s = 1 - r := rfl
    field_simp
    rw [hmass]
    ring
  rw [algebra]
  have sign : 1 - r - (s : ℝ) ≤ 0 := by linarith
  apply add_le_of_nonpos_right
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) sign)
    (by positivity)

/-- Recover the good/bad mean separation from the unconditional mean and
the good-family mean. Here beta is the probability that every bundle is hit. -/
theorem bundle_good_bad_mean_gap {s q r beta good bad : ℝ}
    (hr' : r < 1) (hb' : beta < 1)
    (mean : beta * good + (1 - beta) * bad = s*q/2)
    (goodMean : good = s*q/(2*(1-r))) :
    good - bad = s*q*r/(2*(1-r)*(1-beta)) := by
  have den1 := sub_pos.mpr hr'
  have den2 := sub_pos.mpr hb'
  have good' := (eq_div_iff (by positivity : 2 * (1-r) ≠ 0)).mp goodMean
  apply (eq_div_iff (by positivity : 2*(1-r)*(1-beta) ≠ 0)).mpr
  linear_combination good' - 2*(1-r)*mean

end DominationUnimodality
