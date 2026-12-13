module

public import DominationUnimodality.BundleMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite numerical estimates for the bundle widths and the rounding of block sizes. -/

@[expose] public section

namespace DominationUnimodality

/-- Negative logarithm of the probability that a fair bundle is hit. -/
noncomputable def bundleLogCost (s : ℕ) : ℝ := -Real.log (bundleHitMass s)

/-- The cost of requiring one nonempty bundle lies between its empty
probability and that probability divided by its hit probability. -/
theorem bundleLogCost_bounds {r : ℝ} (h : r < 1) :
    r ≤ -Real.log (1-r) ∧ -Real.log (1-r) ≤ r/(1-r) := by
  have pos : 0 < 1-r := by linarith
  constructor
  · linarith [Real.log_le_sub_one_of_pos pos]
  · have reciprocal := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
    rw [Real.log_inv] at reciprocal
    refine reciprocal.trans_eq ?_
    field_simp
    ring

/-- The mass of the all-hit status of a block. -/
theorem bundleGoodMass_eq_exp (s q : ℕ) (width : 0 < s) :
    bundleHitMass s ^ q = Real.exp (-(q : ℝ) * bundleLogCost s) := by
  have positive : 0 < bundleHitMass s := by
    unfold bundleHitMass
    exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) width.ne')
  rw [bundleLogCost, neg_mul_neg, Real.exp_nat_mul, Real.exp_log positive]

/-- The rounded block size lies within one bundle cost of its target. -/
theorem bundle_floor_rounding {P h : ℝ} (P0 : 0 ≤ P) (h0 : 0 < h) :
    P-h < (⌊P/h⌋₊ : ℝ) * h ∧ (⌊P/h⌋₊ : ℝ) * h ≤ P := by
  have upper := Nat.floor_le (div_nonneg P0 h0.le)
  have lower := Nat.lt_floor_add_one (P/h)
  exact ⟨by linarith [(div_lt_iff₀ h0).mp lower], (le_div_iff₀ h0).mp upper⟩

/-- Rounding up a target block size also changes its cost by less than one
bundle cost. -/
theorem bundle_ceil_rounding {P h : ℝ} (P0 : 0 ≤ P) (h0 : 0 < h) :
    P ≤ (⌈P/h⌉₊ : ℝ) * h ∧ (⌈P/h⌉₊ : ℝ) * h < P+h := by
  have upper := Nat.ceil_lt_add_one (div_nonneg P0 h0.le)
  have bound : (⌈P/h⌉₊ : ℝ) < (P+h) / h := by rwa [add_div, div_self h0.ne']
  exact ⟨(div_le_iff₀ h0).mp (Nat.le_ceil _), (lt_div_iff₀ h0).mp bound⟩

/-- Explicit numerical bounds on the good-bad mean difference per vertex
of bundle width, throughout the ordinary proof's range of block sizes. -/
theorem bundleMeanGap_perWidth {s q : ℕ} (large : 14 ≤ s)
    (targetLow : 1024 * Real.log 2 - 1/50 ≤ (q : ℝ) * bundleLogCost s)
    (targetHigh : (q : ℝ) * bundleLogCost s ≤ 1024 * Real.log 2 + 1/50) :
    let r : ℝ := (1/2 : ℝ)^s
    let β := bundleHitMass s ^ q
    350 ≤ (q : ℝ)*r / (2*(1-r)*(1-β)) ∧
      (q : ℝ)*r / (2*(1-r)*(1-β)) ≤ 360 := by
  let r : ℝ := (1/2 : ℝ)^s
  let β := bundleHitMass s ^ q
  let h := bundleLogCost s
  change 350 ≤ (q : ℝ)*r / (2*(1-r)*(1-β)) ∧
    (q : ℝ)*r / (2*(1-r)*(1-β)) ≤ 360
  have r0 : 0 ≤ r := by dsimp [r]; positivity
  have rSmall : r ≤ 1/10000 := calc
    _ ≤ (1/2 : ℝ)^14 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le large
      dsimp [r]
      rw [hd, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    _ ≤ _ := by norm_num
  have hit0 : 0 < 1-r := by linarith
  have hBounds : r ≤ h ∧ h ≤ r/(1-r) := bundleLogCost_bounds (by linarith)
  have qLow : 709 ≤ (q : ℝ)*h := by
    dsimp only [h]
    linarith only [targetLow, Real.log_two_gt_d9]
  have qHigh : (q : ℝ)*h ≤ 710 := by
    dsimp only [h]
    linarith only [targetHigh, Real.log_two_lt_d9]
  have betaExp : β = Real.exp (-(q : ℝ)*h) := bundleGoodMass_eq_exp s q (by omega)
  have beta0 : 0 ≤ β := by rw [betaExp]; positivity
  have betaSmall : β ≤ 1/710 := by
    rw [betaExp, neg_mul, Real.exp_neg, ← one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith only [qLow, Real.add_one_le_exp ((q : ℝ)*h)]
  have loss0 : 0 < 1-β := by linarith
  have numLow : (q : ℝ)*h * (1-r) ≤ (q : ℝ)*r := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hit0).mp hBounds.2) (Nat.cast_nonneg _)
  have numHigh : (q : ℝ)*r ≤ (q : ℝ)*h :=
    mul_le_mul_of_nonneg_left hBounds.1 (Nat.cast_nonneg _)
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ 709 * (1-r) := by
        have hn : 350 * (2 * (1-β)) ≤ 709 := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right hn hit0.le]
      _ ≤ (q : ℝ)*h*(1-r) := mul_le_mul_of_nonneg_right qLow hit0.le
      _ ≤ _ := numLow
  · apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ 710 := numHigh.trans qHigh
      _ ≤ _ := by
        have den : (1-1/10000 : ℝ)*(1-1/710) ≤ (1-r)*(1-β) := by
          apply mul_le_mul <;> linarith
        nlinarith only [den]

/-- One extra bundle changes the bad-to-good ratio by at most a factor
1+4r when the old ratio is at least one and the empty probability is r. -/
theorem bundleRatio_add_one {r β : ℝ} (r0 : 0 ≤ r) (rHalf : r ≤ 1/2)
    (β0 : 0 < β) (ratio : 1 ≤ β⁻¹ - 1) :
    β⁻¹ - 1 ≤ (β*(1-r))⁻¹ - 1 ∧
      (β*(1-r))⁻¹ - 1 ≤ (1+4*r)*(β⁻¹ - 1) := by
  have hit : 0 < 1-r := by linarith
  have diff : (β*(1-r))⁻¹ - 1 - (β⁻¹ - 1) = r/(1-r) * β⁻¹ := by
    field_simp
    ring
  have inv0 := inv_nonneg.mpr β0.le
  have slope : r/(1-r) ≤ 2*r := by
    apply (div_le_iff₀ hit).mpr
    nlinarith only [mul_nonneg r0 (show 0 ≤ 1-2*r by linarith)]
  have inv_le : β⁻¹ ≤ 2*(β⁻¹-1) := by linarith
  have low : 0 ≤ r/(1-r)*β⁻¹ := by positivity
  have high := (mul_le_mul_of_nonneg_right slope inv0).trans
    (mul_le_mul_of_nonneg_left inv_le (show 0 ≤ 2*r by positivity))
  exact ⟨by linarith, by nlinarith only [diff, high]⟩

/-- At the block costs used in the lower bound, the bad-to-good ratio is
between two fixed exponential bounds. -/
theorem bundleBadRatio_bounds {s q : ℕ} (width : 0 < s)
    (low : 1024 * Real.log 2 - 1/50 ≤ (q : ℝ) * bundleLogCost s)
    (high : (q : ℝ) * bundleLogCost s ≤ 1024 * Real.log 2 + 1/50) :
    Real.exp 709 ≤ (bundleHitMass s ^ q)⁻¹-1 ∧
      (bundleHitMass s ^ q)⁻¹-1 ≤ Real.exp 710 := by
  rw [bundleGoodMass_eq_exp s q width, neg_mul, Real.exp_neg, inv_inv]
  have qlo : 709+1/2 ≤ (q : ℝ) * bundleLogCost s := by linarith only [low, Real.log_two_gt_d9]
  have qhi : (q : ℝ) * bundleLogCost s ≤ 710 := by linarith only [high, Real.log_two_lt_d9]
  have i : Real.exp 709 + 1 ≤ Real.exp (709+1/2) := by
    rw [Real.exp_add]
    have large : (2 : ℝ) ≤ Real.exp 709 := by linarith only [Real.add_one_le_exp 709]
    have half : (3/2 : ℝ) ≤ Real.exp (1/2) := by linarith only [Real.add_one_le_exp (1/2)]
    nlinarith only [large, mul_le_mul_of_nonneg_left half (Real.exp_nonneg 709)]
  exact ⟨by linarith only [i.trans (Real.exp_le_exp.mpr qlo)],
    by linarith only [Real.exp_le_exp.mpr qhi]⟩

end DominationUnimodality
