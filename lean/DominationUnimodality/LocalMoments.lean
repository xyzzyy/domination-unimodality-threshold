module

public import DominationUnimodality.BundleLaws
public import DominationUnimodality.BundleMoments
public import DominationUnimodality.ConditionalCounts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite centered moment bounds used by the local limit estimates in
`REPORT.md` and `local_bounds.py`: a centered variable of range length `w`
has variance at most `w^2/4`, its third absolute moment divided by `6` is at
most `w` times the variance divided by `6`, and the squared variance divided
by `8` is at most `w^2` times the variance divided by `32`. The centered fair
Bernoulli variable and the nonempty bundle variance appear as exact special
cases. -/

@[expose] public section

open Finset

namespace DominationUnimodality.LocalLimit

variable {Ω : Type*} [Fintype Ω] {p X : Ω → ℝ} {lo w : ℝ}

/-- The centered second moment is nonnegative. -/
theorem centered_secondMoment_nonneg (hp : ∀ a, 0 ≤ p a) :
    0 ≤ ∑ a, p a * (X a) ^ 2 :=
  sum_nonneg fun a _ => mul_nonneg (hp a) (sq_nonneg _)

/-- A centered variable on an interval of length `w` has variance at most
`w^2/4`. -/
theorem centered_variance_le (hp : ∀ a, 0 ≤ p a) (hpsum : ∑ a, p a = 1)
    (hmean : ∑ a, p a * X a = 0)
    (hlo : ∀ a, lo ≤ X a) (hhi : ∀ a, X a ≤ lo + w) :
    ∑ a, p a * (X a) ^ 2 ≤ w ^ 2 / 4 := by
  have pointwise : ∀ a, p a * (X a) ^ 2 ≤ p a * ((2 * lo + w) * X a - lo * (lo + w)) := by
    intro a
    have hprod : 0 ≤ (X a - lo) * ((lo + w) - X a) :=
      mul_nonneg (sub_nonneg.mpr (hlo a)) (sub_nonneg.mpr (hhi a))
    have hexp : (X a - lo) * ((lo + w) - X a)
        = - (X a) ^ 2 + (2 * lo + w) * X a - lo * (lo + w) := by ring
    have hle : (X a) ^ 2 ≤ (2 * lo + w) * X a - lo * (lo + w) := by
      rw [hexp] at hprod
      linarith
    exact mul_le_mul_of_nonneg_left hle (hp a)
  have hsum : ∑ a, p a * (X a) ^ 2
      ≤ ∑ a, p a * ((2 * lo + w) * X a - lo * (lo + w)) :=
    sum_le_sum fun a _ => pointwise a
  have hsum_eq : ∑ a, p a * ((2 * lo + w) * X a - lo * (lo + w)) = -lo * (lo + w) := by
    have hterm : ∀ a, p a * ((2 * lo + w) * X a - lo * (lo + w))
        = (2 * lo + w) * (p a * X a) - (lo * (lo + w)) * p a := fun a => by ring
    rw [sum_congr rfl (fun a _ => hterm a), sum_sub_distrib, ← mul_sum, ← mul_sum,
      hmean, hpsum]
    ring
  rw [hsum_eq] at hsum
  have hquad : -lo * (lo + w) ≤ w ^ 2 / 4 := by
    have hexp : w ^ 2 / 4 - (-lo * (lo + w)) = (lo + w / 2) ^ 2 := by ring
    have hnn : 0 ≤ (lo + w / 2) ^ 2 := sq_nonneg _
    linarith
  linarith

/-- The third absolute moment divided by `6` is at most `w` times the
variance divided by `6`. -/
theorem centered_thirdMoment_div_six_le (hp : ∀ a, 0 ≤ p a) (hpsum : ∑ a, p a = 1)
    (hmean : ∑ a, p a * X a = 0)
    (hlo : ∀ a, lo ≤ X a) (hhi : ∀ a, X a ≤ lo + w) :
    (∑ a, p a * |X a| ^ 3) / 6 ≤ w * (∑ a, p a * (X a) ^ 2) / 6 := by
  have h_lo : lo ≤ 0 := by
    have hle : ∑ a, p a * lo ≤ ∑ a, p a * X a :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hlo a) (hp a)
    have heq : ∑ a, p a * lo = lo := by
      rw [← sum_mul, hpsum, one_mul]
    linarith
  have h_hi : 0 ≤ lo + w := by
    have hle : ∑ a, p a * X a ≤ ∑ a, p a * (lo + w) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hhi a) (hp a)
    have heq : ∑ a, p a * (lo + w) = lo + w := by
      rw [← sum_mul, hpsum, one_mul]
    linarith
  have habs : ∀ a, |X a| ≤ w := by
    intro a
    rw [abs_le]
    constructor <;> linarith [hlo a, hhi a]
  have hcube : ∀ a, |X a| ^ 3 ≤ w * (X a) ^ 2 := by
    intro a
    have hexp : |X a| ^ 3 = |X a| * (X a) ^ 2 := by
      calc |X a| ^ 3 = |X a| * |X a| ^ 2 := by ring
        _ = |X a| * (X a) ^ 2 := by rw [sq_abs]
    rw [hexp]
    exact mul_le_mul_of_nonneg_right (habs a) (sq_nonneg _)
  have hsum : ∑ a, p a * |X a| ^ 3 ≤ w * ∑ a, p a * (X a) ^ 2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a _
    have h1 : p a * |X a| ^ 3 ≤ p a * (w * (X a) ^ 2) :=
      mul_le_mul_of_nonneg_left (hcube a) (hp a)
    have h2 : p a * (w * (X a) ^ 2) = w * (p a * (X a) ^ 2) := by ring
    rw [h2] at h1
    exact h1
  linarith

/-- The squared variance divided by `8` is at most `w^2` times the variance
divided by `32`. -/
theorem centered_variance_sq_div_eight_le (hp : ∀ a, 0 ≤ p a) (hpsum : ∑ a, p a = 1)
    (hmean : ∑ a, p a * X a = 0)
    (hlo : ∀ a, lo ≤ X a) (hhi : ∀ a, X a ≤ lo + w) :
    (∑ a, p a * (X a) ^ 2) ^ 2 / 8 ≤ w ^ 2 * (∑ a, p a * (X a) ^ 2) / 32 := by
  set v := ∑ a, p a * (X a) ^ 2 with hv_def
  have hv0 : 0 ≤ v := centered_secondMoment_nonneg hp
  have hvle : v ≤ w ^ 2 / 4 := centered_variance_le hp hpsum hmean hlo hhi
  have h1 : v * (v / 8) ≤ v * (w ^ 2 / 32) := by
    apply mul_le_mul_of_nonneg_left _ hv0
    linarith
  have e1 : v ^ 2 / 8 = v * (v / 8) := by ring
  have e2 : w ^ 2 * v / 32 = v * (w ^ 2 / 32) := by ring
  rw [e1, e2]
  exact h1

/-- The weights of the centered fair Bernoulli variable on `Bool`. -/
noncomputable def fairCenteredWeight : Bool → ℝ := fun _ => 1 / 2

/-- The values `±1/2` of the centered fair Bernoulli variable on `Bool`. -/
noncomputable def fairCenteredValue : Bool → ℝ := fun b => if b then 1 / 2 else -1 / 2

/-- The fair Bernoulli weights are nonnegative. -/
theorem fairCenteredWeight_nonneg : ∀ b, 0 ≤ fairCenteredWeight b := by
  intro b
  simp only [fairCenteredWeight]
  norm_num

/-- The fair Bernoulli weights sum to one. -/
theorem fairCenteredWeight_sum : ∑ b, fairCenteredWeight b = 1 := by
  rw [Fintype.sum_bool]
  norm_num [fairCenteredWeight]

/-- The centered fair Bernoulli variable has mean zero. -/
theorem fairCentered_mean : ∑ b, fairCenteredWeight b * fairCenteredValue b = 0 := by
  rw [Fintype.sum_bool]
  norm_num [fairCenteredWeight, fairCenteredValue]

/-- The centered fair Bernoulli values lie in `[-1/2, 1/2]`. -/
theorem fairCenteredValue_bounds :
    ∀ b, -(1 / 2 : ℝ) ≤ fairCenteredValue b ∧ fairCenteredValue b ≤ 1 / 2 := by
  intro b
  cases b <;> simp [fairCenteredValue]
  norm_num

/-- The centered fair Bernoulli variable has variance `1/4`. -/
theorem fairCentered_variance :
    ∑ b, fairCenteredWeight b * (fairCenteredValue b) ^ 2 = 1 / 4 := by
  rw [Fintype.sum_bool]
  norm_num [fairCenteredWeight, fairCenteredValue]

/-- For the centered fair Bernoulli variable, the third absolute moment
divided by `6` equals the variance divided by `12`. -/
theorem fairCentered_thirdMoment_div_six :
    (∑ b, fairCenteredWeight b * |fairCenteredValue b| ^ 3) / 6
      = (∑ b, fairCenteredWeight b * (fairCenteredValue b) ^ 2) / 12 := by
  rw [Fintype.sum_bool, Fintype.sum_bool]
  norm_num [fairCenteredWeight, fairCenteredValue]

/-- For the centered fair Bernoulli variable, the third absolute moment
divided by `6` equals `1/48`. -/
theorem fairCentered_thirdMoment_div_six_eq_one_div_48 :
    (∑ b, fairCenteredWeight b * |fairCenteredValue b| ^ 3) / 6 = 1 / 48 := by
  rw [fairCentered_thirdMoment_div_six, fairCentered_variance]
  norm_num

/-- The exact variance of the size of a uniform nonempty subset of a bundle
of width `s`, in binomial moment form. -/
theorem nonemptyBundle_variance_eq {s : ℕ} (hs : 0 < s) :
    nonemptyBundleMean s (fun k => (k : ℝ) ^ 2)
        - (nonemptyBundleMean s (fun k => (k : ℝ))) ^ 2
      = (s : ℝ) / (4 * bundleHitMass s)
        - (s : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s / (4 * (bundleHitMass s) ^ 2) := by
  rw [nonemptyBundleMean_size_sq, nonemptyBundleMean_size]
  set r : ℝ := (1 / 2 : ℝ) ^ s with hr_def
  have hmass : bundleHitMass s = 1 - r := rfl
  have hrlt : r < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hs)
  have hpos : (0 : ℝ) < 1 - r := sub_pos.mpr hrlt
  have hne : (1 : ℝ) - r ≠ 0 := hpos.ne'
  rw [hmass]
  field_simp
  ring

/-- The exact variance of the size of a uniform nonempty subset of a bundle
of width `s`, in counting form. -/
theorem countVariance_nonemptyBundle_eq {s : ℕ} (hs : 0 < s) :
    let choices := (univ : Finset (Finset (Fin s))).filter Finset.Nonempty
    let size (t : Finset (Fin s)) := (t.card : ℝ)
    countSecondMoment choices size (countMean choices size)
      = (s : ℝ) / (4 * bundleHitMass s)
        - (s : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s / (4 * (bundleHitMass s) ^ 2) := by
  dsimp only
  let F := (univ : Finset (Finset (Fin s))).filter Finset.Nonempty
  let size (t : Finset (Fin s)) := (t.card : ℝ)
  have F0 : F.Nonempty :=
    ⟨{⟨0, hs⟩}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _⟩⟩
  have shift := countSecondMoment_shift F size 0 F0
  have raw : countSecondMoment F size 0
      = nonemptyBundleMean s (fun k => (k : ℝ) ^ 2) := by
    unfold countSecondMoment size
    simp only [sub_zero]
    exact countMean_nonemptyBundle s (fun k => (k : ℝ) ^ 2)
  have mean : countMean F size = nonemptyBundleMean s (fun k => (k : ℝ)) :=
    countMean_nonemptyBundle s _
  rw [raw, mean, sub_zero] at shift
  change countSecondMoment F size (countMean F size) = _
  rw [mean]
  have heq := nonemptyBundle_variance_eq hs
  linarith only [shift, heq]

/-- The variance of the size of a uniform nonempty subset of a bundle of
width `s` is at most `s/4`. -/
theorem countVariance_nonemptyBundle_le {s : ℕ} (hs : 0 < s) :
    let choices := (univ : Finset (Finset (Fin s))).filter Finset.Nonempty
    let size (t : Finset (Fin s)) := (t.card : ℝ)
    countSecondMoment choices size (countMean choices size) ≤ (s : ℝ) / 4 := by
  dsimp only
  exact DominationUnimodality.countVariance_nonemptyBundle hs

end DominationUnimodality.LocalLimit
