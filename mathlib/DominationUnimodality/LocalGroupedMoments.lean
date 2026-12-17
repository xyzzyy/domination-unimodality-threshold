module

public import DominationUnimodality.LocalMoments
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Aggregate moment bounds for a finite family of centered variables,
grouped over the nonfair indices. These are the aggregate `a` and `b`
bounds used by `density_bounds` in `local_bounds.py`: with `fair` the
distinguished fair indices, `groupVariance p X fair γ g` the total variance
`∑ i ∈ nonfair in group g, ∑ a, p i a * (X i a)^2` of the nonfair indices
in group `g`, and `w g` a bound on their range length, the third-moment
sum divided by `6` is at most `(fair.card/8 + ∑ g, V g * w g)/6`, and the
squared-variance sum divided by `8` is at most
`(fair.card/4 + ∑ g, V g * (w g)^2)/32`. The total variance is
`∑ i, ∑ a, p i a * (X i a)^2 = fair.card/4 + ∑ g, V g`. -/

@[expose] public section

open Finset

namespace DominationUnimodality.LocalLimit

variable {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- The total variance of the nonfair indices in one group: the sum, over
the indices outside `fair` with `γ i = g`, of the centered second moments
`∑ a, p i a * (X i a)^2`. -/
def groupVariance (p X : ∀ i, Ω i → ℝ) (fair : Finset ι) (γ : ι → Γ) (g : Γ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => i ∉ fair ∧ γ i = g), ∑ a, p i a * (X i a) ^ 2

omit [Fintype Γ] in
/-- A group variance is nonnegative. -/
theorem groupVariance_nonneg {p X : ∀ i, Ω i → ℝ} {fair : Finset ι} {γ : ι → Γ}
    (hp : ∀ i a, 0 ≤ p i a) (g : Γ) : 0 ≤ groupVariance p X fair γ g :=
  sum_nonneg fun i _ => centered_secondMoment_nonneg (p := p i) (X := X i) (hp i)

omit [Fintype ι] [DecidableEq ι] in
/-- A fair index, where every value has absolute value `1/2`, has second
moment `1/4`. -/
theorem fair_secondMoment_eq {p X : ∀ i, Ω i → ℝ} {fair : Finset ι}
    (hpsum : ∀ i, ∑ a, p i a = 1) (hfair : ∀ i ∈ fair, ∀ a, |X i a| = 1 / 2)
    {i : ι} (hi : i ∈ fair) : ∑ a, p i a * (X i a) ^ 2 = 1 / 4 := by
  have hsq : ∀ a, (X i a) ^ 2 = 1 / 4 := by
    intro a
    have h := hfair i hi a
    calc (X i a) ^ 2 = |X i a| ^ 2 := (sq_abs _).symm
      _ = (1 / 2 : ℝ) ^ 2 := by rw [h]
      _ = 1 / 4 := by norm_num
  calc ∑ a, p i a * (X i a) ^ 2 = ∑ a, p i a * (1 / 4 : ℝ) :=
        sum_congr rfl fun a _ => by rw [hsq a]
    _ = 1 / 4 := by rw [← Finset.sum_mul, hpsum i, one_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- A fair index, where every value has absolute value `1/2`, has third
absolute moment `1/8`. -/
theorem fair_thirdAbsMoment_eq {p X : ∀ i, Ω i → ℝ} {fair : Finset ι}
    (hpsum : ∀ i, ∑ a, p i a = 1) (hfair : ∀ i ∈ fair, ∀ a, |X i a| = 1 / 2)
    {i : ι} (hi : i ∈ fair) : ∑ a, p i a * |X i a| ^ 3 = 1 / 8 := by
  calc ∑ a, p i a * |X i a| ^ 3 = ∑ a, p i a * (1 / 8 : ℝ) :=
        sum_congr rfl fun a _ => by rw [hfair i hi a]; norm_num
    _ = 1 / 8 := by rw [← Finset.sum_mul, hpsum i, one_mul]

/-- Any explicit sum over the index type splits into the fair part and the
nonfair part. -/
theorem sum_eq_sum_fair_add_sum_nonfair {fair : Finset ι} (f : ι → ℝ) :
    ∑ i, f i = (∑ i ∈ fair, f i) + ∑ i ∈ univ.filter (fun i => i ∉ fair), f i := by
  have h := Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ fair) f
  have hmem : univ.filter (fun i => i ∈ fair) = fair := by
    ext i
    simp
  rw [hmem] at h
  exact h.symm

/-- A weighted sum over the nonfair indices regroups by group: the weight
`c (γ i)` is constant on each group, so it factors out of the group sum. -/
theorem sum_nonfair_weighted_eq_sum_group {fair : Finset ι} {γ : ι → Γ}
    (f : ι → ℝ) (c : Γ → ℝ) :
    ∑ i ∈ univ.filter (fun i => i ∉ fair), c (γ i) * f i
      = ∑ g, (∑ i ∈ univ.filter (fun i => i ∉ fair ∧ γ i = g), f i) * c g := by
  have hfiber : ∑ g, ∑ i ∈ (univ.filter (fun i => i ∉ fair)).filter (fun i => γ i = g),
        c (γ i) * f i
      = ∑ i ∈ univ.filter (fun i => i ∉ fair), c (γ i) * f i :=
    Finset.sum_fiberwise _ γ _
  rw [← hfiber]
  apply sum_congr rfl
  intro g _
  have hfilter : (univ.filter (fun i => i ∉ fair)).filter (fun i => γ i = g)
      = univ.filter (fun i => i ∉ fair ∧ γ i = g) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
  rw [hfilter, Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2.2]
  ring

/-- Total variance formula: the sum of the centered second moments is
`fair.card/4 + ∑ g, V g`, since each fair index contributes `1/4` and the
nonfair second moments partition into the group variances. -/
theorem total_variance_eq {p X : ∀ i, Ω i → ℝ} {fair : Finset ι} {γ : ι → Γ}
    (hpsum : ∀ i, ∑ a, p i a = 1) (hfair : ∀ i ∈ fair, ∀ a, |X i a| = 1 / 2) :
    ∑ i, ∑ a, p i a * (X i a) ^ 2
      = (fair.card : ℝ) / 4 + ∑ g, groupVariance p X fair γ g := by
  have hfair_sum : ∑ i ∈ fair, ∑ a, p i a * (X i a) ^ 2 = (fair.card : ℝ) / 4 := by
    calc ∑ i ∈ fair, ∑ a, p i a * (X i a) ^ 2
        = ∑ _i ∈ fair, (1 / 4 : ℝ) :=
          sum_congr rfl fun i hi => fair_secondMoment_eq hpsum hfair hi
      _ = (fair.card : ℝ) / 4 := by
          rw [sum_const, nsmul_eq_mul]; ring
  have hgroup : ∑ i ∈ univ.filter (fun i => i ∉ fair), ∑ a, p i a * (X i a) ^ 2
      = ∑ g, groupVariance p X fair γ g := by
    have h := sum_nonfair_weighted_eq_sum_group (fair := fair) (γ := γ)
      (fun i => ∑ a, p i a * (X i a) ^ 2) (fun _ => 1)
    simp only [one_mul, mul_one] at h
    exact h
  rw [sum_eq_sum_fair_add_sum_nonfair, hfair_sum, hgroup]

/-- The aggregate `a` bound: the sum of the third absolute moments divided
by `6` is at most `(fair.card/8 + ∑ g, V g * w g)/6`. Each fair index
contributes `1/8`, and each nonfair index contributes at most `w (γ i)`
times its variance. -/
theorem sum_thirdAbsMoment_div_six_le {p X : ∀ i, Ω i → ℝ} {fair : Finset ι}
    {γ : ι → Γ} {w : Γ → ℝ} {lo : ι → ℝ}
    (hp : ∀ i a, 0 ≤ p i a) (hpsum : ∀ i, ∑ a, p i a = 1)
    (hmean : ∀ i, ∑ a, p i a * X i a = 0)
    (hfair : ∀ i ∈ fair, ∀ a, |X i a| = 1 / 2)
    (hlo : ∀ i, i ∉ fair → ∀ a, lo i ≤ X i a)
    (hhi : ∀ i, i ∉ fair → ∀ a, X i a ≤ lo i + w (γ i)) :
    ∑ i, (∑ a, p i a * |X i a| ^ 3) / 6
      ≤ ((fair.card : ℝ) / 8 + ∑ g, groupVariance p X fair γ g * w g) / 6 := by
  have hfair_sum : ∑ i ∈ fair, (∑ a, p i a * |X i a| ^ 3) / 6
      = ((fair.card : ℝ) / 8) / 6 := by
    calc ∑ i ∈ fair, (∑ a, p i a * |X i a| ^ 3) / 6
        = ∑ _i ∈ fair, (1 / 8 : ℝ) / 6 :=
          sum_congr rfl fun i hi => by rw [fair_thirdAbsMoment_eq hpsum hfair hi]
      _ = ((fair.card : ℝ) / 8) / 6 := by
          rw [sum_const, nsmul_eq_mul]; ring
  have hnonfair_le :
      ∑ i ∈ univ.filter (fun i => i ∉ fair), (∑ a, p i a * |X i a| ^ 3) / 6
        ≤ ∑ i ∈ univ.filter (fun i => i ∉ fair),
          w (γ i) * (∑ a, p i a * (X i a) ^ 2) / 6 := by
    apply sum_le_sum
    intro i hi
    have hi' : i ∉ fair := (mem_filter.mp hi).2
    exact centered_thirdMoment_div_six_le (hp i) (hpsum i) (hmean i) (hlo i hi') (hhi i hi')
  have hgroup :
      ∑ i ∈ univ.filter (fun i => i ∉ fair), w (γ i) * (∑ a, p i a * (X i a) ^ 2) / 6
        = (∑ g, groupVariance p X fair γ g * w g) / 6 := by
    have hdiv : (∑ i ∈ univ.filter (fun i => i ∉ fair),
          w (γ i) * (∑ a, p i a * (X i a) ^ 2)) / 6
        = ∑ i ∈ univ.filter (fun i => i ∉ fair),
          w (γ i) * (∑ a, p i a * (X i a) ^ 2) / 6 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [← hdiv]
    exact congrArg (fun s : ℝ => s / 6)
      (sum_nonfair_weighted_eq_sum_group (fair := fair) (γ := γ)
        (fun i => ∑ a, p i a * (X i a) ^ 2) w)
  calc ∑ i, (∑ a, p i a * |X i a| ^ 3) / 6
      = (∑ i ∈ fair, (∑ a, p i a * |X i a| ^ 3) / 6)
        + ∑ i ∈ univ.filter (fun i => i ∉ fair), (∑ a, p i a * |X i a| ^ 3) / 6 :=
        sum_eq_sum_fair_add_sum_nonfair _
    _ = ((fair.card : ℝ) / 8) / 6
        + ∑ i ∈ univ.filter (fun i => i ∉ fair), (∑ a, p i a * |X i a| ^ 3) / 6 := by
        rw [hfair_sum]
    _ ≤ ((fair.card : ℝ) / 8) / 6 + (∑ g, groupVariance p X fair γ g * w g) / 6 := by
        rw [hgroup] at hnonfair_le
        exact add_le_add le_rfl hnonfair_le
    _ = ((fair.card : ℝ) / 8 + ∑ g, groupVariance p X fair γ g * w g) / 6 := by ring

/-- The aggregate `b` bound: the sum of the squared variances divided by
`8` is at most `(fair.card/4 + ∑ g, V g * (w g)^2)/32`. Each fair index
contributes `(1/4)^2`, and each nonfair index contributes at most
`(w (γ i))^2` times its variance. -/
theorem sum_variance_sq_div_eight_le {p X : ∀ i, Ω i → ℝ} {fair : Finset ι}
    {γ : ι → Γ} {w : Γ → ℝ} {lo : ι → ℝ}
    (hp : ∀ i a, 0 ≤ p i a) (hpsum : ∀ i, ∑ a, p i a = 1)
    (hmean : ∀ i, ∑ a, p i a * X i a = 0)
    (hfair : ∀ i ∈ fair, ∀ a, |X i a| = 1 / 2)
    (hlo : ∀ i, i ∉ fair → ∀ a, lo i ≤ X i a)
    (hhi : ∀ i, i ∉ fair → ∀ a, X i a ≤ lo i + w (γ i)) :
    ∑ i, (∑ a, p i a * (X i a) ^ 2) ^ 2 / 8
      ≤ ((fair.card : ℝ) / 4 + ∑ g, groupVariance p X fair γ g * (w g) ^ 2) / 32 := by
  have hfair_sum : ∑ i ∈ fair, (∑ a, p i a * (X i a) ^ 2) ^ 2 / 8
      = ((fair.card : ℝ) / 4) / 32 := by
    calc ∑ i ∈ fair, (∑ a, p i a * (X i a) ^ 2) ^ 2 / 8
        = ∑ _i ∈ fair, ((1 / 4 : ℝ) ^ 2) / 8 :=
          sum_congr rfl fun i hi => by rw [fair_secondMoment_eq hpsum hfair hi]
      _ = ((fair.card : ℝ) / 4) / 32 := by
          rw [sum_const, nsmul_eq_mul]; ring
  have hnonfair_le :
      ∑ i ∈ univ.filter (fun i => i ∉ fair), (∑ a, p i a * (X i a) ^ 2) ^ 2 / 8
        ≤ ∑ i ∈ univ.filter (fun i => i ∉ fair),
          (w (γ i)) ^ 2 * (∑ a, p i a * (X i a) ^ 2) / 32 := by
    apply sum_le_sum
    intro i hi
    have hi' : i ∉ fair := (mem_filter.mp hi).2
    exact centered_variance_sq_div_eight_le (hp i) (hpsum i) (hmean i) (hlo i hi') (hhi i hi')
  have hgroup :
      ∑ i ∈ univ.filter (fun i => i ∉ fair),
        (w (γ i)) ^ 2 * (∑ a, p i a * (X i a) ^ 2) / 32
        = (∑ g, groupVariance p X fair γ g * (w g) ^ 2) / 32 := by
    have hdiv : (∑ i ∈ univ.filter (fun i => i ∉ fair),
          (w (γ i)) ^ 2 * (∑ a, p i a * (X i a) ^ 2)) / 32
        = ∑ i ∈ univ.filter (fun i => i ∉ fair),
          (w (γ i)) ^ 2 * (∑ a, p i a * (X i a) ^ 2) / 32 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [← hdiv]
    exact congrArg (fun s : ℝ => s / 32)
      (sum_nonfair_weighted_eq_sum_group (fair := fair) (γ := γ)
        (fun i => ∑ a, p i a * (X i a) ^ 2) (fun g => (w g) ^ 2))
  calc ∑ i, (∑ a, p i a * (X i a) ^ 2) ^ 2 / 8
      = (∑ i ∈ fair, (∑ a, p i a * (X i a) ^ 2) ^ 2 / 8)
        + ∑ i ∈ univ.filter (fun i => i ∉ fair), (∑ a, p i a * (X i a) ^ 2) ^ 2 / 8 :=
        sum_eq_sum_fair_add_sum_nonfair _
    _ = ((fair.card : ℝ) / 4) / 32
        + ∑ i ∈ univ.filter (fun i => i ∉ fair), (∑ a, p i a * (X i a) ^ 2) ^ 2 / 8 := by
        rw [hfair_sum]
    _ ≤ ((fair.card : ℝ) / 4) / 32
        + (∑ g, groupVariance p X fair γ g * (w g) ^ 2) / 32 := by
        rw [hgroup] at hnonfair_le
        exact add_le_add le_rfl hnonfair_le
    _ = ((fair.card : ℝ) / 4 + ∑ g, groupVariance p X fair γ g * (w g) ^ 2) / 32 := by ring

end DominationUnimodality.LocalLimit
