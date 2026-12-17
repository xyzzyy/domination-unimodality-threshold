module

public import DominationUnimodality.LocalCharacteristic
public import DominationUnimodality.LocalComparison
public import DominationUnimodality.LocalMoments
public import DominationUnimodality.LocalProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Product characteristic-function bound for a sum of independent centered
finite variables, and its specialization to the centered characteristic
function of a lattice sum.

For independent variables with weights `p i` and centered values `X i`, a set
`fair` of indices with `|X i a| = 1/2` throughout, and `|t| ≤ π`, the product
characteristic function differs from the Gaussian `exp (-v t ^ 2 / 2)` by at
most `exp (-c t ^ 2) * (R |t| ^ 3 + T t ^ 4)`, where
`c = ((fair.card - 1 : ℕ) : ℝ) / 8`, `v` is the total variance, `R` is the
total third absolute moment divided by `6`, and `T` is the sum of squared
variances divided by `8`. The fair-factor formula is derived from
`|X i a| = 1/2`, normalization, and centering alone. -/

@[expose] public section

namespace DominationUnimodality.LocalLimit

/-- Fair characteristic formula: if `|X a| = 1/2` for every `a`, the weights
are normalized, and the variable is centered, then its characteristic
function at `t` is `(exp (i t / 2) + exp (-i t / 2)) / 2`. No further
assumption on the weights or values is used. -/
theorem fair_charFun_eq {Ω : Type*} [Fintype Ω] {p X : Ω → ℝ}
    (hpsum : ∑ a, p a = 1) (hmean : ∑ a, p a * X a = 0)
    (hfair : ∀ a, |X a| = 1 / 2) (t : ℝ) :
    (∑ a, (p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I))
      = (Complex.exp (↑t * Complex.I / 2) + Complex.exp (-↑t * Complex.I / 2)) / 2 := by
  set Eplus : ℂ := Complex.exp (↑t * Complex.I / 2) with hEp
  set Eminus : ℂ := Complex.exp (-↑t * Complex.I / 2) with hEm
  have hpoint : ∀ a, (p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I)
      = ((p a : ℂ) / 2) * (Eplus + Eminus)
        + ((p a * X a : ℝ) : ℂ) * (Eplus - Eminus) := by
    intro a
    have hX : X a = 1 / 2 ∨ X a = -(1 / 2) :=
      (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp (hfair a)
    rcases hX with h | h
    · have hexp : (((t * (1 / 2) : ℝ) : ℂ) * Complex.I) = ↑t * Complex.I / 2 := by
        push_cast
        ring
      rw [h, hexp, ← hEp]
      push_cast
      ring
    · have hexp : (((t * (-(1 / 2)) : ℝ) : ℂ) * Complex.I) = -↑t * Complex.I / 2 := by
        push_cast
        ring
      rw [h, hexp, ← hEm]
      push_cast
      ring
  have hfirst : (∑ a, ((p a : ℂ) / 2) * (Eplus + Eminus)) = (Eplus + Eminus) / 2 := by
    rw [← Finset.sum_mul, ← Finset.sum_div, ← Complex.ofReal_sum, hpsum]
    push_cast
    ring
  have hsecond : (∑ a, ((p a * X a : ℝ) : ℂ) * (Eplus - Eminus)) = 0 := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hmean]
    simp
  calc (∑ a, (p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I))
      = ∑ a, (((p a : ℂ) / 2) * (Eplus + Eminus)
          + ((p a * X a : ℝ) : ℂ) * (Eplus - Eminus)) :=
        Finset.sum_congr rfl fun a _ => hpoint a
    _ = (∑ a, ((p a : ℂ) / 2) * (Eplus + Eminus))
          + (∑ a, ((p a * X a : ℝ) : ℂ) * (Eplus - Eminus)) :=
        Finset.sum_add_distrib
    _ = (Eplus + Eminus) / 2 := by rw [hfirst, hsecond, add_zero]

/-- A fair factor has characteristic norm at most `exp (-t ^ 2 / 8)` for
`|t| ≤ π`, under the hypotheses of `fair_charFun_eq`. -/
theorem norm_fair_charFun_le_exp_neg {Ω : Type*} [Fintype Ω] {p X : Ω → ℝ}
    (hpsum : ∑ a, p a = 1) (hmean : ∑ a, p a * X a = 0)
    (hfair : ∀ a, |X a| = 1 / 2) {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖∑ a, (p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I)‖
      ≤ Real.exp (-t ^ 2 / 8) := by
  rw [fair_charFun_eq hpsum hmean hfair t]
  exact norm_centered_fair_le_exp_neg ht

/-- A fair variable with normalized weights has variance `1/4`. -/
private lemma fair_secondMoment_eq {Ω : Type*} [Fintype Ω] {p X : Ω → ℝ}
    (hpsum : ∑ a, p a = 1) (hfair : ∀ a, |X a| = 1 / 2) :
    ∑ a, p a * (X a) ^ 2 = 1 / 4 := by
  have hsq : ∀ a, (X a) ^ 2 = 1 / 4 := by
    intro a
    rw [← sq_abs (X a), hfair a]
    norm_num
  have hsum : (∑ a, p a * (X a) ^ 2) = ∑ a, p a * (1 / 4 : ℝ) :=
    Finset.sum_congr rfl fun a _ => by rw [hsq a]
  rw [hsum, ← Finset.sum_mul, hpsum]
  norm_num

/-- Product bound for independent centered finite variables: with
`c = ((fair.card - 1 : ℕ) : ℝ) / 8`, `v` the sum of the second moments,
`R` the sum of the third absolute moments divided by `6`, and `T` the sum
of the squares of the second moments divided by `8`, the product of the
characteristic functions differs from `exp (-v t ^ 2 / 2)` by at most
`exp (-c t ^ 2) * (R |t| ^ 3 + T t ^ 4)` when `|t| ≤ π`. -/
theorem norm_prod_charFun_sub_exp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] {p : ∀ i, Ω i → ℝ}
    {X : ∀ i, Ω i → ℝ} {fair : Finset ι} {t : ℝ}
    (hp : ∀ i a, 0 ≤ p i a) (hpsum : ∀ i, ∑ a, p i a = 1)
    (hmean : ∀ i, ∑ a, p i a * X i a = 0)
    (hfair : ∀ i ∈ fair, ∀ a, |X i a| = 1 / 2) (ht : |t| ≤ Real.pi) :
    ‖(∏ i, ∑ a, (p i a : ℂ) * Complex.exp (((t * X i a : ℝ) : ℂ) * Complex.I))
        - ((Real.exp (-(∑ i, ∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2) : ℝ) : ℂ)‖
      ≤ Real.exp (-(((fair.card - 1 : ℕ) : ℝ) / 8) * t ^ 2)
        * ((((∑ i, ∑ a, p i a * |X i a| ^ 3) / 6) * |t| ^ 3)
          + (((∑ i, (∑ a, p i a * (X i a) ^ 2) ^ 2) / 8) * t ^ 4)) := by
  have hz1 : ∀ i, ‖∑ a, (p i a : ℂ)
      * Complex.exp (((t * X i a : ℝ) : ℂ) * Complex.I)‖ ≤ 1 :=
    fun i => norm_charFun_le_one (hp i) (hpsum i) t
  have hy1 : ∀ i, ‖((Real.exp (-(∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2) : ℝ) : ℂ)‖
      ≤ 1 := by
    intro i
    have hv : 0 ≤ ∑ a, p i a * (X i a) ^ 2 := centered_secondMoment_nonneg (hp i)
    have harg : (-(∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2) ≤ 0 := by
      have h1 : (0 : ℝ) ≤ (∑ a, p i a * (X i a) ^ 2) * t ^ 2 :=
        mul_nonneg hv (sq_nonneg t)
      have h2 : (-(∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2)
          = -(((∑ a, p i a * (X i a) ^ 2) * t ^ 2) / 2) := by ring
      rw [h2]
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2)
        ≤ Real.exp 0 := Real.exp_le_exp.mpr harg
      _ = 1 := Real.exp_zero
  have hzf : ∀ i ∈ fair, ‖∑ a, (p i a : ℂ)
      * Complex.exp (((t * X i a : ℝ) : ℂ) * Complex.I)‖
      ≤ Real.exp (-t ^ 2 / 8) :=
    fun i hi => norm_fair_charFun_le_exp_neg (hpsum i) (hmean i) (hfair i hi) ht
  have hyf : ∀ i ∈ fair,
      ‖((Real.exp (-(∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2) : ℝ) : ℂ)‖
        ≤ Real.exp (-t ^ 2 / 8) := by
    intro i hi
    have hv : (∑ a, p i a * (X i a) ^ 2) = 1 / 4 :=
      fair_secondMoment_eq (hpsum i) (hfair i hi)
    have hexpEq : Real.exp (-(∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2)
        = Real.exp (-t ^ 2 / 8) := by
      rw [hv]
      congr 1
      ring
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hexpEq]
  have hdiff : ∀ i, ‖(∑ a, (p i a : ℂ)
        * Complex.exp (((t * X i a : ℝ) : ℂ) * Complex.I))
        - ((Real.exp (-(∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2) : ℝ) : ℂ)‖
      ≤ (((∑ a, p i a * |X i a| ^ 3) / 6) * |t| ^ 3
        + (((∑ a, p i a * (X i a) ^ 2) ^ 2) / 8) * t ^ 4) :=
    fun i => norm_charFun_sub_exp_le (hp i) (hpsum i) (hmean i) t
  have hgauss : (∏ i, ((Real.exp (-(∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2) : ℝ) : ℂ))
      = ((Real.exp (-(∑ i, ∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2) : ℝ) : ℂ) := by
    have hargsum : (∑ i, (-(∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2))
        = (-(∑ i, ∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2) := by
      rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [← Complex.ofReal_prod, ← Real.exp_sum, hargsum]
  have hsum_e : (∑ i, ((((∑ a, p i a * |X i a| ^ 3) / 6) * |t| ^ 3)
        + (((∑ a, p i a * (X i a) ^ 2) ^ 2) / 8) * t ^ 4))
      = (((∑ i, ∑ a, p i a * |X i a| ^ 3) / 6) * |t| ^ 3)
        + (((∑ i, (∑ a, p i a * (X i a) ^ 2) ^ 2) / 8) * t ^ 4) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_mul, ← Finset.sum_div]
    · rw [← Finset.sum_mul, ← Finset.sum_div]
  calc ‖(∏ i, ∑ a, (p i a : ℂ) * Complex.exp (((t * X i a : ℝ) : ℂ) * Complex.I))
        - ((Real.exp (-(∑ i, ∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2) : ℝ) : ℂ)‖
      = ‖(∏ i, ∑ a, (p i a : ℂ) * Complex.exp (((t * X i a : ℝ) : ℂ) * Complex.I))
        - (∏ i, ((Real.exp (-(∑ a, p i a * (X i a) ^ 2) * t ^ 2 / 2) : ℝ) : ℂ))‖ := by
        rw [hgauss]
    _ ≤ Real.exp (-(((fair.card - 1 : ℕ) : ℝ) / 8) * t ^ 2)
        * (∑ i, ((((∑ a, p i a * |X i a| ^ 3) / 6) * |t| ^ 3)
          + (((∑ a, p i a * (X i a) ^ 2) ^ 2) / 8) * t ^ 4)) :=
        norm_prod_sub_prod_le_exp_mul_sum hz1 hy1 hzf hyf hdiff
    _ = Real.exp (-(((fair.card - 1 : ℕ) : ℝ) / 8) * t ^ 2)
        * ((((∑ i, ∑ a, p i a * |X i a| ^ 3) / 6) * |t| ^ 3)
          + (((∑ i, (∑ a, p i a * (X i a) ^ 2) ^ 2) / 8) * t ^ 4)) := by
        rw [hsum_e]

/-- Specialization to centered characteristic functions of integer variables:
the centered CF of the lattice sum under the product weight differs from
`exp (-v t ^ 2 / 2)` by at most `exp (-c t ^ 2) * (R |t| ^ 3 + T t ^ 4)`,
with `v`, `R`, and `T` formed from the centered moments
`(Y i a : ℝ) - μ i`. -/
theorem norm_centeredCF_product_sub_exp_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    {p : ∀ i, Ω i → ℝ} {Y : ∀ i, Ω i → ℤ} {μ : ι → ℝ}
    {fair : Finset ι} {t : ℝ}
    (hp : ∀ i a, 0 ≤ p i a) (hpsum : ∀ i, ∑ a, p i a = 1)
    (hmean : ∀ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) = 0)
    (hfair : ∀ i ∈ fair, ∀ a, |(Y i a : ℝ) - μ i| = 1 / 2)
    (ht : |t| ≤ Real.pi) :
    ‖centeredCF (productWeight p) (latticeSum Y) (∑ i, μ i) t
        - ((Real.exp (-(∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2)
            * t ^ 2 / 2) : ℝ) : ℂ)‖
      ≤ Real.exp (-(((fair.card - 1 : ℕ) : ℝ) / 8) * t ^ 2)
        * ((((∑ i, ∑ a, p i a * |(Y i a : ℝ) - μ i| ^ 3) / 6) * |t| ^ 3)
          + (((∑ i, (∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2) ^ 2) / 8)
            * t ^ 4)) := by
  rw [centeredCF_product p Y μ t]
  exact norm_prod_charFun_sub_exp_le hp hpsum hmean hfair ht

end DominationUnimodality.LocalLimit
