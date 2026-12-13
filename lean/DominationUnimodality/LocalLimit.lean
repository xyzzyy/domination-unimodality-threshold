module

public import DominationUnimodality.LocalSum
public import DominationUnimodality.LocalGroupedMoments
public import DominationUnimodality.LocalComparison
public import DominationUnimodality.LocalInversion
public import DominationUnimodality.LocalGaussian
public import DominationUnimodality.LocalRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! End-to-end local limit estimate of `preprint.typ` lines 679-709, with the
final grouped interval of `density_bounds` in `local_bounds.py`.

Only primitive hypotheses are used: independent integer variables `Y i` on
finite types with normalized nonnegative product weights `p i`, means `μ i`,
centered variables `(Y i a : ℝ) - μ i`, at least nine fair indices with
`|(Y i a : ℝ) - μ i| = 1 / 2`, and the nonfair group widths of
`LocalGroupedMoments`. Variance positivity, `c ≥ 1`, and
`0 < scaledSigma v` are deduced. The product bound
`norm_centeredCF_product_sub_exp_le`, the grouped moment bounds,
`compare_integrals_centeredCF_gaussian`, Fourier inversion, the Gaussian
integral bounds, and `density_interval_scaledSigma` give first the error
bound for `√(2π)` times the point mass and then the rounded interval. -/

@[expose] public section

namespace DominationUnimodality.LocalLimit

/-- With at least nine fair indices, the total variance is at least `9 / 4`:
the fair indices each contribute `1 / 4` and all terms are nonnegative. -/
private lemma totalVariance_ge_of_fair_card_ge {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    {p : ∀ i, Ω i → ℝ} {Y : ∀ i, Ω i → ℤ} {μ : ι → ℝ} {fair : Finset ι}
    (hp : ∀ i a, 0 ≤ p i a) (hpsum : ∀ i, ∑ a, p i a = 1)
    (hfair_card : 9 ≤ fair.card)
    (hfair : ∀ i ∈ fair, ∀ a, |(Y i a : ℝ) - μ i| = 1 / 2) :
    (9 : ℝ) / 4 ≤ ∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2 := by
  have hfair_sum : ∑ i ∈ fair, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2
      = (fair.card : ℝ) / 4 := by
    calc ∑ i ∈ fair, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2
        = ∑ _i ∈ fair, (1 / 4 : ℝ) :=
          Finset.sum_congr rfl fun i hi =>
            fair_secondMoment_eq (X := fun i a => ((Y i a : ℝ) - μ i))
              hpsum hfair hi
      _ = (fair.card : ℝ) / 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hle : ∑ i ∈ fair, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2
      ≤ ∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ fair)
      fun i _ _ => centered_secondMoment_nonneg (hp i)
  rw [hfair_sum] at hle
  have hcard : (9 : ℝ) ≤ (fair.card : ℝ) := by exact_mod_cast hfair_card
  linarith

/-- If the variance is at least `1`, then `scaledSigma v` is positive. -/
private lemma scaledSigma_pos_of_one_le_variance {v : ℝ} (hv : 1 ≤ v) :
    0 < scaledSigma v := by
  apply scaledSigma_pos_of_one_le
  have h1 : (1 : ℝ) ≤ Real.sqrt v := Real.one_le_sqrt.mpr hv
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 48 := by norm_num
  calc (1 : ℝ) = 1 * 1 := by norm_num
    _ ≤ Real.sqrt v * (2 : ℝ) ^ 48 :=
        mul_le_mul h1 h2 zero_le_one (Real.sqrt_nonneg v)

/-- Error bound: `√(2π)` times the point mass of the lattice sum at `k`
differs from `exp (-z) / √v`, with `z = (k - ∑ i, μ i) ^ 2 / (2 v)`, by at
most `a / (2 c ^ 2) + 3 b / (4 c ^ 2 ⌊√c⌋₊) + 1 / (3 v (1 + 9 v / 2))`,
where `c = ((fair.card - 1 : ℕ) : ℝ) / 8`, `v` is the total variance, and
`a`, `b` are the grouped bounds of `LocalGroupedMoments`. -/
theorem abs_sqrt_two_pi_mul_pointMass_sub_gaussian_le {ι Γ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    {p : ∀ i, Ω i → ℝ} {Y : ∀ i, Ω i → ℤ} {μ : ι → ℝ}
    {fair : Finset ι} {γ : ι → Γ} {w : Γ → ℝ} {lo : ι → ℝ}
    (hp : ∀ i a, 0 ≤ p i a) (hpsum : ∀ i, ∑ a, p i a = 1)
    (hmean : ∀ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) = 0)
    (hfair_card : 9 ≤ fair.card)
    (hfair : ∀ i ∈ fair, ∀ a, |(Y i a : ℝ) - μ i| = 1 / 2)
    (hlo : ∀ i, i ∉ fair → ∀ a, lo i ≤ (Y i a : ℝ) - μ i)
    (hhi : ∀ i, i ∉ fair → ∀ a, (Y i a : ℝ) - μ i ≤ lo i + w (γ i))
    (k : ℤ) :
    |Real.sqrt (2 * Real.pi)
        * (∑ a, if latticeSum Y a = k then productWeight p a else 0)
      - Real.exp (-((((∑ i, μ i) - (k : ℝ)) ^ 2
          / (2 * (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2)))))
        / Real.sqrt (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2)|
      ≤ (((fair.card : ℝ) / 8
            + ∑ g, groupVariance p (fun i a => ((Y i a : ℝ) - μ i)) fair γ g
              * w g) / 6)
          / (2 * (((fair.card - 1 : ℕ) : ℝ) / 8) ^ 2)
        + 3 * (((fair.card : ℝ) / 4
            + ∑ g, groupVariance p (fun i a => ((Y i a : ℝ) - μ i)) fair γ g
              * (w g) ^ 2) / 32)
          / (4 * (((fair.card - 1 : ℕ) : ℝ) / 8) ^ 2
            * (⌊Real.sqrt (((fair.card - 1 : ℕ) : ℝ) / 8)⌋₊ : ℝ))
        + 1 / (3 * (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2)
            * (1 + 9 * (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2) / 2)) := by
  set v := ∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2 with hv_def
  set c := ((fair.card - 1 : ℕ) : ℝ) / 8 with hc_def
  set R := (∑ i, ∑ a, p i a * |(Y i a : ℝ) - μ i| ^ 3) / 6 with hR_def
  set T := (∑ i, (∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2) ^ 2) / 8 with hT_def
  set a := ((fair.card : ℝ) / 8
    + ∑ g, groupVariance p (fun i a => ((Y i a : ℝ) - μ i)) fair γ g * w g) / 6
    with ha_def
  set b := ((fair.card : ℝ) / 4
    + ∑ g, groupVariance p (fun i a => ((Y i a : ℝ) - μ i)) fair γ g * (w g) ^ 2)
    / 32 with hb_def
  set x := (∑ i, μ i) - (k : ℝ) with hx_def
  set Ppt := ∑ a, if latticeSum Y a = k then productWeight p a else 0 with hPpt_def
  have hc1 : 1 ≤ c := by
    rw [hc_def]
    have h8 : (8 : ℝ) ≤ ((fair.card - 1 : ℕ) : ℝ) := by
      have hnat : 8 ≤ fair.card - 1 := by omega
      exact_mod_cast hnat
    linarith
  have hcpos : 0 < c := by linarith
  have hvge : (9 : ℝ) / 4 ≤ v :=
    totalVariance_ge_of_fair_card_ge hp hpsum hfair_card hfair
  have hvpos : 0 < v := by linarith
  have hRnn : 0 ≤ R := by
    rw [hR_def]
    exact div_nonneg
      (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun a' _ => mul_nonneg (hp i a') (by positivity))
      (by norm_num)
  have hTnn : 0 ≤ T := by
    rw [hT_def]
    exact div_nonneg
      (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hRa : R ≤ a := by
    have h := sum_thirdAbsMoment_div_six_le
      (X := fun i a' => ((Y i a' : ℝ) - μ i)) (γ := γ) (w := w) (lo := lo)
      hp hpsum hmean hfair hlo hhi
    rw [← Finset.sum_div] at h
    exact h
  have hTb : T ≤ b := by
    have h := sum_variance_sq_div_eight_le
      (X := fun i a' => ((Y i a' : ℝ) - μ i)) (γ := γ) (w := w) (lo := lo)
      hp hpsum hmean hfair hlo hhi
    rw [← Finset.sum_div] at h
    exact h
  have herr : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      ‖centeredCF (productWeight p) (latticeSum Y) (∑ i, μ i) t
        - ((Real.exp (-v * t ^ 2 / 2) : ℝ) : ℂ)‖
        ≤ Real.exp (-c * t ^ 2) * (R * |t| ^ 3 + T * t ^ 4) := by
    intro t ht
    have ht' : |t| ≤ Real.pi := abs_le.mpr ⟨ht.1, ht.2⟩
    have h := norm_centeredCF_product_sub_exp_le (μ := μ) (fair := fair)
      hp hpsum hmean hfair ht'
    exact h
  have hfirst : (∫ t in Set.Icc (-Real.pi) Real.pi,
        centeredCF (productWeight p) (latticeSum Y) (∑ i, μ i) t
          * Complex.exp (↑(t * x) * Complex.I))
      = ↑(2 * Real.pi * Ppt) := by
    rw [hx_def, hPpt_def]
    exact discrete_fourier_inversion (productWeight p) (latticeSum Y)
      (∑ i, μ i) k
  have hsecond : (∫ t : ℝ,
        ((Real.exp (-v * t ^ 2 / 2) : ℝ) : ℂ)
          * Complex.exp (↑(t * x) * Complex.I))
      = ↑(Real.sqrt (2 * Real.pi)
          * (Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt v)) :=
    gaussian_fourier_inversion hvpos x
  have hinner := integral_exp_neg_mul_abs_pow_add_div_sqrt_le
    (c := c) (R := R) (T := T) hc1 hRnn hTnn
  have houter : (∫ t in (Set.Icc (-Real.pi) Real.pi)ᶜ,
        ‖((Real.exp (-v * t ^ 2 / 2) : ℝ) : ℂ)‖) / Real.sqrt (2 * Real.pi)
      ≤ 1 / (3 * v * (1 + 9 * v / 2)) := by
    have h := integral_compl_Icc_exp_neg_mul_sq_div_two_div_sqrt_le
      (v := v) hvpos
    have heq : (∫ t in (Set.Icc (-Real.pi) Real.pi)ᶜ,
          ‖((Real.exp (-v * t ^ 2 / 2) : ℝ) : ℂ)‖)
        = ∫ t in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-v * t ^ 2 / 2) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc.compl
      intro t _
      show ‖((Real.exp (-v * t ^ 2 / 2) : ℝ) : ℂ)‖
        = Real.exp (-v * t ^ 2 / 2)
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_pos _).le]
    rw [heq]
    exact h
  have key := compare_integrals_centeredCF_gaussian (productWeight p)
    (latticeSum Y) (∑ i, μ i) v c R T x Ppt
    (Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt v)
    (R / (2 * c ^ 2) + 3 * T / (4 * c ^ 2 * (⌊Real.sqrt c⌋₊ : ℝ)))
    (1 / (3 * v * (1 + 9 * v / 2)))
    hvpos hcpos hRnn hTnn herr hfirst hsecond hinner houter
  have hQeq : Real.exp (-x ^ 2 / (2 * v)) = Real.exp (-(x ^ 2 / (2 * v))) := by
    congr 1
    ring
  rw [hQeq] at key
  refine key.trans ?_
  have hden1 : (0 : ℝ) < 2 * c ^ 2 := mul_pos (by norm_num) (pow_pos hcpos 2)
  have hfloor : (0 : ℝ) < (⌊Real.sqrt c⌋₊ : ℝ) := by
    have h1 : (1 : ℕ) ≤ ⌊Real.sqrt c⌋₊ :=
      (Nat.one_le_floor_iff _).mpr (Real.one_le_sqrt.mpr hc1)
    have h0 : 0 < ⌊Real.sqrt c⌋₊ := by omega
    exact_mod_cast h0
  have hden2 : (0 : ℝ) < 4 * c ^ 2 * (⌊Real.sqrt c⌋₊ : ℝ) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hcpos 2)) hfloor
  have ht1 : R / (2 * c ^ 2) ≤ a / (2 * c ^ 2) :=
    (div_le_div_iff_of_pos_right hden1).mpr hRa
  have ht2 : 3 * T / (4 * c ^ 2 * (⌊Real.sqrt c⌋₊ : ℝ))
      ≤ 3 * b / (4 * c ^ 2 * (⌊Real.sqrt c⌋₊ : ℝ)) :=
    (div_le_div_iff_of_pos_right hden2).mpr (mul_le_mul_of_nonneg_left hTb (by norm_num))
  linarith

/-- Rounded interval: `√(2π)` times the point mass at `k` lies in the final
grouped interval of `density_bounds` in `local_bounds.py`, with
`expLow` and `expHigh` enclosing `exp (-z)` and `scaledSigma v` enclosing
`1 / √v` for `z = (k - ∑ i, μ i) ^ 2 / (2 v)`. -/
theorem sqrt_two_pi_mul_pointMass_mem_density_interval {ι Γ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    {p : ∀ i, Ω i → ℝ} {Y : ∀ i, Ω i → ℤ} {μ : ι → ℝ}
    {fair : Finset ι} {γ : ι → Γ} {w : Γ → ℝ} {lo : ι → ℝ}
    (hp : ∀ i a, 0 ≤ p i a) (hpsum : ∀ i, ∑ a, p i a = 1)
    (hmean : ∀ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) = 0)
    (hfair_card : 9 ≤ fair.card)
    (hfair : ∀ i ∈ fair, ∀ a, |(Y i a : ℝ) - μ i| = 1 / 2)
    (hlo : ∀ i, i ∉ fair → ∀ a, lo i ≤ (Y i a : ℝ) - μ i)
    (hhi : ∀ i, i ∉ fair → ∀ a, (Y i a : ℝ) - μ i ≤ lo i + w (γ i))
    (k : ℤ) :
    max 0 (expLow ((((∑ i, μ i) - (k : ℝ)) ^ 2
          / (2 * (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2))))
        * (2 ^ 48 : ℝ)
        / (((scaledSigma (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2) : ℕ) : ℝ)
          + 1)
        - ((((fair.card : ℝ) / 8
            + ∑ g, groupVariance p (fun i a => ((Y i a : ℝ) - μ i)) fair γ g
              * w g) / 6)
          / (2 * (((fair.card - 1 : ℕ) : ℝ) / 8) ^ 2)
        + 3 * (((fair.card : ℝ) / 4
            + ∑ g, groupVariance p (fun i a => ((Y i a : ℝ) - μ i)) fair γ g
              * (w g) ^ 2) / 32)
          / (4 * (((fair.card - 1 : ℕ) : ℝ) / 8) ^ 2
            * (⌊Real.sqrt (((fair.card - 1 : ℕ) : ℝ) / 8)⌋₊ : ℝ))
        + 1 / (3 * (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2)
            * (1 + 9 * (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2) / 2))))
      ≤ Real.sqrt (2 * Real.pi)
        * (∑ a, if latticeSum Y a = k then productWeight p a else 0)
    ∧ Real.sqrt (2 * Real.pi)
        * (∑ a, if latticeSum Y a = k then productWeight p a else 0)
      ≤ expHigh ((((∑ i, μ i) - (k : ℝ)) ^ 2
          / (2 * (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2))))
        * (2 ^ 48 : ℝ)
        / ((scaledSigma (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2) : ℕ) : ℝ)
        + ((((fair.card : ℝ) / 8
            + ∑ g, groupVariance p (fun i a => ((Y i a : ℝ) - μ i)) fair γ g
              * w g) / 6)
          / (2 * (((fair.card - 1 : ℕ) : ℝ) / 8) ^ 2)
        + 3 * (((fair.card : ℝ) / 4
            + ∑ g, groupVariance p (fun i a => ((Y i a : ℝ) - μ i)) fair γ g
              * (w g) ^ 2) / 32)
          / (4 * (((fair.card - 1 : ℕ) : ℝ) / 8) ^ 2
            * (⌊Real.sqrt (((fair.card - 1 : ℕ) : ℝ) / 8)⌋₊ : ℝ))
        + 1 / (3 * (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2)
            * (1 + 9 * (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2) / 2))) := by
  have herr := abs_sqrt_two_pi_mul_pointMass_sub_gaussian_le
    hp hpsum hmean hfair_card hfair hlo hhi k
  have hvge : (9 : ℝ) / 4
      ≤ ∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2 :=
    totalVariance_ge_of_fair_card_ge hp hpsum hfair_card hfair
  have hvpos : 0 < ∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2 := by linarith
  have hsigma : 0 < scaledSigma (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2) :=
    scaledSigma_pos_of_one_le_variance (by linarith)
  have hz : 0 ≤ ((∑ i, μ i) - (k : ℝ)) ^ 2
      / (2 * (∑ i, ∑ a, p i a * ((Y i a : ℝ) - μ i) ^ 2)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hvpos.le)
  have hPnn : 0 ≤ Real.sqrt (2 * Real.pi)
      * (∑ a, if latticeSum Y a = k then productWeight p a else 0) := by
    apply mul_nonneg (Real.sqrt_nonneg _)
    apply Finset.sum_nonneg
    intro a' _
    by_cases hka : latticeSum Y a' = k
    · simp only [hka, ↓reduceIte]
      exact Finset.prod_nonneg fun i _ => hp i (a' i)
    · simp only [hka, ↓reduceIte]
      exact le_rfl
  exact density_interval_scaledSigma hz hvpos hsigma hPnn herr

end DominationUnimodality.LocalLimit
