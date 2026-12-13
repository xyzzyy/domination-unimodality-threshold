module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Gaussian integral error bounds for the local limit estimates in
`REPORT.md`, section "Exact finite witnesses for `local_bounds.py`".

For `c ≥ 1` and `R, T ≥ 0`, the integral of
`exp (-c t ^ 2) * (R * |t| ^ 3 + T * t ^ 4)` over `ℝ`, divided by
`sqrt (2 * π)`, is at most `R / (2 * c ^ 2) + 3 * T / (4 * c ^ 2 * ⌊sqrt c⌋₊)`.
For `v > 0`, the integral of `exp (-v * t ^ 2 / 2)` outside
`[-π, π]`, divided by `sqrt (2 * π)`, is at most
`1 / (3 * v * (1 + 9 * v / 2))`. These are the two error terms used in
`density_bounds` in `local_bounds.py`. -/

@[expose] public section

namespace DominationUnimodality.LocalLimit

open MeasureTheory Set Filter Topology

/-- A power of `|t|` times a Gaussian is integrable on `ℝ`. -/
private lemma integrable_abs_pow_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Integrable (fun t : ℝ => |t| ^ n * Real.exp (-c * t ^ 2)) := by
  have hg : Integrable (fun t : ℝ => t ^ (n : ℝ) * Real.exp (-c * t ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq hc (by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)
  refine Integrable.mono' hg.abs ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ =>
      |t| ^ n * Real.exp (-c * t ^ 2)).aestronglyMeasurable
  · refine ae_of_all _ fun t => ?_
    simp only [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_abs]
    exact le_rfl

/-- A quartic in `t ^ 2` times a Gaussian tends to `0` at `+∞`. -/
private lemma tendsto_quartic_mul_exp_neg_mul_sq_atTop {c : ℝ} (hc : 0 < c)
    (a b d : ℝ) :
    Tendsto (fun t : ℝ => (a * t ^ 4 + b * t ^ 2 + d) * Real.exp (-c * t ^ 2))
      atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ => c * t ^ 2) atTop atTop :=
    (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by norm_num)).const_mul_atTop hc
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hu
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hu
  have hsum := ((h2.const_mul (a / c ^ 2)).add (h1.const_mul (b / c))).add
    (h0.const_mul d)
  simp only [Function.comp_def, mul_zero, add_zero] at hsum
  refine hsum.congr fun t => ?_
  field_simp

/-- The derivative of `-(c t ^ 2 + 1) / (2 c ^ 2) * exp (-c t ^ 2)` is
`t ^ 3 * exp (-c t ^ 2)`. -/
private lemma hasDerivAt_gauss_three {c t : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun t : ℝ => (-(c * t ^ 2 + 1) / (2 * c ^ 2)) * Real.exp (-c * t ^ 2))
      (t ^ 3 * Real.exp (-c * t ^ 2)) t := by
  have hP : HasDerivAt (fun t : ℝ => c * t ^ 2 + 1) (2 * c * t) t := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      ((hasDerivAt_pow 2 t).const_mul c).add_const (1 : ℝ)
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-c * t ^ 2))
      (Real.exp (-c * t ^ 2) * (-c * (2 * t))) t := by
    have h1 : HasDerivAt (fun t : ℝ => -c * t ^ 2) (-c * (2 * t)) t := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using
        (hasDerivAt_pow 2 t).const_mul (-c)
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-c * t ^ 2)).comp t h1
  have hprod := (hP.neg.div_const (2 * c ^ 2)).mul hE
  convert hprod using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- The derivative of
`-(c ^ 2 t ^ 4 + 2 c t ^ 2 + 2) / (2 c ^ 3) * exp (-c t ^ 2)` is
`t ^ 5 * exp (-c t ^ 2)`. -/
private lemma hasDerivAt_gauss_five {c t : ℝ} (hc : c ≠ 0) :
    HasDerivAt
      (fun t : ℝ => (-(c ^ 2 * t ^ 4 + 2 * c * t ^ 2 + 2) / (2 * c ^ 3)) *
        Real.exp (-c * t ^ 2))
      (t ^ 5 * Real.exp (-c * t ^ 2)) t := by
  have hP : HasDerivAt (fun t : ℝ => c ^ 2 * t ^ 4 + 2 * c * t ^ 2 + 2)
      (4 * c ^ 2 * t ^ 3 + 4 * c * t) t := by
    have hsum := (((hasDerivAt_pow 4 t).const_mul (c ^ 2)).add
      ((hasDerivAt_pow 2 t).const_mul (2 * c))).add_const (2 : ℝ)
    convert hsum using 1
    ring_nf
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-c * t ^ 2))
      (Real.exp (-c * t ^ 2) * (-c * (2 * t))) t := by
    have h1 : HasDerivAt (fun t : ℝ => -c * t ^ 2) (-c * (2 * t)) t := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using
        (hasDerivAt_pow 2 t).const_mul (-c)
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-c * t ^ 2)).comp t h1
  have hprod := (hP.neg.div_const (2 * c ^ 3)).mul hE
  convert hprod using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- The half-line third moment of the Gaussian:
`∫ t in Ioi 0, t ^ 3 * exp (-c t ^ 2) = 1 / (2 c ^ 2)`. -/
private lemma integral_Ioi_pow_three_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 3 * Real.exp (-c * t ^ 2) = 1 / (2 * c ^ 2) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun t : ℝ => (-(c * t ^ 2 + 1) / (2 * c ^ 2)) * Real.exp (-c * t ^ 2))
    (g' := fun t : ℝ => t ^ 3 * Real.exp (-c * t ^ 2)) (a := (0 : ℝ)) (l := 0)
    (fun t _ => hasDerivAt_gauss_three hc.ne')
    (fun t ht => mul_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le 3) (Real.exp_pos _).le)
    (by
      refine (tendsto_quartic_mul_exp_neg_mul_sq_atTop hc 0 (-(1 / (2 * c)))
        (-(1 / (2 * c ^ 2)))).congr fun t => ?_
      field_simp
      ring)
  rw [h]
  field_simp
  simp

/-- The half-line fifth moment of the Gaussian:
`∫ t in Ioi 0, t ^ 5 * exp (-c t ^ 2) = 1 / c ^ 3`. -/
private lemma integral_Ioi_pow_five_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 5 * Real.exp (-c * t ^ 2) = 1 / c ^ 3 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun t : ℝ => (-(c ^ 2 * t ^ 4 + 2 * c * t ^ 2 + 2) / (2 * c ^ 3)) *
      Real.exp (-c * t ^ 2))
    (g' := fun t : ℝ => t ^ 5 * Real.exp (-c * t ^ 2)) (a := (0 : ℝ)) (l := 0)
    (fun t _ => hasDerivAt_gauss_five hc.ne')
    (fun t ht => mul_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le 5) (Real.exp_pos _).le)
    (by
      refine (tendsto_quartic_mul_exp_neg_mul_sq_atTop hc (-(1 / (2 * c)))
        (-(1 / c ^ 2)) (-(1 / c ^ 3))).congr fun t => ?_
      field_simp
      ring)
  rw [h]
  field_simp
  simp

/-- The whole-line third moment: `∫ t, |t| ^ 3 * exp (-c t ^ 2) = 1 / c ^ 2`. -/
private lemma integral_abs_pow_three_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, |t| ^ 3 * Real.exp (-c * t ^ 2) = 1 / c ^ 2 := by
  have heq : (∫ t : ℝ, |t| ^ 3 * Real.exp (-c * t ^ 2)) =
      ∫ t : ℝ, (fun u : ℝ => u ^ 3 * Real.exp (-c * u ^ 2)) |t| := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [sq_abs]
  calc ∫ t : ℝ, |t| ^ 3 * Real.exp (-c * t ^ 2)
      = 2 * ∫ t in Set.Ioi (0 : ℝ), t ^ 3 * Real.exp (-c * t ^ 2) :=
        heq.trans (integral_comp_abs (f := fun u : ℝ => u ^ 3 * Real.exp (-c * u ^ 2)))
    _ = 1 / c ^ 2 := by
        rw [integral_Ioi_pow_three_mul_exp_neg_mul_sq hc]
        field_simp

/-- The whole-line fifth moment: `∫ t, |t| ^ 5 * exp (-c t ^ 2) = 2 / c ^ 3`. -/
private lemma integral_abs_pow_five_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, |t| ^ 5 * Real.exp (-c * t ^ 2) = 2 / c ^ 3 := by
  have heq : (∫ t : ℝ, |t| ^ 5 * Real.exp (-c * t ^ 2)) =
      ∫ t : ℝ, (fun u : ℝ => u ^ 5 * Real.exp (-c * u ^ 2)) |t| := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [sq_abs]
  calc ∫ t : ℝ, |t| ^ 5 * Real.exp (-c * t ^ 2)
      = 2 * ∫ t in Set.Ioi (0 : ℝ), t ^ 5 * Real.exp (-c * t ^ 2) :=
        heq.trans (integral_comp_abs (f := fun u : ℝ => u ^ 5 * Real.exp (-c * u ^ 2)))
    _ = 2 / c ^ 3 := by
        rw [integral_Ioi_pow_five_mul_exp_neg_mul_sq hc]
        field_simp

/-- The fourth moment bound obtained from the third and fifth moments by
the pointwise inequality
`t ^ 4 ≤ (λ / 2) |t| ^ 3 + (1 / (2 λ)) |t| ^ 5` at `λ = sqrt 2 / sqrt c`:
`∫ t, t ^ 4 * exp (-c t ^ 2) ≤ sqrt 2 / (c ^ 2 * sqrt c)`. -/
private lemma integral_pow_four_mul_exp_neg_mul_sq_le {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, t ^ 4 * Real.exp (-c * t ^ 2) ≤
      Real.sqrt 2 / (c ^ 2 * Real.sqrt c) := by
  set lam : ℝ := Real.sqrt 2 / Real.sqrt c with hlam_def
  have hlam : 0 < lam := by positivity
  have ht4 : ∀ t : ℝ, t ^ 4 = |t| ^ 4 := fun t => by
    rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4)]
  have h4i : Integrable (fun t : ℝ => t ^ 4 * Real.exp (-c * t ^ 2)) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq hc 4).congr
      (ae_of_all _ fun t => by simp only [ht4 t])
  have h3i := integrable_abs_pow_mul_exp_neg_mul_sq hc 3
  have h5i := integrable_abs_pow_mul_exp_neg_mul_sq hc 5
  have hpoint : ∀ t : ℝ, t ^ 4 * Real.exp (-c * t ^ 2) ≤
      (lam / 2) * (|t| ^ 3 * Real.exp (-c * t ^ 2)) +
        (1 / (2 * lam)) * (|t| ^ 5 * Real.exp (-c * t ^ 2)) := by
    intro t
    have hident : (lam / 2) * (|t| ^ 3 * Real.exp (-c * t ^ 2)) +
          (1 / (2 * lam)) * (|t| ^ 5 * Real.exp (-c * t ^ 2)) -
          t ^ 4 * Real.exp (-c * t ^ 2)
        = (|t| ^ 3 / (2 * lam)) * (|t| - lam) ^ 2 * Real.exp (-c * t ^ 2) := by
      rw [ht4 t]
      field_simp
      ring
    have hnonneg : 0 ≤ (|t| ^ 3 / (2 * lam)) * (|t| - lam) ^ 2 *
        Real.exp (-c * t ^ 2) := by positivity
    linarith [hident ▸ hnonneg]
  have hRHSint : Integrable (fun t : ℝ =>
      (lam / 2) * (|t| ^ 3 * Real.exp (-c * t ^ 2)) +
        (1 / (2 * lam)) * (|t| ^ 5 * Real.exp (-c * t ^ 2))) :=
    (h3i.const_mul _).add (h5i.const_mul _)
  have hle := integral_mono_ae h4i hRHSint (ae_of_all _ hpoint)
  have hval : ∫ t : ℝ, (lam / 2) * (|t| ^ 3 * Real.exp (-c * t ^ 2)) +
        (1 / (2 * lam)) * (|t| ^ 5 * Real.exp (-c * t ^ 2))
      = (lam / 2) * (1 / c ^ 2) + (1 / (2 * lam)) * (2 / c ^ 3) := by
    rw [integral_add (h3i.const_mul _) (h5i.const_mul _), integral_const_mul,
      integral_const_mul, integral_abs_pow_three_mul_exp_neg_mul_sq hc,
      integral_abs_pow_five_mul_exp_neg_mul_sq hc]
  rw [hval] at hle
  refine hle.trans (le_of_eq ?_)
  rw [hlam_def]
  have hc0 : c ≠ 0 := hc.ne'
  have hsc0 : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hs20 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  simp only [Real.sq_sqrt hc.le, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  ring

/-- The integrand `exp (-c t ^ 2) * (R |t| ^ 3 + T t ^ 4)` is integrable
on `ℝ` for `c ≥ 1` and `R, T ≥ 0`. -/
theorem integrable_exp_neg_mul_abs_pow_add {c R T : ℝ} (hc : 1 ≤ c)
    (_hR : 0 ≤ R) (_hT : 0 ≤ T) :
    Integrable (fun t : ℝ => Real.exp (-c * t ^ 2) * (R * |t| ^ 3 + T * t ^ 4)) := by
  have hc0 : 0 < c := by linarith
  have ht4 : ∀ t : ℝ, t ^ 4 = |t| ^ 4 := fun t => by
    rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4)]
  have h4i : Integrable (fun t : ℝ => t ^ 4 * Real.exp (-c * t ^ 2)) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq hc0 4).congr
      (ae_of_all _ fun t => by simp only [ht4 t])
  have h3i := integrable_abs_pow_mul_exp_neg_mul_sq hc0 3
  refine ((h3i.const_mul R).add (h4i.const_mul T)).congr ?_
  refine ae_of_all _ fun t => ?_
  simp only [Pi.add_apply]
  ring

/-- The main Gaussian integral bound: for `c ≥ 1` and `R, T ≥ 0`,
`(∫ t, exp (-c t ^ 2) * (R |t| ^ 3 + T t ^ 4)) / sqrt (2 π)`
is at most `R / (2 c ^ 2) + 3 T / (4 c ^ 2 ⌊sqrt c⌋₊)`. -/
theorem integral_exp_neg_mul_abs_pow_add_div_sqrt_le {c R T : ℝ} (hc : 1 ≤ c)
    (hR : 0 ≤ R) (hT : 0 ≤ T) :
    (∫ t : ℝ, Real.exp (-c * t ^ 2) * (R * |t| ^ 3 + T * t ^ 4)) /
        Real.sqrt (2 * Real.pi)
      ≤ R / (2 * c ^ 2) + 3 * T / (4 * c ^ 2 * (⌊Real.sqrt c⌋₊ : ℝ)) := by
  have hc0 : 0 < c := by linarith
  have ht4 : ∀ t : ℝ, t ^ 4 = |t| ^ 4 := fun t => by
    rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4)]
  have h3i := integrable_abs_pow_mul_exp_neg_mul_sq hc0 3
  have h4i : Integrable (fun t : ℝ => t ^ 4 * Real.exp (-c * t ^ 2)) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq hc0 4).congr
      (ae_of_all _ fun t => by simp only [ht4 t])
  have hS2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.two_le_pi]
  have hSpos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (by positivity)
  have hF1 : (1 : ℝ) ≤ (⌊Real.sqrt c⌋₊ : ℝ) := by
    have h1 : (1 : ℕ) ≤ ⌊Real.sqrt c⌋₊ :=
      (Nat.one_le_floor_iff _).mpr (Real.one_le_sqrt.mpr hc)
    exact_mod_cast h1
  have hFle : (⌊Real.sqrt c⌋₊ : ℝ) ≤ Real.sqrt c :=
    Nat.floor_le (Real.sqrt_nonneg c)
  have hFpos : 0 < (⌊Real.sqrt c⌋₊ : ℝ) := by linarith
  have hEq : ∫ t : ℝ, Real.exp (-c * t ^ 2) * (R * |t| ^ 3 + T * t ^ 4)
      = R * (1 / c ^ 2) + T * (∫ t : ℝ, t ^ 4 * Real.exp (-c * t ^ 2)) := by
    have hcong : (fun t : ℝ => Real.exp (-c * t ^ 2) * (R * |t| ^ 3 + T * t ^ 4))
        =ᵐ[MeasureTheory.volume]
        (fun t : ℝ => R * (|t| ^ 3 * Real.exp (-c * t ^ 2)) +
          T * (t ^ 4 * Real.exp (-c * t ^ 2))) :=
      ae_of_all _ fun t => by ring
    rw [integral_congr_ae hcong,
      integral_add (h3i.const_mul R) (h4i.const_mul T), integral_const_mul,
      integral_const_mul, integral_abs_pow_three_mul_exp_neg_mul_sq hc0]
  have hI4 := integral_pow_four_mul_exp_neg_mul_sq_le hc0
  have h4le : 4 * Real.sqrt 2 ≤ 3 * Real.sqrt (2 * Real.pi) := by
    have hsq : (4 * Real.sqrt 2) ^ 2 ≤ (3 * Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by positivity)]
      nlinarith [Real.pi_gt_three]
    have h2 := sq_le_sq.mp hsq
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt (2 * Real.pi))] at h2
    exact h2
  have hTcore : T * (Real.sqrt 2 / (c ^ 2 * Real.sqrt c)) /
        Real.sqrt (2 * Real.pi)
      ≤ 3 * T / (4 * c ^ 2 * (⌊Real.sqrt c⌋₊ : ℝ)) := by
    have hcore : Real.sqrt 2 /
          (c ^ 2 * Real.sqrt c * Real.sqrt (2 * Real.pi))
        ≤ 3 / (4 * c ^ 2 * (⌊Real.sqrt c⌋₊ : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have heq : Real.sqrt 2 * (4 * c ^ 2 * (⌊Real.sqrt c⌋₊ : ℝ))
          = c ^ 2 * (Real.sqrt 2 * 4 * (⌊Real.sqrt c⌋₊ : ℝ)) := by ring
      have heq2 : (3 : ℝ) * (c ^ 2 * Real.sqrt c * Real.sqrt (2 * Real.pi))
          = c ^ 2 * (3 * (Real.sqrt c * Real.sqrt (2 * Real.pi))) := by ring
      rw [heq, heq2]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc0.le 2)
      calc Real.sqrt 2 * 4 * (⌊Real.sqrt c⌋₊ : ℝ)
          ≤ Real.sqrt 2 * 4 * Real.sqrt c :=
            mul_le_mul_of_nonneg_left hFle (by positivity)
        _ = (4 * Real.sqrt 2) * Real.sqrt c := by ring
        _ ≤ (3 * Real.sqrt (2 * Real.pi)) * Real.sqrt c :=
            mul_le_mul_of_nonneg_right h4le (Real.sqrt_nonneg c)
        _ = 3 * (Real.sqrt c * Real.sqrt (2 * Real.pi)) := by ring
    calc T * (Real.sqrt 2 / (c ^ 2 * Real.sqrt c)) / Real.sqrt (2 * Real.pi)
        = T * (Real.sqrt 2 /
            (c ^ 2 * Real.sqrt c * Real.sqrt (2 * Real.pi))) := by ring
      _ ≤ T * (3 / (4 * c ^ 2 * (⌊Real.sqrt c⌋₊ : ℝ))) :=
          mul_le_mul_of_nonneg_left hcore hT
      _ = 3 * T / (4 * c ^ 2 * (⌊Real.sqrt c⌋₊ : ℝ)) := by ring
  rw [hEq, add_div]
  apply add_le_add
  · have e1 : R * (1 / c ^ 2) / Real.sqrt (2 * Real.pi)
        = (R / c ^ 2) / Real.sqrt (2 * Real.pi) := by ring
    have e2 : R / (2 * c ^ 2) = (R / c ^ 2) / 2 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hS2
  · calc T * (∫ t : ℝ, t ^ 4 * Real.exp (-c * t ^ 2)) /
          Real.sqrt (2 * Real.pi)
        ≤ T * (Real.sqrt 2 / (c ^ 2 * Real.sqrt c)) /
          Real.sqrt (2 * Real.pi) :=
        (div_le_div_iff_of_pos_right hSpos).mpr (mul_le_mul_of_nonneg_left hI4 hT)
      _ ≤ 3 * T / (4 * c ^ 2 * (⌊Real.sqrt c⌋₊ : ℝ)) := hTcore

/-- The Gaussian `exp (-v t ^ 2 / 2)` is integrable on the complement of
`[-π, π]` for `v > 0`. -/
theorem integrableOn_compl_Icc_exp_neg_mul_sq_div_two {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun t : ℝ => Real.exp (-v * t ^ 2 / 2))
      (Set.Icc (-Real.pi) Real.pi)ᶜ := by
  have h : Integrable (fun t : ℝ => Real.exp (-(v / 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by linarith)
  refine (h.integrableOn).congr_fun ?_ measurableSet_Icc.compl
  intro t _
  show Real.exp (-(v / 2) * t ^ 2) = Real.exp (-v * t ^ 2 / 2)
  congr 1
  ring

/-- The Gaussian tail bound: for `v > 0`,
`(∫ t in [-π, π]ᶜ, exp (-v t ^ 2 / 2)) / sqrt (2 π)`
is at most `1 / (3 v (1 + 9 v / 2))`. The pointwise bound
`exp (-v t ^ 2 / 2) ≤ exp (v π ^ 2 / 2) * exp (-v π |t|)` for `|t| ≥ π`,
from `0 ≤ v (t ∓ π) ^ 2 / 2`, reduces the tail integral to
`2 exp (-v π ^ 2 / 2) / (v π)`, and the result follows from
`(1 + z) exp (-z) ≤ 1` and `6 ≤ π sqrt (2 π)`. -/
theorem integral_compl_Icc_exp_neg_mul_sq_div_two_div_sqrt_le {v : ℝ} (hv : 0 < v) :
    (∫ t in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-v * t ^ 2 / 2)) /
        Real.sqrt (2 * Real.pi)
      ≤ 1 / (3 * v * (1 + 9 * v / 2)) := by
  have hSpos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (by positivity)
  have hS2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.two_le_pi]
  have hInt := integrableOn_compl_Icc_exp_neg_mul_sq_div_two hv
  have hcompl : (Set.Icc (-Real.pi) Real.pi)ᶜ =
      Set.Iio (-Real.pi) ∪ Set.Ioi Real.pi := by
    ext x
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or,
      not_le]
  have hIntIio : IntegrableOn (fun t : ℝ => Real.exp (-v * t ^ 2 / 2))
      (Set.Iio (-Real.pi)) :=
    hInt.mono_set (by rw [hcompl]; exact Set.subset_union_left)
  have hIntIoi : IntegrableOn (fun t : ℝ => Real.exp (-v * t ^ 2 / 2))
      (Set.Ioi Real.pi) :=
    hInt.mono_set (by rw [hcompl]; exact Set.subset_union_right)
  have hdisj : Disjoint (Set.Iio (-Real.pi)) (Set.Ioi Real.pi) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [mem_Iio, mem_Ioi] at hx1 hx2
    linarith [Real.pi_pos]
  have hsplit : ∫ t in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-v * t ^ 2 / 2)
      = (∫ t in Set.Iic (-Real.pi), Real.exp (-v * t ^ 2 / 2)) +
        ∫ t in Set.Ioi Real.pi, Real.exp (-v * t ^ 2 / 2) := by
    rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hIntIio hIntIoi,
      integral_Iic_eq_integral_Iio]
  have hboundIoi_val :
      ∫ t in Set.Ioi Real.pi, Real.exp (v * Real.pi ^ 2 / 2) *
          Real.exp (-(v * Real.pi) * t)
        = Real.exp (-v * Real.pi ^ 2 / 2) / (v * Real.pi) := by
    rw [integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hv Real.pi_pos)) Real.pi]
    have h2 : v ≠ 0 := hv.ne'
    have h1 : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
    rw [← Real.exp_add]
    congr 2
    ring
  have hIoi_le : ∫ t in Set.Ioi Real.pi, Real.exp (-v * t ^ 2 / 2)
      ≤ Real.exp (-v * Real.pi ^ 2 / 2) / (v * Real.pi) := by
    have hboundInt : IntegrableOn
        (fun t : ℝ => Real.exp (v * Real.pi ^ 2 / 2) *
          Real.exp (-(v * Real.pi) * t)) (Set.Ioi Real.pi) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos hv Real.pi_pos))
        Real.pi).const_mul _
    have hpoint : ∀ t ∈ Set.Ioi Real.pi, Real.exp (-v * t ^ 2 / 2) ≤
        Real.exp (v * Real.pi ^ 2 / 2) * Real.exp (-(v * Real.pi) * t) := by
      intro t _
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq := mul_nonneg hv.le (sq_nonneg (t - Real.pi))
      nlinarith [hsq]
    exact (setIntegral_mono_on hIntIoi hboundInt measurableSet_Ioi
      hpoint).trans hboundIoi_val.le
  have hboundIic_val :
      ∫ t in Set.Iic (-Real.pi), Real.exp (v * Real.pi ^ 2 / 2) *
          Real.exp ((v * Real.pi) * t)
        = Real.exp (-v * Real.pi ^ 2 / 2) / (v * Real.pi) := by
    rw [integral_const_mul,
      integral_exp_mul_Iic (mul_pos hv Real.pi_pos) (-Real.pi)]
    have h2 : v ≠ 0 := hv.ne'
    have h1 : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
    rw [← Real.exp_add]
    congr 2
    ring
  have hIic_le : ∫ t in Set.Iic (-Real.pi), Real.exp (-v * t ^ 2 / 2)
      ≤ Real.exp (-v * Real.pi ^ 2 / 2) / (v * Real.pi) := by
    have hboundInt : IntegrableOn
        (fun t : ℝ => Real.exp (v * Real.pi ^ 2 / 2) *
          Real.exp ((v * Real.pi) * t)) (Set.Iic (-Real.pi)) :=
      (integrableOn_exp_mul_Iic (mul_pos hv Real.pi_pos) (-Real.pi)).const_mul _
    have hpoint : ∀ t ∈ Set.Iic (-Real.pi), Real.exp (-v * t ^ 2 / 2) ≤
        Real.exp (v * Real.pi ^ 2 / 2) * Real.exp ((v * Real.pi) * t) := by
      intro t _
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq := mul_nonneg hv.le (sq_nonneg (t + Real.pi))
      nlinarith [hsq]
    have hIntIic : IntegrableOn (fun t : ℝ => Real.exp (-v * t ^ 2 / 2))
        (Set.Iic (-Real.pi)) :=
      (integrableOn_Iic_iff_integrableOn_Iio).mpr hIntIio
    exact (setIntegral_mono_on hIntIic hboundInt measurableSet_Iic
      hpoint).trans hboundIic_val.le
  calc (∫ t in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-v * t ^ 2 / 2)) /
          Real.sqrt (2 * Real.pi)
      = ((∫ t in Set.Iic (-Real.pi), Real.exp (-v * t ^ 2 / 2)) +
          ∫ t in Set.Ioi Real.pi, Real.exp (-v * t ^ 2 / 2)) /
          Real.sqrt (2 * Real.pi) := by rw [hsplit]
    _ ≤ (2 * Real.exp (-v * Real.pi ^ 2 / 2) / (v * Real.pi)) /
          Real.sqrt (2 * Real.pi) := by
        apply (div_le_div_iff_of_pos_right hSpos).mpr
        exact (add_le_add hIic_le hIoi_le).trans_eq (by ring)
    _ ≤ 1 / (3 * v * (1 + 9 * v / 2)) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        set z : ℝ := v * Real.pi ^ 2 / 2 with hz_def
        have hexp_arg : -v * Real.pi ^ 2 / 2 = -z := by ring
        rw [hexp_arg]
        have hv9 : 1 + 9 * v / 2 ≤ 1 + z := by
          have h9 : (9 : ℝ) ≤ Real.pi ^ 2 := by
            nlinarith [Real.pi_gt_three, Real.pi_pos]
          have hmul := mul_le_mul_of_nonneg_right h9 hv.le
          rw [hz_def]
          linarith [hmul]
        have hexp1 : (1 + z) * Real.exp (-z) ≤ 1 := by
          have h1 : (1 : ℝ) + z ≤ Real.exp z := by
            have hle := Real.add_one_le_exp z
            linarith [hle]
          have heq : (1 + z) * Real.exp (-z) = (1 + z) / Real.exp z := by
            rw [Real.exp_neg, div_eq_mul_inv]
          rw [heq, div_le_one (Real.exp_pos z)]
          exact h1
        have h6 : (6 : ℝ) ≤ Real.pi * Real.sqrt (2 * Real.pi) := by
          have hmul := mul_le_mul Real.pi_gt_three.le hS2
            (show (0 : ℝ) ≤ 2 by norm_num) Real.pi_pos.le
          linarith [hmul]
        calc 2 * Real.exp (-z) * (3 * v * (1 + 9 * v / 2))
            = (6 * v) * ((1 + 9 * v / 2) * Real.exp (-z)) := by ring
          _ ≤ (6 * v) * ((1 + z) * Real.exp (-z)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hv9 (Real.exp_pos _).le)
                (by positivity)
          _ ≤ (6 * v) * 1 :=
              mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ ≤ 1 * ((v * Real.pi) * Real.sqrt (2 * Real.pi)) := by
              have h6v : v * 6 ≤ v * (Real.pi * Real.sqrt (2 * Real.pi)) :=
                mul_le_mul_of_nonneg_left h6 hv.le
              linarith [h6v]

end DominationUnimodality.LocalLimit
