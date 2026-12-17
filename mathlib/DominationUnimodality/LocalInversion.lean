module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace DominationUnimodality.LocalLimit

open MeasureTheory

/-- Fourier inversion on one integer frequency: integrating `exp (i * t * n)`
over `[-π, π]` gives `2π` for `n = 0` and `0` otherwise. -/
private theorem integral_exp_int_mul_I_Icc (n : ℤ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (↑(t * (n : ℝ)) * Complex.I)
      = if n = 0 then ↑(2 * Real.pi) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, ↓reduceIte]
    rw [intervalIntegral.integral_const]
    simp only [Complex.real_smul, mul_one]
    congr 1
    ring
  · simp only [hn, ↓reduceIte]
    have hfun : (fun t : ℝ => Complex.exp (↑(t * (n : ℝ)) * Complex.I))
        = (fun t : ℝ => Complex.exp ((n : ℂ) * Complex.I * (t : ℂ))) := by
      funext t
      congr 1
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex]
    · have h1 : Complex.exp ((n : ℂ) * Complex.I * (Real.pi : ℂ)) = (-1 : ℂ) ^ n := by
        have e : (n : ℂ) * Complex.I * (Real.pi : ℂ) = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
          ring
        rw [e, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      have h2 : Complex.exp ((n : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ n := by
        have e : (n : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)
            = (n : ℂ) * (-((Real.pi : ℂ) * Complex.I)) := by
          push_cast
          ring
        rw [e, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
        simp
      rw [h1, h2, sub_self, zero_div]
    · simp [hn]

/-- Discrete Fourier inversion for a finitely supported integer-valued random
variable: the integral over `[-π, π]` of the centered characteristic sum times
`exp (i * t * (μ - k))` is `2π` times the mass at `k`. -/
theorem discrete_fourier_inversion {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (Y : Ω → ℤ)
    (μ : ℝ) (k : ℤ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi,
        (∑ a, ↑(p a) * Complex.exp (↑(t * ((Y a : ℝ) - μ)) * Complex.I)) *
          Complex.exp (↑(t * (μ - (k : ℝ))) * Complex.I)
      = ↑(2 * Real.pi * (∑ a, if Y a = k then p a else 0)) := by
  have hpt : ∀ t : ℝ,
      (∑ a, ↑(p a) * Complex.exp (↑(t * ((Y a : ℝ) - μ)) * Complex.I)) *
          Complex.exp (↑(t * (μ - (k : ℝ))) * Complex.I)
        = ∑ a, ↑(p a) * Complex.exp (↑(t * (((Y a - k : ℤ) : ℝ))) * Complex.I) := by
    intro t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hexp : ↑(t * ((Y a : ℝ) - μ)) * Complex.I
          + ↑(t * (μ - (k : ℝ))) * Complex.I
        = ↑(t * (((Y a - k : ℤ) : ℝ))) * Complex.I := by
      push_cast
      ring
    rw [mul_assoc, ← Complex.exp_add, hexp]
  simp_rw [hpt]
  have hInt : ∀ a ∈ Finset.univ, IntegrableOn
      (fun t : ℝ => ↑(p a) * Complex.exp (↑(t * (((Y a - k : ℤ) : ℝ))) * Complex.I))
      (Set.Icc (-Real.pi) Real.pi) volume := by
    intro a _
    exact (by fun_prop : Continuous fun t : ℝ =>
      ↑(p a) * Complex.exp (↑(t * (((Y a - k : ℤ) : ℝ))) * Complex.I)).integrableOn_Icc
  rw [integral_finsetSum Finset.univ hInt]
  have hRHS : (↑(2 * Real.pi * (∑ a, if Y a = k then p a else 0)) : ℂ)
      = ∑ a, (↑(p a) : ℂ) * (if Y a - k = 0 then (↑(2 * Real.pi) : ℂ) else 0) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : Y a = k
    · simp only [ha, sub_self, ↓reduceIte]
      exact mul_comm _ _
    · have h0 : Y a - k ≠ 0 := sub_ne_zero.mpr ha
      simp [ha, h0]
  rw [hRHS]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, integral_exp_int_mul_I_Icc]

/-- The Gaussian factor times a complex exponential is integrable for `v > 0`. -/
theorem gaussian_integrable {v : ℝ} (hv : 0 < v) (x : ℝ) :
    Integrable (fun t : ℝ => ↑(Real.exp (-v * t ^ 2 / 2)) *
      Complex.exp (↑(t * x) * Complex.I)) volume := by
  have hb : (0 : ℝ) < (((v / 2 : ℝ) : ℂ)).re := by
    simpa using half_pos hv
  have h := integrable_cexp_quadratic (b := ((v / 2 : ℝ) : ℂ)) hb (↑x * Complex.I) 0
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Fourier inversion for the Gaussian: the integral over `ℝ` of
`exp (-v t² / 2) * exp (i t x)` is `√(2π / v) * exp (-x² / (2v))`. -/
theorem gaussian_fourier_inversion {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ∫ t : ℝ, ↑(Real.exp (-v * t ^ 2 / 2)) * Complex.exp (↑(t * x) * Complex.I)
      = ↑(Real.sqrt (2 * Real.pi) * (Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt v)) := by
  have hb : (0 : ℝ) < (((v / 2 : ℝ) : ℂ)).re := by
    simpa using half_pos hv
  have h := fourierIntegral_gaussian (b := ((v / 2 : ℝ) : ℂ)) hb (x : ℂ)
  have hfun : (∫ t : ℝ, ↑(Real.exp (-v * t ^ 2 / 2)) * Complex.exp (↑(t * x) * Complex.I))
      = ∫ t : ℝ, Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
          Complex.exp (-((v / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
    congr with t
    simp_rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun, h]
  have hsqrt : ((Real.pi : ℂ) / ((v / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
      = ↑(Real.sqrt (2 * Real.pi) / Real.sqrt v) := by
    have e1 : (Real.pi : ℂ) / ((v / 2 : ℝ) : ℂ) = ((2 * Real.pi / v : ℝ) : ℂ) := by
      push_cast
      field_simp
    have hnn : (0 : ℝ) ≤ 2 * Real.pi / v :=
      div_nonneg (by positivity) hv.le
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
    rw [e1, h12, ← Complex.ofReal_cpow hnn]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hexp : Complex.exp (-(x : ℂ) ^ 2 / (4 * ((v / 2 : ℝ) : ℂ)))
      = ↑(Real.exp (-x ^ 2 / (2 * v))) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
    ring
  rw [hsqrt, hexp, ← Complex.ofReal_mul]
  congr 1
  ring

end DominationUnimodality.LocalLimit
