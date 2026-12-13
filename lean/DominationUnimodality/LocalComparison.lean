module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine a characteristic function estimate on the inversion interval
with the Gaussian tail on the complement. -/

@[expose] public section

namespace DominationUnimodality.LocalLimit
open MeasureTheory Real
open scoped BigOperators

theorem compare_integrals (F G : ℝ → ℂ) (E : ℝ → ℝ) (x P Q A B : ℝ)
    (hf : Continuous F) (hg : Integrable G) (he : Integrable E) (e0 : ∀ t, 0 ≤ E t)
    (err : ∀ t ∈ Set.Icc (-π) π, ‖F t - G t‖ ≤ E t)
    (first : (∫ t in Set.Icc (-π) π, F t * Complex.exp (↑(t*x) * Complex.I)) =
      ↑(2 * π * P))
    (second : (∫ t : ℝ, G t * Complex.exp (↑(t*x) * Complex.I)) =
      ↑(Real.sqrt (2 * π) * Q))
    (inner : (∫ t, E t) / Real.sqrt (2 * π) ≤ A)
    (outer : (∫ t in (Set.Icc (-π) π)ᶜ, ‖G t‖) / Real.sqrt (2 * π) ≤ B) :
    |Real.sqrt (2*π) * P - Q| ≤ A + B := by
  let I := Set.Icc (-π) π
  let W (t : ℝ) := Complex.exp (↑(t*x) * Complex.I)
  have hw : Continuous W := by unfold W; fun_prop
  have hw1 (t : ℝ) : ‖W t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hgw : Integrable (fun t => G t * W t) := by
    refine (hg.norm).mono' (hg.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun t => by simp [hw1]
  have hFw : Integrable (fun t => F t * W t) (volume.restrict I) :=
    (hf.mul hw).integrableOn_Icc
  have inside : ‖(∫ t in I, F t * W t) - ∫ t in I, G t * W t‖ ≤ ∫ t, E t := by
    rw [← integral_sub (μ := volume.restrict I) (f := fun t => F t * W t)
      (g := fun t => G t * W t) hFw hgw.integrableOn]
    refine le_trans (norm_integral_le_of_norm_le he.integrableOn ?_)
      (setIntegral_le_integral he (Filter.Eventually.of_forall e0))
    filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet I from measurableSet_Icc)]
      with t ht
    rw [← sub_mul,norm_mul,hw1,mul_one]
    exact err t ht
  have outside : ‖∫ t in Iᶜ, G t * W t‖ ≤ ∫ t in Iᶜ, ‖G t‖ :=
    norm_integral_le_of_norm_le hg.norm.integrableOn (Filter.Eventually.of_forall fun t => by
      simp only [norm_mul,hw1,mul_one,le_refl])
  have cmp := norm_sub_le_of_le inside outside
  rw [sub_sub, integral_add_compl (show MeasurableSet I from measurableSet_Icc) hgw] at cmp
  change (∫ t in I, F t * W t) = _ at first
  change (∫ t : ℝ, G t * W t) = _ at second
  rw [first,second,← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] at cmp
  have pos : 0 < Real.sqrt (2*π) := by positivity
  have eq : 2*π*P - Real.sqrt (2*π)*Q = Real.sqrt (2*π) * (Real.sqrt (2*π)*P-Q) := by
    rw [mul_sub,← mul_assoc,Real.mul_self_sqrt (by positivity : 0 ≤ 2*π)]
  rw [eq,abs_mul,abs_of_pos pos] at cmp
  apply le_of_mul_le_mul_left _ pos
  have h1 : (∫ t, E t) ≤ Real.sqrt (2 * π) * A := by
    rw [mul_comm (Real.sqrt (2 * π)) A]
    exact (div_le_iff₀ pos).mp inner
  have h2 : (∫ t in Iᶜ, ‖G t‖) ≤ Real.sqrt (2 * π) * B := by
    rw [mul_comm (Real.sqrt (2 * π)) B]
    exact (div_le_iff₀ pos).mp outer
  refine cmp.trans ?_
  rw [mul_add]
  exact add_le_add h1 h2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- The mass of an outcome in the product sample space. -/
def productWeight (p : ∀ i, Ω i → ℝ) (a : ∀ i, Ω i) := ∏ i, p i (a i)

def latticeSum (Y : ∀ i, Ω i → ℤ) (a : ∀ i, Ω i) := ∑ i, Y i (a i)

noncomputable def centeredCF {α : Type*} [Fintype α] (p : α → ℝ) (Y : α → ℤ)
    (μ t : ℝ) : ℂ := ∑ a, (p a : ℂ) * Complex.exp (↑(t*((Y a:ℝ)-μ)) * Complex.I)

theorem centeredCF_product (p : ∀ i, Ω i → ℝ) (Y : ∀ i, Ω i → ℤ) (μ : ι → ℝ) (t : ℝ) :
    centeredCF (productWeight p) (latticeSum Y) (∑ i, μ i) t =
      ∏ i, centeredCF (p i) (Y i) (μ i) t := by
  unfold centeredCF
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib,← Complex.exp_sum,← Complex.ofReal_prod]
  unfold latticeSum productWeight
  rw [Int.cast_sum,← Finset.sum_sub_distrib,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul]

omit [DecidableEq ι] in
theorem gaussian_product (v : ι → ℝ) (t : ℝ) :
    (↑(Real.exp (-(∑ i, v i)*t^2/2)) : ℂ) =
      ∏ i, (↑(Real.exp (-v i*t^2/2)) : ℂ) := by
  rw [← Complex.ofReal_prod,← Real.exp_sum,← Finset.sum_div,← Finset.sum_mul,
    Finset.sum_neg_distrib]

theorem centeredCF_continuous {α : Type*} [Fintype α] (p : α → ℝ) (Y : α → ℤ) (μ : ℝ) :
    Continuous (centeredCF p Y μ) := by
  unfold centeredCF
  fun_prop

/-- Specialize `compare_integrals` to a centered characteristic function, the
Gaussian with variance parameter `v`, and the error
`exp (-c*t^2) * (R*|t|^3 + T*t^4)`. Integrability of the Gaussian and of the
error follows from `0 < v`, `0 < c`, `0 ≤ R`, and `0 ≤ T`. -/
theorem compare_integrals_centeredCF_gaussian {α : Type*} [Fintype α]
    (p : α → ℝ) (Y : α → ℤ) (μ v c R T x P Q A B : ℝ)
    (hv : 0 < v) (hc : 0 < c) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (err : ∀ t ∈ Set.Icc (-π) π,
      ‖centeredCF p Y μ t - (↑(Real.exp (-v*t^2/2)) : ℂ)‖ ≤
        Real.exp (-c*t^2) * (R*|t|^3 + T*t^4))
    (first : (∫ t in Set.Icc (-π) π,
        centeredCF p Y μ t * Complex.exp (↑(t*x) * Complex.I)) = ↑(2 * π * P))
    (second : (∫ t : ℝ,
        (↑(Real.exp (-v*t^2/2)) : ℂ) * Complex.exp (↑(t*x) * Complex.I)) =
      ↑(Real.sqrt (2 * π) * Q))
    (inner : (∫ t : ℝ, Real.exp (-c*t^2) * (R*|t|^3 + T*t^4)) /
        Real.sqrt (2 * π) ≤ A)
    (outer : (∫ t in (Set.Icc (-π) π)ᶜ, ‖(↑(Real.exp (-v*t^2/2)) : ℂ)‖) /
        Real.sqrt (2 * π) ≤ B) :
    |Real.sqrt (2*π) * P - Q| ≤ A + B := by
  have hg : Integrable (fun t : ℝ => (↑(Real.exp (-v*t^2/2)) : ℂ)) := by
    have h : Integrable (fun t : ℝ => Real.exp (-(v/2)*t^2)) :=
      integrable_exp_neg_mul_sq (by linarith)
    have h2 : Integrable (fun t : ℝ => Real.exp (-v*t^2/2)) := by
      have heq : (fun t : ℝ => Real.exp (-v*t^2/2)) =
          (fun t : ℝ => Real.exp (-(v/2)*t^2)) := by
        funext t
        congr 1
        ring
      rw [heq]
      exact h
    exact h2.ofReal
  have he : Integrable (fun t : ℝ => Real.exp (-c*t^2) * (R*|t|^3 + T*t^4)) := by
    have h3r : Integrable (fun x : ℝ => x^((3:ℕ):ℝ) * Real.exp (-c*x^2)) :=
      integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num)
    have h3 : Integrable (fun x : ℝ => x^3 * Real.exp (-c*x^2)) := by
      simpa [Real.rpow_natCast] using h3r
    have h4r : Integrable (fun x : ℝ => x^((4:ℕ):ℝ) * Real.exp (-c*x^2)) :=
      integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num)
    have h4 : Integrable (fun x : ℝ => x^4 * Real.exp (-c*x^2)) := by
      simpa [Real.rpow_natCast] using h4r
    have hdom : Integrable (fun t : ℝ =>
        |R| * ‖t^3 * Real.exp (-c*t^2)‖ + |T| * (t^4 * Real.exp (-c*t^2))) :=
      (h3.norm.const_mul |R|).add (h4.const_mul |T|)
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    have hexp : 0 ≤ Real.exp (-c*t^2) := (Real.exp_pos _).le
    have e1 : |R * (|t|^3)| = |R| * |t|^3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ |t|^3)]
    have e2 : |T*t^4| = |T| * t^4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ t^4)]
    have e3 : ‖t^3 * Real.exp (-c*t^2)‖ = |t|^3 * Real.exp (-c*t^2) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp, abs_pow]
    calc ‖Real.exp (-c*t^2) * (R*|t|^3 + T*t^4)‖
        = Real.exp (-c*t^2) * |(R * (|t|^3) + T * t^4)| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp]
      _ ≤ Real.exp (-c*t^2) * (|R * (|t|^3)| + |T * t^4|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hexp
      _ = |R| * ‖t^3 * Real.exp (-c*t^2)‖ + |T| * (t^4 * Real.exp (-c*t^2)) := by
          rw [e1, e2, e3]
          ring
  have e0 : ∀ t : ℝ, 0 ≤ Real.exp (-c*t^2) * (R*|t|^3 + T*t^4) := fun t =>
    mul_nonneg (Real.exp_pos _).le
      (add_nonneg (mul_nonneg hR (by positivity)) (mul_nonneg hT (by positivity)))
  exact compare_integrals (centeredCF p Y μ)
    (fun t => (↑(Real.exp (-v*t^2/2)) : ℂ))
    (fun t => Real.exp (-c*t^2) * (R*|t|^3 + T*t^4)) x P Q A B
    (centeredCF_continuous p Y μ) hg he e0 err first second inner outer

end DominationUnimodality.LocalLimit
