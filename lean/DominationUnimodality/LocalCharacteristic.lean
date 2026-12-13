module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Complex Set MeasureTheory intervalIntegral

namespace DominationUnimodality.LocalLimit

private theorem contDiff_fexp {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)) := by
  have h1 : ContDiff ℝ n ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ n (fun u : ℝ => (u : ℂ) * Complex.I) := h1.mul contDiff_const
  exact h2.cexp

private theorem deriv_fexp (s : ℝ) :
    deriv (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)) s
      = Complex.I * Complex.exp ((s : ℂ) * Complex.I) := by
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I s := by
    have h := (hasDerivAt_id s).ofReal_comp
    simpa using h.mul_const Complex.I
  rw [h1.cexp.deriv]; ring

private theorem iteratedDeriv_fexp (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)) s
      = Complex.I ^ k * Complex.exp ((s : ℂ) * Complex.I) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I))
        = fun u : ℝ => Complex.I ^ k * Complex.exp ((u : ℂ) * Complex.I) := funext ih
    rw [iteratedDeriv_succ, hfun]
    have hd : DifferentiableAt ℝ (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)) s :=
      (contDiff_fexp (n := 1)).differentiable (by norm_num) s
    rw [deriv_const_mul _ hd, deriv_fexp]
    ring

/- Third-order Taylor bound for `exp (i y)` with integral remainder. -/
private theorem norm_exp_sub_poly_le (y : ℝ) :
    ‖Complex.exp ((y : ℂ) * Complex.I)
      - (1 + (y : ℂ) * Complex.I - ((y ^ 2 / 2 : ℝ) : ℂ))‖ ≤ |y| ^ 3 / 6 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  set f : ℝ → ℂ := fun u => Complex.exp ((u : ℂ) * Complex.I) with hf
  have huniq : UniqueDiffOn ℝ (Set.uIcc 0 y) := uniqueDiffOn_uIcc (Ne.symm hy)
  have hderivWithin : ∀ (k : ℕ) (t : ℝ), t ∈ Set.uIcc 0 y →
      iteratedDerivWithin k f (Set.uIcc 0 y) t
        = Complex.I ^ k * Complex.exp ((t : ℂ) * Complex.I) := by
    intro k t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq (contDiff_fexp (n := k)).contDiffAt ht]
    exact iteratedDeriv_fexp k t
  have htay : taylorWithinEval f 2 (Set.uIcc 0 y) 0 y
      = 1 + (y : ℂ) * Complex.I - ((y ^ 2 / 2 : ℝ) : ℂ) := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hderivWithin 0 0 Set.left_mem_uIcc, hderivWithin 1 0 Set.left_mem_uIcc,
      hderivWithin 2 0 Set.left_mem_uIcc]
    simp
    ring
  have hrem := taylor_integral_remainder (f := f) (x₀ := (0 : ℝ)) (x := y) (n := 2)
    contDiff_fexp.contDiffOn
  rw [htay] at hrem
  have hEq : Complex.exp ((y : ℂ) * Complex.I)
        - (1 + (y : ℂ) * Complex.I - ((y ^ 2 / 2 : ℝ) : ℂ))
      = ∫ t in (0 : ℝ)..y, ((y - t) ^ 2 / (Nat.factorial 2 : ℝ))
          • iteratedDerivWithin 3 f (Set.uIcc 0 y) t := by
    simpa [hf] using hrem
  rw [hEq]
  have hnorm : ∀ t ∈ Set.uIcc (0 : ℝ) y,
      ‖((y - t) ^ 2 / (Nat.factorial 2 : ℝ))
          • iteratedDerivWithin 3 f (Set.uIcc 0 y) t‖ ≤ (y - t) ^ 2 / 2 := by
    intro t ht
    rw [hderivWithin 3 t ht]
    simp only [Nat.factorial_two, Nat.cast_ofNat, norm_smul, Real.norm_eq_abs,
      abs_div, abs_pow, abs_two, Complex.norm_mul, Complex.norm_pow,
      Complex.norm_exp_ofReal_mul_I, norm_I, one_pow, mul_one]
    simp [sq_abs]
  refine le_trans (intervalIntegral.norm_integral_le_abs_of_norm_le
    (g := fun t : ℝ => (y - t) ^ 2 / 2) ?_ ?_) ?_
  · exact (MeasureTheory.ae_restrict_mem measurableSet_uIoc).mono fun t ht =>
      hnorm t (Set.uIoc_subset_uIcc ht)
  · exact (by fun_prop : Continuous fun t : ℝ => (y - t) ^ 2 / 2).intervalIntegrable 0 y
  · have hint : ∫ t in (0 : ℝ)..y, (y - t) ^ 2 / 2 = y ^ 3 / 6 := by
      have h : ∀ t : ℝ, HasDerivAt (fun t => -((y - t) ^ 3) / 6) ((y - t) ^ 2 / 2) t := by
        intro t
        have h1 : HasDerivAt (fun t : ℝ => y - t) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub y
        have h2 := (h1.pow 3).neg.div_const 6
        convert h2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
        ((by fun_prop : Continuous fun t : ℝ => (y - t) ^ 2 / 2).intervalIntegrable 0 y)]
      simp; ring
    rw [hint, abs_div, abs_pow]
    norm_num

/- Second-order Taylor bound for `exp (-s)` when `s ≥ 0`. -/
private theorem abs_exp_neg_le {s : ℝ} (hs : 0 ≤ s) :
    |Real.exp (-s) - (1 - s)| ≤ s ^ 2 / 2 := by
  have hD : (0 : ℝ) < 1 + s + s ^ 2 / 2 := by positivity
  have h1 : (1 : ℝ) - s ≤ Real.exp (-s) := by
    have h := Real.add_one_le_exp (-s)
    linarith
  have h2 : Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
    have hsum : 1 + s + s ^ 2 / 2 ≤ Real.exp s := by
      have h := Real.sum_le_exp_of_nonneg hs 3
      simp [Finset.sum_range_succ] at h
      linarith [h]
    have hexp : Real.exp (-s) ≤ (1 + s + s ^ 2 / 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hD hsum
    refine hexp.trans ?_
    rw [inv_le_iff_one_le_mul₀ hD]
    have hprod : (1 - s + s ^ 2 / 2) * (1 + s + s ^ 2 / 2) = 1 + s ^ 4 / 4 := by ring
    rw [hprod]
    linarith [pow_nonneg hs 4]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg s]

/-- Error bound for one centered summand: its characteristic function differs
from `exp (-v t ^ 2 / 2)` by at most `r |t| ^ 3 + (v ^ 2 / 8) t ^ 4`, where
`v = ∑ a, p a * (X a) ^ 2` and `r = (∑ a, p a * |X a| ^ 3) / 6`. -/
theorem norm_charFun_sub_exp_le {Ω : Type*} [Fintype Ω] {p X : Ω → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hpsum : ∑ a, p a = 1) (hmean : ∑ a, p a * X a = 0) (t : ℝ) :
    ‖(∑ a, (p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I))
      - ((Real.exp (-(∑ a, p a * (X a) ^ 2) * t ^ 2 / 2) : ℝ) : ℂ)‖
      ≤ ((∑ a, p a * |X a| ^ 3) / 6) * |t| ^ 3
        + (((∑ a, p a * (X a) ^ 2) ^ 2) / 8) * t ^ 4 := by
  set v := ∑ a, p a * (X a) ^ 2 with hv
  have hv_nonneg : 0 ≤ v := by
    rw [hv]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (by positivity)
  have harg : Real.exp (-v * t ^ 2 / 2) = Real.exp (-(v * t ^ 2 / 2)) := by
    congr 1; ring
  rw [harg]
  have hpoly : (∑ a, (p a : ℂ) * (1 + ((t * X a : ℝ) : ℂ) * Complex.I
        - (((t * X a) ^ 2 / 2 : ℝ) : ℂ)))
      = ((1 - v * t ^ 2 / 2 : ℝ) : ℂ) := by
    have hterm : ∀ a : Ω, (p a : ℂ) * (1 + ((t * X a : ℝ) : ℂ) * Complex.I
          - (((t * X a) ^ 2 / 2 : ℝ) : ℂ))
        = ((p a : ℝ) : ℂ) + ((p a * (t * X a) : ℝ) : ℂ) * Complex.I
          - ((p a * ((t * X a) ^ 2 / 2) : ℝ) : ℂ) := by
      intro a; push_cast; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hlin : ∑ a, ((p a * (t * X a) : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sum]
      have hreal : ∑ a, p a * (t * X a) = 0 := by
        have hcong : ∀ a ∈ Finset.univ, p a * (t * X a) = t * (p a * X a) :=
          fun a _ => by ring
        rw [Finset.sum_congr rfl hcong, ← Finset.mul_sum, hmean, mul_zero]
      simp [hreal]
    have hquad : ∑ a, ((p a * ((t * X a) ^ 2 / 2) : ℝ) : ℂ)
        = ((v * t ^ 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      congr 1
      have hcong : ∀ a ∈ Finset.univ, p a * ((t * X a) ^ 2 / 2)
          = (t ^ 2 / 2) * (p a * (X a) ^ 2) := fun a _ => by ring
      rw [Finset.sum_congr rfl hcong, ← Finset.mul_sum, ← hv]
      ring
    rw [hlin, hquad, ← Complex.ofReal_sum]
    simp [hpsum]
  have hdiff : (∑ a, (p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I))
        - ((1 - v * t ^ 2 / 2 : ℝ) : ℂ)
      = ∑ a, (p a : ℂ) * (Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I)
          - (1 + ((t * X a : ℝ) : ℂ) * Complex.I
            - (((t * X a) ^ 2 / 2 : ℝ) : ℂ))) := by
    have hsum : (∑ a, (p a : ℂ) * (Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I)
          - (1 + ((t * X a : ℝ) : ℂ) * Complex.I
            - (((t * X a) ^ 2 / 2 : ℝ) : ℂ))))
        = (∑ a, (p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I))
          - (∑ a, (p a : ℂ) * (1 + ((t * X a : ℝ) : ℂ) * Complex.I
            - (((t * X a) ^ 2 / 2 : ℝ) : ℂ))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hpoly] at hsum
    exact hsum.symm
  have hfirst : ‖(∑ a, (p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I))
        - ((1 - v * t ^ 2 / 2 : ℝ) : ℂ)‖
      ≤ ((∑ a, p a * |X a| ^ 3) / 6) * |t| ^ 3 := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ a ∈ Finset.univ,
        ‖(p a : ℂ) * (Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I)
          - (1 + ((t * X a : ℝ) : ℂ) * Complex.I
            - (((t * X a) ^ 2 / 2 : ℝ) : ℂ)))‖
          ≤ p a * (|t * X a| ^ 3 / 6) := by
      intro a _
      rw [norm_mul]
      have hnormp : ‖(p a : ℂ)‖ = p a := by
        simp [abs_of_nonneg (hp a)]
      rw [hnormp]
      exact mul_le_mul_of_nonneg_left (norm_exp_sub_poly_le (t * X a)) (hp a)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    have hcong : ∀ a ∈ Finset.univ, p a * (|t * X a| ^ 3 / 6)
        = |t| ^ 3 * ((p a * |X a| ^ 3) / 6) := by
      intro a _
      rw [abs_mul, mul_pow]
      ring
    rw [Finset.sum_congr rfl hcong, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  have hs_nonneg : 0 ≤ v * t ^ 2 / 2 := by
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg hv_nonneg (by positivity)
  have hsecond : ‖((Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ)
        - ((1 - v * t ^ 2 / 2 : ℝ) : ℂ)‖ ≤ (v ^ 2 / 8) * t ^ 4 := by
    have h := abs_exp_neg_le hs_nonneg
    have hcast : ((Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ)
          - ((1 - v * t ^ 2 / 2 : ℝ) : ℂ)
        = ((Real.exp (-(v * t ^ 2 / 2)) - (1 - v * t ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    refine h.trans_eq ?_
    ring
  calc ‖(∑ a, (p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I))
        - ((Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ)‖
      = ‖((∑ a, (p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I))
          - ((1 - v * t ^ 2 / 2 : ℝ) : ℂ))
          - (((Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ)
            - ((1 - v * t ^ 2 / 2 : ℝ) : ℂ))‖ := by
        congr 1
        abel
    _ ≤ ‖(∑ a, (p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I))
          - ((1 - v * t ^ 2 / 2 : ℝ) : ℂ)‖
          + ‖((Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ)
            - ((1 - v * t ^ 2 / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ ((∑ a, p a * |X a| ^ 3) / 6) * |t| ^ 3 + (v ^ 2 / 8) * t ^ 4 :=
        add_le_add hfirst hsecond

/-- The characteristic function of one summand has norm at most `1`. -/
theorem norm_charFun_le_one {Ω : Type*} [Fintype Ω] {p X : Ω → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hpsum : ∑ a, p a = 1) (t : ℝ) :
    ‖∑ a, (p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans_eq ?_
  have hterm : ∀ a ∈ Finset.univ,
      ‖(p a : ℂ) * Complex.exp (((t * X a : ℝ) : ℂ) * Complex.I)‖ = p a := by
    intro a _
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hp a), mul_one]
  rw [Finset.sum_congr rfl hterm, hpsum]

end DominationUnimodality.LocalLimit
