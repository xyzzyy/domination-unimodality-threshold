module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Directed rounding steps for the local limit density bounds.
This file formalizes the exponential bounds in `local_bounds.py`
and the final scaling steps of `density_bounds`. -/

@[expose] public section

namespace DominationUnimodality.LocalLimit

open Finset

/-- The degree `n` Taylor polynomial of `Real.exp (-z)`, as a finite sum. -/
noncomputable def taylorSum (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-z) ^ k / (Nat.factorial k : ℝ)

theorem taylorSum_zero (z : ℝ) : taylorSum 0 z = 1 := by
  simp [taylorSum]

theorem taylorSum_succ (n : ℕ) (z : ℝ) :
    taylorSum (n + 1) z =
      taylorSum n z + (-z) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  simp only [taylorSum, Finset.sum_range_succ]

theorem taylorSum_at_zero (n : ℕ) : taylorSum n 0 = 1 := by
  induction n with
  | zero => simp [taylorSum_zero]
  | succ n ih => rw [taylorSum_succ, ih]; simp

private lemma hasDerivAt_taylorTerm_succ (n : ℕ) (z : ℝ) :
    HasDerivAt (fun t : ℝ => (-t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
      (-((-z) ^ n / (Nat.factorial n : ℝ))) z := by
  have hpow := (hasDerivAt_neg (𝕜 := ℝ) z).fun_pow (n + 1)
  have hdiv := hpow.div_const (Nat.factorial (n + 1) : ℝ)
  refine hdiv.congr_deriv ?_
  have hfact : (Nat.factorial (n + 1) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hn1 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hnfact : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  rw [hfact]
  field_simp

private lemma hasDerivAt_taylorSum_succ (n : ℕ) (z : ℝ) :
    HasDerivAt (fun t : ℝ => taylorSum (n + 1) t) (-taylorSum n z) z := by
  induction n generalizing z with
  | zero =>
      have hfun : (fun t : ℝ => taylorSum (0 + 1) t) = fun t : ℝ => 1 + -t := by
        funext t
        rw [taylorSum_succ]
        simp [taylorSum_zero]
      rw [hfun]
      refine ((hasDerivAt_neg (𝕜 := ℝ) z).const_add (1 : ℝ)).congr_deriv ?_
      simp [taylorSum_zero]
  | succ n ih =>
      have hfun : (fun t : ℝ => taylorSum (n + 1 + 1) t) =
          fun t : ℝ => taylorSum (n + 1) t +
            (-t) ^ (n + 1 + 1) / (Nat.factorial (n + 1 + 1) : ℝ) :=
        funext fun t => taylorSum_succ (n + 1) t
      rw [hfun]
      refine ((ih z).add (hasDerivAt_taylorTerm_succ (n + 1) z)).congr_deriv ?_
      rw [taylorSum_succ]
      ring

private lemma hasDerivAt_taylorSum_sub_exp_succ (n : ℕ) (z : ℝ) :
    HasDerivAt (fun t : ℝ => taylorSum (n + 1) t - Real.exp (-t))
      (-(taylorSum n z - Real.exp (-z))) z := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-z)) z := by
    have h := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg (𝕜 := ℝ) z)
    simpa [Function.comp_def] using h
  refine ((hasDerivAt_taylorSum_succ n z).sub hexp).congr_deriv ?_
  ring

/-- Signed Taylor remainder bound: the sign of `taylorSum n z - exp (-z)`
agrees with `(-1) ^ n` for every `z ≥ 0`. The derivative of the degree
`n + 1` remainder at `t` is minus the degree `n` remainder at `t`, and
the mean value theorem propagates the sign from the previous degree. -/
theorem nonneg_signed_taylorSum_sub_exp (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (-1 : ℝ) ^ n * (taylorSum n z - Real.exp (-z)) := by
  induction n generalizing z with
  | zero =>
      have h1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      simp only [pow_zero, taylorSum_zero, one_mul]
      linarith
  | succ n ih =>
      rcases eq_or_lt_of_le hz with rfl | hzpos
      · simp [taylorSum_at_zero]
      · set φ : ℝ → ℝ := fun t => taylorSum (n + 1) t - Real.exp (-t) with hφ
        have hderiv : ∀ t : ℝ,
            HasDerivAt φ (-(taylorSum n t - Real.exp (-t))) t :=
          fun t => hasDerivAt_taylorSum_sub_exp_succ n t
        have hdiff : Differentiable ℝ φ :=
          fun t => (hderiv t).differentiableAt
        have hcont : ContinuousOn φ (Set.Icc 0 z) :=
          hdiff.continuous.continuousOn
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
          (fun t => -(taylorSum n t - Real.exp (-t))) hzpos hcont
          (fun t _ => hderiv t)
        have ihc := ih hc.1.le
        have hφ0 : φ 0 = 0 := by simp [hφ, taylorSum_at_zero]
        have hz0 : z ≠ 0 := ne_of_gt hzpos
        rw [hφ0] at hslope
        simp only [sub_zero] at hslope
        have h3 : (-(taylorSum n c - Real.exp (-c))) * z = φ z :=
          (eq_div_iff hz0).mp hslope
        have hφz : φ z = -z * (taylorSum n c - Real.exp (-c)) := by
          calc φ z = (-(taylorSum n c - Real.exp (-c))) * z := h3.symm
            _ = -z * (taylorSum n c - Real.exp (-c)) := by ring
        have hgoal : (-1 : ℝ) ^ (n + 1) * φ z =
            z * ((-1 : ℝ) ^ n * (taylorSum n c - Real.exp (-c))) := by
          rw [hφz, pow_succ]; ring
        rw [hgoal]
        exact mul_nonneg hz ihc

/-- The degree 18 Taylor polynomial bounds `exp (-z)` from above. -/
theorem exp_neg_le_taylorSum_eighteen {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ taylorSum 18 z := by
  have h := nonneg_signed_taylorSum_sub_exp 18 hz
  norm_num at h
  linarith

/-- The degree 19 Taylor polynomial bounds `exp (-z)` from below. -/
theorem taylorSum_nineteen_le_exp_neg {z : ℝ} (hz : 0 ≤ z) :
    taylorSum 19 z ≤ Real.exp (-z) := by
  have h := nonneg_signed_taylorSum_sub_exp 19 hz
  norm_num at h
  linarith

/-- Lower exponential bound from `exponential_bounds` in `local_bounds.py`:
the maximum of zero and the degree 19 Taylor sum. -/
noncomputable def expLow (z : ℝ) : ℝ := max 0 (taylorSum 19 z)

/-- Upper exponential bound from `exponential_bounds` in `local_bounds.py`:
the degree 18 Taylor sum. -/
noncomputable def expHigh (z : ℝ) : ℝ := taylorSum 18 z

theorem expLow_le_exp_neg {z : ℝ} (hz : 0 ≤ z) :
    expLow z ≤ Real.exp (-z) := by
  unfold expLow
  exact max_le (Real.exp_nonneg _) (taylorSum_nineteen_le_exp_neg hz)

theorem exp_neg_le_expHigh {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ expHigh z :=
  exp_neg_le_taylorSum_eighteen hz

theorem expLow_nonneg (z : ℝ) : 0 ≤ expLow z :=
  le_max_left _ _

theorem expHigh_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ expHigh z :=
  (Real.exp_nonneg _).trans (exp_neg_le_expHigh hz)

theorem expLow_le_expHigh {z : ℝ} (hz : 0 ≤ z) :
    expLow z ≤ expHigh z :=
  (expLow_le_exp_neg hz).trans (exp_neg_le_expHigh hz)

/-- The natural floor of a real square root is the natural square root of
the natural floor of its radicand. -/
theorem natFloor_sqrt_eq_nat_sqrt_natFloor {x : ℝ} (hx : 0 ≤ x) :
    ⌊Real.sqrt x⌋₊ = Nat.sqrt ⌊x⌋₊ := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg x)]
  have h1 : ((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) ^ 2 ≤ x := by
    calc ((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) ^ 2
        = (((Nat.sqrt ⌊x⌋₊) ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.sqrt_le' ⌊x⌋₊
      _ ≤ x := Nat.floor_le hx
  have h2 : x < (((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) + 1) ^ 2 := by
    have hnat : ⌊x⌋₊ < (Nat.sqrt ⌊x⌋₊).succ ^ 2 := Nat.lt_succ_sqrt' _
    calc x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      _ ≤ ((((Nat.sqrt ⌊x⌋₊).succ ^ 2 : ℕ)) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hnat
      _ = (((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) + 1) ^ 2 := by
          rw [Nat.cast_pow, Nat.cast_succ]
  refine ⟨(Real.le_sqrt (Nat.cast_nonneg _) hx).mpr h1, ?_⟩
  calc Real.sqrt x
      < Real.sqrt ((((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) + 1) ^ 2) :=
        Real.sqrt_lt_sqrt hx h2
    _ = ((Nat.sqrt ⌊x⌋₊ : ℕ) : ℝ) + 1 := Real.sqrt_sq (by positivity)

/-- For a nonnegative rational `q`, the natural floor of `q * s ^ 2` is the
integer division appearing in `density_bounds` in `local_bounds.py`. -/
theorem natFloor_rat_mul_nat_sq {q : ℚ} (hq : 0 ≤ q) (s : ℕ) :
    ⌊(q : ℝ) * (s : ℝ) ^ 2⌋₊ = q.num.toNat * s ^ 2 / q.den := by
  have hdpos : 0 < q.den := q.den_pos
  have hqnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hnum : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hqnum]
  have hcast : (q : ℝ) = ((q.num.toNat : ℕ) : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, ← hnum]
  have hnonneg : 0 ≤ (q : ℝ) * (s : ℝ) ^ 2 :=
    mul_nonneg (Rat.cast_nonneg.mpr hq) (by positivity)
  have hA : (q : ℝ) * (s : ℝ) ^ 2 =
      (((q.num.toNat * s ^ 2 : ℕ)) : ℝ) / (q.den : ℝ) := by
    rw [hcast]; push_cast; ring
  rw [Nat.floor_eq_iff hnonneg]
  refine ⟨?_, ?_⟩
  · rw [hA, le_div_iff₀ (by exact_mod_cast hdpos : (0 : ℝ) < q.den)]
    exact_mod_cast Nat.div_mul_le_self (q.num.toNat * s ^ 2) q.den
  · rw [hA, div_lt_iff₀ (by exact_mod_cast hdpos : (0 : ℝ) < q.den)]
    have hnat : q.num.toNat * s ^ 2 <
        (q.num.toNat * s ^ 2 / q.den + 1) * q.den := by
      have h2 := Nat.mod_lt (q.num.toNat * s ^ 2) hdpos
      have h3 := Nat.div_add_mod (q.num.toNat * s ^ 2) q.den
      have h4 : (q.num.toNat * s ^ 2 / q.den + 1) * q.den =
          q.den * (q.num.toNat * s ^ 2 / q.den) + q.den := by ring
      omega
    exact_mod_cast hnat

/-- Integer square-root floor equivalence for a nonnegative rational input:
scaling the real square root by `2 ^ m` and taking the natural floor agrees
with the integer square root used in `density_bounds`. -/
theorem floor_sqrt_rat_mul_pow_eq_nat_sqrt {q : ℚ} (hq : 0 ≤ q) (m : ℕ) :
    ⌊Real.sqrt (q : ℝ) * (2 : ℝ) ^ m⌋₊ =
      Nat.sqrt (q.num.toNat * (2 ^ m) ^ 2 / q.den) := by
  have hsqrt : Real.sqrt (q : ℝ) * (2 : ℝ) ^ m =
      Real.sqrt ((q : ℝ) * (((2 ^ m : ℕ)) : ℝ) ^ 2) := by
    calc Real.sqrt (q : ℝ) * (2 : ℝ) ^ m
        = Real.sqrt (q : ℝ) * Real.sqrt ((((2 ^ m : ℕ)) : ℝ) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]; norm_cast
      _ = Real.sqrt ((q : ℝ) * (((2 ^ m : ℕ)) : ℝ) ^ 2) :=
          (Real.sqrt_mul (Rat.cast_nonneg.mpr hq) _).symm
  rw [hsqrt,
    natFloor_sqrt_eq_nat_sqrt_natFloor
      (mul_nonneg (Rat.cast_nonneg.mpr hq) (by positivity)),
    natFloor_rat_mul_nat_sq hq (2 ^ m)]

/-- The scaled integer `σ = ⌊√v * 2 ^ 48⌋₊` from `density_bounds`. -/
noncomputable def scaledSigma (v : ℝ) : ℕ :=
  ⌊Real.sqrt v * (2 ^ 48 : ℝ)⌋₊

theorem scaledSigma_le {v : ℝ} :
    ((scaledSigma v : ℕ) : ℝ) ≤ Real.sqrt v * (2 ^ 48 : ℝ) :=
  Nat.floor_le (mul_nonneg (Real.sqrt_nonneg v) (by norm_num))

theorem lt_scaledSigma_add_one {v : ℝ} :
    Real.sqrt v * (2 ^ 48 : ℝ) < ((scaledSigma v : ℕ) : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem scaledSigma_pos_of_one_le {v : ℝ}
    (h : 1 ≤ Real.sqrt v * (2 ^ 48 : ℝ)) : 0 < scaledSigma v :=
  Nat.floor_pos.mpr h

/-- For a nonnegative rational variance, `scaledSigma` is the integer
square root computed in `density_bounds`. -/
theorem scaledSigma_rat {q : ℚ} (hq : 0 ≤ q) :
    scaledSigma (q : ℝ) = Nat.sqrt (q.num.toNat * (2 ^ 48) ^ 2 / q.den) :=
  floor_sqrt_rat_mul_pow_eq_nat_sqrt hq 48

private lemma scaled_mul_inv_sqrt_mul {v : ℝ} :
    (2 ^ 48 : ℝ) * (Real.sqrt v * (2 ^ 48 : ℝ))⁻¹ = (Real.sqrt v)⁻¹ := by
  rw [mul_inv]
  calc (2 ^ 48 : ℝ) * ((Real.sqrt v)⁻¹ * (2 ^ 48 : ℝ)⁻¹)
      = (Real.sqrt v)⁻¹ * ((2 ^ 48 : ℝ) * (2 ^ 48 : ℝ)⁻¹) := by ring
    _ = (Real.sqrt v)⁻¹ := by
        rw [mul_inv_cancel₀ (by norm_num : (2 ^ 48 : ℝ) ≠ 0), mul_one]

/-- Upper scaled reciprocal bound: `1 / √v ≤ 2 ^ 48 / σ` when `σ` does not
exceed `√v * 2 ^ 48`. -/
theorem inv_sqrt_le_scaled_div {v : ℝ} {σ : ℕ} (hv : 0 < v) (hσ : 0 < σ)
    (hle : ((σ : ℕ) : ℝ) ≤ Real.sqrt v * (2 ^ 48 : ℝ)) :
    (Real.sqrt v)⁻¹ ≤ (2 ^ 48 : ℝ) / ((σ : ℕ) : ℝ) := by
  have hS : (0 : ℝ) < 2 ^ 48 := by norm_num
  have hσr : (0 : ℝ) < ((σ : ℕ) : ℝ) := by exact_mod_cast hσ
  have hinv : (Real.sqrt v * (2 ^ 48 : ℝ))⁻¹ ≤ (((σ : ℕ) : ℝ))⁻¹ :=
    inv_anti₀ hσr hle
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have heq : (Real.sqrt v)⁻¹ =
      (2 ^ 48 : ℝ) * (Real.sqrt v * (2 ^ 48 : ℝ))⁻¹ := by
    rw [mul_inv]; field_simp [hs.ne']
  calc (Real.sqrt v)⁻¹
      = (2 ^ 48 : ℝ) * (Real.sqrt v * (2 ^ 48 : ℝ))⁻¹ := heq
    _ ≤ (2 ^ 48 : ℝ) * (((σ : ℕ) : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hS.le
    _ = (2 ^ 48 : ℝ) / ((σ : ℕ) : ℝ) := by rw [div_eq_mul_inv]

/-- Lower scaled reciprocal bound: `2 ^ 48 / (σ + 1) ≤ 1 / √v` when
`√v * 2 ^ 48 < σ + 1`. -/
theorem scaled_div_add_one_le_inv_sqrt {v : ℝ} {σ : ℕ} (hv : 0 < v)
    (hlt : Real.sqrt v * (2 ^ 48 : ℝ) < ((σ : ℕ) : ℝ) + 1) :
    (2 ^ 48 : ℝ) / (((σ : ℕ) : ℝ) + 1) ≤ (Real.sqrt v)⁻¹ := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hS : (0 : ℝ) < 2 ^ 48 := by norm_num
  have hinv : (((σ : ℕ) : ℝ) + 1)⁻¹ ≤ (Real.sqrt v * (2 ^ 48 : ℝ))⁻¹ :=
    inv_anti₀ (mul_pos hs hS) hlt.le
  calc (2 ^ 48 : ℝ) / (((σ : ℕ) : ℝ) + 1)
      = (2 ^ 48 : ℝ) * (((σ : ℕ) : ℝ) + 1)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (2 ^ 48 : ℝ) * (Real.sqrt v * (2 ^ 48 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hS.le
    _ = (Real.sqrt v)⁻¹ := scaled_mul_inv_sqrt_mul

theorem inv_sqrt_le_scaled_div_scaledSigma {v : ℝ} (hv : 0 < v)
    (hσ : 0 < scaledSigma v) :
    (Real.sqrt v)⁻¹ ≤ (2 ^ 48 : ℝ) / ((scaledSigma v : ℕ) : ℝ) :=
  inv_sqrt_le_scaled_div hv hσ scaledSigma_le

theorem scaled_div_scaledSigma_add_one_le_inv_sqrt {v : ℝ} (hv : 0 < v) :
    (2 ^ 48 : ℝ) / (((scaledSigma v : ℕ) : ℝ) + 1) ≤ (Real.sqrt v)⁻¹ :=
  scaled_div_add_one_le_inv_sqrt hv lt_scaledSigma_add_one

/-- Final density interval: a nonnegative quantity `P` within `error` of
`exp (-z) / √v` lies between the directed rounding bounds obtained from
`expLow`, `expHigh`, and the scaled reciprocal square-root bounds. -/
theorem density_interval {P z v error : ℝ} {σ : ℕ}
    (hz : 0 ≤ z) (hv : 0 < v) (hσ : 0 < σ)
    (hle : ((σ : ℕ) : ℝ) ≤ Real.sqrt v * (2 ^ 48 : ℝ))
    (hlt : Real.sqrt v * (2 ^ 48 : ℝ) < ((σ : ℕ) : ℝ) + 1)
    (hPnn : 0 ≤ P)
    (hP : |P - Real.exp (-z) / Real.sqrt v| ≤ error) :
    max 0 (expLow z * (2 ^ 48 : ℝ) / (((σ : ℕ) : ℝ) + 1) - error) ≤ P ∧
      P ≤ expHigh z * (2 ^ 48 : ℝ) / ((σ : ℕ) : ℝ) + error := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hP
  have htarget_low :
      expLow z * (2 ^ 48 : ℝ) / (((σ : ℕ) : ℝ) + 1) ≤
        Real.exp (-z) / Real.sqrt v := by
    have hprod : expLow z * ((2 ^ 48 : ℝ) / (((σ : ℕ) : ℝ) + 1)) ≤
        Real.exp (-z) * (Real.sqrt v)⁻¹ :=
      mul_le_mul (expLow_le_exp_neg hz)
        (scaled_div_add_one_le_inv_sqrt hv hlt)
        (by positivity) (Real.exp_nonneg _)
    calc expLow z * (2 ^ 48 : ℝ) / (((σ : ℕ) : ℝ) + 1)
        = expLow z * ((2 ^ 48 : ℝ) / (((σ : ℕ) : ℝ) + 1)) := by
          rw [mul_div_assoc]
      _ ≤ Real.exp (-z) * (Real.sqrt v)⁻¹ := hprod
      _ = Real.exp (-z) / Real.sqrt v := by rw [div_eq_mul_inv]
  have htarget_high :
      Real.exp (-z) / Real.sqrt v ≤
        expHigh z * (2 ^ 48 : ℝ) / ((σ : ℕ) : ℝ) := by
    have hprod : Real.exp (-z) * (Real.sqrt v)⁻¹ ≤
        expHigh z * ((2 ^ 48 : ℝ) / ((σ : ℕ) : ℝ)) :=
      mul_le_mul (exp_neg_le_expHigh hz)
        (inv_sqrt_le_scaled_div hv hσ hle)
        (inv_nonneg.mpr (Real.sqrt_nonneg v)) (expHigh_nonneg hz)
    calc Real.exp (-z) / Real.sqrt v
        = Real.exp (-z) * (Real.sqrt v)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ expHigh z * ((2 ^ 48 : ℝ) / ((σ : ℕ) : ℝ)) := hprod
      _ = expHigh z * (2 ^ 48 : ℝ) / ((σ : ℕ) : ℝ) := by
          rw [mul_div_assoc]
  constructor
  · exact max_le hPnn (by linarith [htarget_low, hlo])
  · linarith [htarget_high, hhi]

/-- The final density interval with `σ = scaledSigma v`. -/
theorem density_interval_scaledSigma {P z v error : ℝ}
    (hz : 0 ≤ z) (hv : 0 < v) (hσ : 0 < scaledSigma v)
    (hPnn : 0 ≤ P)
    (hP : |P - Real.exp (-z) / Real.sqrt v| ≤ error) :
    max 0 (expLow z * (2 ^ 48 : ℝ) /
      (((scaledSigma v : ℕ) : ℝ) + 1) - error) ≤ P ∧
      P ≤ expHigh z * (2 ^ 48 : ℝ) / ((scaledSigma v : ℕ) : ℝ) + error :=
  density_interval hz hv hσ scaledSigma_le
    (lt_scaledSigma_add_one (v := v)) hPnn hP

/-- The final density interval for a positive rational variance, with the
integer square root in the denominators as in `density_bounds`. -/
theorem density_interval_rat {P z error : ℝ} {q : ℚ}
    (hz : 0 ≤ z) (hq : 0 < q) (hσ : 0 < scaledSigma (q : ℝ))
    (hPnn : 0 ≤ P)
    (hP : |P - Real.exp (-z) / Real.sqrt (q : ℝ)| ≤ error) :
    max 0 (expLow z * (2 ^ 48 : ℝ) /
      (((Nat.sqrt (q.num.toNat * (2 ^ 48) ^ 2 / q.den) : ℕ) : ℝ) + 1)
        - error) ≤ P ∧
      P ≤ expHigh z * (2 ^ 48 : ℝ) /
        ((Nat.sqrt (q.num.toNat * (2 ^ 48) ^ 2 / q.den) : ℕ) : ℝ) + error := by
  have h := density_interval_scaledSigma hz (by exact_mod_cast hq) hσ hPnn hP
  rw [scaledSigma_rat hq.le] at h
  exact h

end DominationUnimodality.LocalLimit
