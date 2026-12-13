module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bernstein's inequality for finite independent choices. The bound is
rounded upwards by the same rational function used in verify.py. -/

@[expose] public section

namespace DominationUnimodality.Bernstein
open Finset

theorem factorial_bound (n : ℕ) : 2 * 3^n ≤ (n+2).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, Nat.factorial_succ (n+2), mul_comm (n+2+1)]
    exact Nat.mul_le_mul ih (by omega)

theorem exp_bound {x r : ℝ} (hx : |x| ≤ r) (hr : r < 3) :
    Real.exp x ≤ 1 + x + x^2 / (2*(1-r/3)) := by
  have hr0 := (abs_nonneg x).trans hx
  have h := (hasSum_nat_add_iff' 2).mpr (NormedSpace.expSeries_div_hasSum_exp x)
  rw [← Real.exp_eq_exp_ℝ] at h
  have g := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ r/3)
    (by linarith : r/3 < 1)).mul_left (x^2/2)
  have term (n : ℕ) : x^(n+2) / (n+2).factorial ≤ (x^2/2) * (r/3)^n := by
    have d : (2:ℝ)*3^n ≤ (n+2).factorial := by exact_mod_cast factorial_bound n
    calc
      _ ≤ |x^(n+2)| / (n+2).factorial :=
        div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ x^2*r^n / (2*3^n) := by
        rw [abs_pow,pow_add,mul_comm (|x|^n),sq_abs]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg x) hx n) (sq_nonneg x)) (by positivity) d
      _ = _ := by rw [div_pow]; ring
  have cmp := h.summable.tsum_le_tsum term g.summable
  rw [h.tsum_eq,g.tsum_eq] at cmp
  norm_num [Finset.sum_range_succ] at cmp
  rw [div_mul_eq_div_div, div_eq_mul_inv (x^2/2)]
  linarith

theorem single_mgf {Ω : Type*} [Fintype Ω] (p X : Ω → ℝ) {w s : ℝ}
    (p0 : ∀ a, 0 ≤ p a) (one : ∑ a, p a = 1) (mean : ∑ a, p a * X a = 0)
    (bound : ∀ a, |X a| ≤ w) (s0 : 0 ≤ s) (small : s*w < 3) :
    ∑ a, p a * Real.exp (s*X a) ≤
      Real.exp ((s^2 / (2*(1-s*w/3))) * ∑ a, p a * (X a)^2) := by
  let c := s^2 / (2*(1-s*w/3))
  calc
    _ ≤ ∑ a, (p a + s*(p a*X a) + c*(p a*(X a)^2)) := by
      apply sum_le_sum
      intro a _
      have h : |s*X a| ≤ s*w := by
        rw [abs_mul,abs_of_nonneg s0]
        exact mul_le_mul_of_nonneg_left (bound a) s0
      refine (mul_le_mul_of_nonneg_left (exp_bound h small) (p0 a)).trans_eq ?_
      unfold c
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,one,mean,mul_zero,add_zero,add_comm]
      exact Real.add_one_le_exp _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

def probability (p : ∀ i, Ω i → ℝ) (a : ∀ i, Ω i) : ℝ := ∏ i, p i (a i)
def total (X : ∀ i, Ω i → ℝ) (a : ∀ i, Ω i) : ℝ := ∑ i, X i (a i)
def variance (p X : ∀ i, Ω i → ℝ) := ∑ i, ∑ a, p i a * (X i a)^2

theorem product_mgf (p X : ∀ i, Ω i → ℝ) {w s : ℝ}
    (p0 : ∀ i a, 0 ≤ p i a) (one : ∀ i, ∑ a, p i a = 1)
    (mean : ∀ i, ∑ a, p i a * X i a = 0)
    (bound : ∀ i a, |X i a| ≤ w) (s0 : 0 ≤ s) (small : s*w < 3) :
    ∑ a, probability p a * Real.exp (s * total X a) ≤
      Real.exp ((s^2/(2*(1-s*w/3))) * variance p X) := by
  unfold probability total variance
  simp_rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => p i a * Real.exp (s*X i a))]
  exact prod_le_prod₀ (fun i _ => sum_nonneg fun a _ =>
    mul_nonneg (p0 i a) (Real.exp_nonneg _)) fun i _ =>
      by simpa only [Finset.mul_sum, Real.exp_sum] using single_mgf (p i) (X i) (p0 i) (one i) (mean i) (bound i) s0 small

theorem upper_tail (p X : ∀ i, Ω i → ℝ) {w u : ℝ}
    (p0 : ∀ i a, 0 ≤ p i a) (one : ∀ i, ∑ a, p i a = 1)
    (mean : ∀ i, ∑ a, p i a * X i a = 0)
    (bound : ∀ i a, |X i a| ≤ w) (w0 : 0 ≤ w) (u0 : 0 ≤ u)
    (var : 0 < variance p X) :
    ∑ a ∈ univ.filter (fun a => u ≤ total X a), probability p a ≤
      Real.exp (-(u^2/(2*(variance p X+w*u/3)))) := by
  let V := variance p X
  let D := V + w*u/3
  let s := u/D
  have hV : 0 < V := var
  have hD : 0 < D := by unfold D; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have small : s*w < 3 := by
    rw [show s*w = u*w/D by unfold s; ring,div_lt_iff₀ hD]
    unfold D
    linarith
  have pn (a : ∀ i, Ω i) : 0 ≤ probability p a :=
    prod_nonneg fun i _ => p0 i (a i)
  have den : 1-s*w/3 = V/D := by
    unfold s
    field_simp
    unfold D
    ring
  have ex : -(u^2/(2*D)) + s*u = (s^2/(2*(1-s*w/3))) * V := by
    rw [den]
    unfold s
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (Real.exp_pos (s*u))
  rw [← Real.exp_add,ex,sum_mul]
  refine le_trans ?_ (product_mgf p X p0 one mean bound hs small)
  refine le_trans (sum_le_sum (g:=fun a => probability p a * Real.exp (s*total X a)) ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ =>
      mul_nonneg (pn a) (Real.exp_nonneg _)))
  intro a ha
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp ha).2 hs)) (pn a)

theorem rational_tail {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ 1 / (1+z/32)^32 := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h : (1+z/32)^32 ≤ Real.exp (z/32)^32 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (z/32)]) _
  rwa [← Real.exp_nat_mul,show (↑(32:ℕ):ℝ) * (z/32) = z by push_cast; ring] at h

theorem two_sided (p X : ∀ i, Ω i → ℝ) {w u : ℝ}
    (p0 : ∀ i a, 0 ≤ p i a) (one : ∀ i, ∑ a, p i a = 1)
    (mean : ∀ i, ∑ a, p i a * X i a = 0)
    (bound : ∀ i a, |X i a| ≤ w) (w0 : 0 ≤ w) (u0 : 0 ≤ u)
    (var : 0 < variance p X) :
    ∑ a ∈ univ.filter (fun a => u ≤ |total X a|), probability p a ≤
      2 * (1 / (1 + (u^2/(2*(variance p X+w*u/3)))/32)^32) := by
  classical
  let Y := fun i a => -X i a
  have vy : variance p Y = variance p X := by simp [Y,variance]
  have low := upper_tail p Y p0 one (fun i => by
    simp [Y,Finset.sum_neg_distrib,mean i]) (fun i a => by simpa [Y] using bound i a)
    w0 u0 (by rwa [vy])
  rw [vy] at low
  have high := upper_tail p X p0 one mean bound w0 u0 var
  let s := univ.filter (fun a => u ≤ total X a)
  let t := univ.filter (fun a => u ≤ total Y a)
  have eq : univ.filter (fun a => u ≤ |total X a|) = s ∪ t := by
    ext a
    have neg : total Y a = -total X a := by simp [total,Y]
    simp only [s,t,mem_union,mem_filter,mem_univ,true_and,neg,le_abs]
  have zero : 0 ≤ ∑ a ∈ s ∩ t, probability p a :=
    sum_nonneg fun a _ => prod_nonneg fun i _ => p0 i (a i)
  rw [eq,two_mul]
  have step := sum_union_inter (s₁:=s) (s₂:=t) (f:=probability p)
  have up := rational_tail (by positivity : 0 ≤ u^2/(2*(variance p X+w*u/3)))
  exact (le_add_of_nonneg_right zero).trans
    (step.le.trans (add_le_add (high.trans up) (low.trans up)))

end DominationUnimodality.Bernstein
