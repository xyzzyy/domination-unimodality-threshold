module

public import DominationUnimodality.ConditionalCounts
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Mean and variance under independent uniform choices from two finite families. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {Ω Ξ : Type*}

theorem countMean_add (s : Finset Ω) (f g : Ω → ℝ) :
    countMean s (fun x => f x + g x) = countMean s f + countMean s g := by
  simp only [countMean, sum_add_distrib, add_div]

theorem countMean_const_mul (s : Finset Ω) (c : ℝ) (f : Ω → ℝ) :
    countMean s (fun x => c * f x) = c * countMean s f := by
  simp only [countMean]
  rw [← mul_sum, mul_div_assoc]

theorem countMean_const (s : Finset Ω) (present : s.Nonempty) (c : ℝ) :
    countMean s (fun _ => c) = c := by
  have nz : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr present).ne'
  rw [countMean, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ nz]

theorem countMean_center (s : Finset Ω) (present : s.Nonempty) (f : Ω → ℝ) :
    countMean s (fun x => f x - countMean s f) = 0 := by
  simp only [sub_eq_add_neg, countMean_add, countMean_const s present, add_neg_cancel]

theorem countMean_product (s : Finset Ω) (t : Finset Ξ) (f : Ω → Ξ → ℝ) :
    countMean (s ×ˢ t) (fun x => f x.1 x.2) =
      countMean s (fun x => countMean t (f x)) := by
  simp only [countMean, card_product, Nat.cast_mul, sum_product, ← sum_div, div_div, mul_comm]

theorem countMean_pair_sum (s : Finset Ω) (t : Finset Ξ) (s0 : s.Nonempty) (t0 : t.Nonempty)
    (f : Ω → ℝ) (g : Ξ → ℝ) :
    countMean (s ×ˢ t) (fun x => f x.1 + g x.2) = countMean s f + countMean t g := by
  rw [countMean_product s t (fun x y => f x + g y)]
  simp only [countMean_add, countMean_const _ s0, countMean_const _ t0]

theorem countSecondMoment_pair_sum (s : Finset Ω) (t : Finset Ξ) (s0 : s.Nonempty) (t0 : t.Nonempty)
    (f : Ω → ℝ) (g : Ξ → ℝ) :
    countSecondMoment (s ×ˢ t) (fun x => f x.1 + g x.2) (countMean s f + countMean t g) =
      countSecondMoment s f (countMean s f) + countSecondMoment t g (countMean t g) := by
  let μ := countMean s f
  let ν := countMean t g
  have y0 := countMean_center t t0 g
  change countSecondMoment (s ×ˢ t) (fun x => f x.1 + g x.2) (μ + ν) = _
  unfold countSecondMoment
  rw [countMean_product s t (fun x y => (f x + g y - (μ+ν))^2)]
  have inner (x : Ω) :
      countMean t (fun y => (f x + g y - (μ+ν))^2) =
        (f x-μ)^2 + countMean t (fun y => (g y-ν)^2) := by
    have term (y : Ξ) : (f x + g y - (μ+ν))^2 =
        ((f x-μ)^2 + (g y-ν)^2) + (2*(f x-μ))*(g y-ν) := by ring
    simp_rw [term]
    rw [countMean_add, countMean_add, countMean_const t t0, countMean_const_mul]
    change _ + (2*(f x-μ))*countMean t (fun y => g y - countMean t g) = _
    rw [y0, mul_zero, add_zero]
  simp_rw [inner]
  rw [countMean_add, countMean_const s s0]

end DominationUnimodality
