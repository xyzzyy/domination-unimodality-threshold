module

public import DominationUnimodality.GridCheck
public import DominationUnimodality.WindowValley
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Sum a whole interval of coefficients by multiplying the polynomial by
a finite geometric series. Binary splitting keeps the work logarithmic
in the interval length, even at the sample z = 1. -/

@[expose] public section

namespace DominationUnimodality.GridBall
open Finset Polynomial

def geometric (a : GridBall) (n : ℕ) : GridBall :=
  if h : n = 0 then integer 0
  else
    let y := geometric a (n/2)
    let z := y.times ((integer 1).plus (a.power (n/2)))
    if n % 2 = 0 then z else z.plus (a.power (n-1))
termination_by n
decreasing_by omega

theorem Covers.geometric {a : GridBall} {z : ℂ} (ha : a.Covers z) (n : ℕ) :
    (a.geometric n).Covers (∑ i ∈ range n, z^i) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [GridBall.geometric]
    split
    · next hn => simpa [hn] using zero_covers
    · have h := (ih (n/2) (by omega)).times (one_covers.plus (ha.power (n/2)))
      have eq (m : ℕ) : (∑ i ∈ range m, z^i) * (1+z^m) = ∑ i ∈ range (m+m), z^i := by
        rw [sum_range_add, mul_add, mul_one, Finset.sum_mul]
        exact congrArg _ (sum_congr rfl fun i _ => by rw [pow_add, mul_comm])
      rw [eq] at h
      dsimp only
      split
      · rwa [show n/2+n/2 = n by omega] at h
      · have hh := h.plus (ha.power (n-1))
        rwa [show n/2+n/2 = n-1 by omega, ← sum_range_succ, show n-1+1 = n by omega] at hh

noncomputable def intervalPoly (w : ℕ) : ℕ[X] := ∑ i ∈ range w, X^i

theorem intervalCoeff (P : ℕ[X]) (k w : ℕ) (hw : w ≤ k+1) :
    (P * intervalPoly w).coeff k = ∑ i ∈ Icc (k+1-w) k, P.coeff i := by
  unfold intervalPoly
  rw [Finset.mul_sum, finsetSum_coeff]
  refine sum_bij' (fun i _ => k-i) (fun i _ => k-i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range, mem_Icc] at *
    omega
  · intro i hi
    simp only [mem_range, mem_Icc] at *
    omega
  · intro i hi
    have := mem_range.mp hi
    omega
  · intro i hi
    have := mem_Icc.mp hi
    omega
  · intro i hi
    have := mem_range.mp hi
    exact coeff_mul_X_pow' _ _ _ |>.trans (ite_eq_left (by omega))

namespace Family

def intervalPoint (f : Family) (w : ℕ) (a v : GridBall) :=
  (f.point a v).times ((a.power 2).geometric w)

theorem intervalWeighted (f : Family) (w : ℕ) {a v : GridBall} {z : ℂ}
    (ha : a.Covers z) (hv : v.Covers z⁻¹) (nz : z ≠ 0) (k : ℕ) :
    (f.weighted a v (f.intervalPoint w a v) k).Covers
      (f.scaled (ev (z^2) (f.poly * intervalPoly w) / (z^2)^k).re : ℂ) := by
  have h := ((f.evaluate_covers (ha.power 2) hv).times
    ((ha.power 2).geometric w)).times (shift_covers ha hv nz f.degree k)
  have eq : ev (z^2) f.poly * (z⁻¹/2)^f.degree * (∑ i ∈ range w, (z^2)^i) *
      (z^f.degree / (z^2)^k) = (ev (z^2) (f.poly * intervalPoly w) / (z^2)^k) /
      (2:ℂ)^f.degree := by
    rw [map_mul, intervalPoly, map_sum, div_pow, inv_pow]
    simp only [map_pow, ev, coe_eval₂RingHom, eval₂_X]
    field_simp
  rw [eq] at h
  have re (y : ℂ) : (y / (2:ℂ)^f.degree).re = f.scaled y.re := by
    unfold scaled
    rw [← Complex.div_ofReal_re]
    push_cast
    rfl
  rw [← re]
  exact h.realPart

def intervalSample (f : Family) (w N k j : ℕ) :=
  let a := (halfRoot N).power j
  f.weighted a a.reflect (f.intervalPoint w a a.reflect) k

theorem intervalSample_covers (f : Family) {N : ℕ} (hn : 0 < N) (w k j : ℕ) :
    (f.intervalSample w N k j).Covers
      (f.scaled (rootSample (f.poly * intervalPoly w) (gridRoot N) k j) : ℂ) := by
  let z := Complex.exp ((Real.pi:ℂ) * Complex.I / N)
  have unit : ‖z^j‖ = 1 := by
    have h : z = Complex.exp (↑(Real.pi / N : ℝ) * Complex.I) := by
      unfold z
      push_cast
      rw [div_mul_eq_mul_div]
    rw [h, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
  have a := (halfRoot_covers hn).power j
  have nz : z^j ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have res := f.intervalWeighted w a (a.inverse unit) nz k
  have eq : (z^j)^2 = (gridRoot N)^j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← halfRoot_sq]
  dsimp [z] at eq
  rw [eq] at res
  exact res

def intervalAverage (f : Family) (w N t k : ℕ) : GridBall :=
  let atZero := f.intervalSample w N k 0
  let positive := sum t fun i => f.intervalSample w N k (i.val+1)
  (atZero.plus (positive.plus positive)).times (fraction 1 N)

theorem intervalAverage_covers (f : Family) {N t : ℕ} (ht : 2*(t+1) ≤ N) (w k : ℕ) :
    (f.intervalAverage w N t k).Covers
      (f.scaled (gridAverage (f.poly * intervalPoly w) N (t+1) k) : ℂ) := by
  have hn : 0 < N := by omega
  let g (j : ℕ) := rootSample (f.poly * intervalPoly w) (gridRoot N) k j
  have h : (sum t fun i => f.intervalSample w N k (i.val+1)).Covers
      (↑(∑ j ∈ range t, g (j+1)) / (2 : ℂ)^f.degree) := by
    rw [Complex.ofReal_sum, Finset.sum_div, ← Fin.sum_univ_eq_sum_range
      (fun j => (g (j+1) : ℂ) / (2:ℂ)^f.degree)]
    refine sum_covers _ _ fun i => ?_
    simpa only [scaled, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
      using f.intervalSample_covers hn w k (i.val+1)
  have factor : (fraction 1 N).Covers ((1 : ℂ)/N) := by
    simpa using fraction_covers 1 (show (0:ℤ) < N by exact_mod_cast hn)
  have res := ((f.intervalSample_covers hn w k 0).plus (h.plus h)).times factor
  unfold gridAverage
  rw [grid_sum ht]
  unfold scaled at res ⊢
  push_cast at res ⊢
  unfold intervalAverage
  dsimp only [g] at res
  convert res using 1
  ring

theorem intervalPositive (f : Family) (wlen : ℕ) {a v : GridBall} {w : ℝ}
    (ha : a.Covers (w : ℂ)) (hv : v.Covers (w : ℂ)⁻¹) (nz : w ≠ 0) (k : ℕ) :
    (f.weighted a v (f.intervalPoint wlen a v) k).Covers
      (f.scaled (value (f.poly * intervalPoly wlen) (w^2) / (w^2)^k) : ℂ) := by
  have h := f.intervalWeighted wlen ha hv (by exact_mod_cast nz) k
  rw [← Complex.ofReal_pow, ev_real, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    Complex.ofReal_re] at h
  exact h

def intervalAliases (f : Family) (wlen : ℕ) (T N k : ℕ) : GridBall :=
  let a := argBall T
  let v := invArgBall T
  (f.weighted a v (f.intervalPoint wlen a v) (k+N)).plus (f.weighted v a (f.intervalPoint wlen v a) (k-N))

theorem intervalAliases_covers (f : Family) (wlen : ℕ) {T : ℕ} (ht : 0 < T) (N k : ℕ) :
    (f.intervalAliases wlen T N k).Covers
      (f.scaled (aliasBound (f.poly * intervalPoly wlen) N k ((arg T)^2) ((arg T)⁻¹^2)) : ℂ) := by
  have pos : 0 < arg T := lt_of_lt_of_le zero_lt_one (arg_ge_one ht)
  have hp := f.intervalPositive wlen (arg_covers ht) (invArg_covers T) pos.ne' (k+N)
  have hv : (invArgBall T).Covers (↑((arg T)⁻¹) : ℂ) := by
    rw [Complex.ofReal_inv]; exact invArg_covers T
  have ha : (argBall T).Covers (↑((arg T)⁻¹) : ℂ)⁻¹ := by
    rw [Complex.ofReal_inv, inv_inv]; exact arg_covers ht
  have hm := f.intervalPositive wlen hv ha (inv_ne_zero pos.ne') (k-N)
  simpa only [intervalAliases, scaled, aliasBound, value, add_div, Complex.ofReal_add] using hp.plus hm

end Family
end DominationUnimodality.GridBall
