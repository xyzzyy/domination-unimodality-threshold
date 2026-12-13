module

public import DominationUnimodality.GridIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The relative masses in the two supplemental window certificates. -/

@[expose] public section

namespace DominationUnimodality.GridBall.Family

open Finset Polynomial
set_option synthInstance.maxSize 1024

noncomputable def ratio (f : Family) : ℝ :=
  (2^f.p * (1 - (1/2:ℝ)^f.b)^f.q)^f.m

def ratioBall (f : Family) : GridBall :=
  (((integer 2).power f.p).times (((integer 1).minus (half.power f.b)).power f.q)).power f.m

theorem ratio_covers (f : Family) : f.ratioBall.Covers (f.ratio : ℂ) := by
  have h := (((integer_covers 2).power f.p).times
    ((one_covers.minus (half_covers.power f.b)).power f.q)).power f.m
  simpa [ratioBall, ratio] using h

def intervalError (f : Family) (r : Request) (w : ℕ) :=
  (f.tailBall r.N (r.t+1)).times (integer w)

def lowerInterval (f : Family) (r : Request) (w k : ℕ) : ℤ :=
  (f.intervalAverage w r.N r.t k).lower - (f.intervalError r w).upper -
    (f.intervalAliases w r.T r.N k).upper

def upperInterval (f : Family) (r : Request) (w k : ℕ) : ℤ :=
  (f.intervalAverage w r.N r.t k).upper + (f.intervalError r w).upper

noncomputable def intervalMass (f : Family) (w k : ℕ) : ℝ :=
  f.scaled (∑ i ∈ Icc (k+1-w) k, f.target.coeff i : ℕ)

theorem intervalBounds (f : Family) (r : Request) (w k : ℕ)
    (hm : 2 ≤ f.m) (hp : 0 < f.p) (hq : 0 < f.q) (total : f.ordinary = false)
    (ht : 2*(r.t+1) ≤ r.N) (hT : 0 < r.T) (hw : w ≤ k+1) :
    (f.lowerInterval r w k : ℝ) ≤ f.intervalMass w k * scale ∧
    f.intervalMass w k * scale ≤ (f.upperInterval r w k : ℝ) := by
  have hn : 0 < r.N := by omega
  have model := f.model hm hp hq ht
  have eq : f.target = f.poly := by
    ext i
    have h := model.lower i
    simp only [loss,total, Bool.false_and, Bool.false_eq_true, ite_false,add_zero] at h
    exact le_antisymm (model.upper i) (by exact_mod_cast h)
  have ha := arg_ge_one hT
  have hr : 1 ≤ (arg r.T)^2 := one_le_pow₀ ha
  have hs : 0 < (arg r.T)⁻¹^2 := by have := lt_of_lt_of_le zero_lt_one ha; positivity
  have hs' : (arg r.T)⁻¹^2 ≤ 1 := by
    rw [inv_pow]; exact inv_le_one_of_one_le₀ hr
  have tail := model.tail.mul hn (intervalPoly w)
  have mass : (intervalPoly w).eval 1 = w := by simp [intervalPoly, eval_finsetSum]
  rw [mass] at tail
  have h := tail.bounds hn k hr hs hs'
  have h1 := (f.intervalAverage_covers ht w k).re_bounds
  have h2 := (f.intervalAliases_covers w hT r.N k).re_bounds.2
  have wi : (integer w).Covers (↑(w:ℝ) : ℂ) := by simpa using integer_covers w
  have h3 := ((f.tailBall_covers hn (r.t+1) hq).rtimes wi).re_bounds.2
  rw [← scaled_mul] at h3
  simp only [Complex.ofReal_re] at h1 h2 h3
  unfold lowerInterval upperInterval intervalError intervalMass
  rw [eq, ← intervalCoeff _ _ _ hw]
  simp only [Int.cast_add, Int.cast_sub]
  have increase : Monotone (fun x => f.scaled x * scale) :=
    fun _ _ e => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right e (by positivity))
      scale_pos_real.le
  have lo := increase h.1
  have hi := increase h.2
  simp only [scaled, sub_div, add_div, sub_mul, add_mul] at lo hi h1 h2 h3 ⊢
  constructor <;> linarith only [lo,hi,h1.1,h1.2,h2,h3]

def checkIntervals (f : Family) (r : Request) (w L U : ℕ) : Bool :=
  decide (scale ≤ f.ratioBall.lower ∧
    (L:ℤ) * f.ratioBall.upper ≤ 1000000 * f.lowerInterval r w r.i ∧
    1000000 * f.upperInterval r w r.j ≤ (U:ℤ) * f.ratioBall.lower ∧
    (L:ℤ) * f.ratioBall.upper ≤ 1000000 * f.lowerInterval r w r.k)

structure IntervalEstimate (f : Family) (w i j k L U : ℕ) : Prop where
  larger : 1 ≤ f.ratio
  left : L * f.ratio ≤ 1000000 * f.intervalMass w i
  middle : 1000000 * f.intervalMass w j ≤ U * f.ratio
  right : L * f.ratio ≤ 1000000 * f.intervalMass w k

theorem intervalEstimate (f : Family) (r : Request) (w L U : ℕ)
    (hm : 2 ≤ f.m) (hp : 0 < f.p) (hq : 0 < f.q) (total : f.ordinary = false)
    (ht : 2*(r.t+1) ≤ r.N) (hT : 0 < r.T)
    (hi : w ≤ r.i+1) (hj : w ≤ r.j+1) (hk : w ≤ r.k+1)
    (check : f.checkIntervals r w L U = true) :
    f.IntervalEstimate w r.i r.j r.k L U := by
  obtain ⟨ab,l,m,h⟩ := of_decide_eq_true check
  have a := f.ratio_covers.re_bounds
  simp only [Complex.ofReal_re] at a
  have bounds := fun k => f.intervalBounds r w k hm hp hq total ht hT
  have outer (k : ℕ) (hw : w ≤ k+1)
      (le : (L:ℤ) * f.ratioBall.upper ≤ 1000000 * f.lowerInterval r w k) :
      L * f.ratio ≤ 1000000 * f.intervalMass w k := by
    apply le_of_mul_le_mul_right _ scale_pos_real
    rw [mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left a.2 (Nat.cast_nonneg L)).trans
      (le_trans (by exact_mod_cast le) (mul_le_mul_of_nonneg_left (bounds k hw).1 (by norm_num)))
  refine ⟨?_,outer _ hi l,?_,outer _ hk h⟩
  · apply le_of_mul_le_mul_right _ scale_pos_real
    rw [one_mul]
    exact le_trans (by exact_mod_cast ab) a.1
  · apply le_of_mul_le_mul_right _ scale_pos_real
    rw [mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (bounds _ hj).2 (by norm_num : (0:ℝ) ≤ 1000000)).trans
      (le_trans (by exact_mod_cast m) (mul_le_mul_of_nonneg_left a.1 (Nat.cast_nonneg U)))

end DominationUnimodality.GridBall.Family
