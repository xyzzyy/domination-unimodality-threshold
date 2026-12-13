module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Complex balls for the grid certificates. All three integer coordinates
have the same fixed binary scale. No floating-point operation is needed. -/

@[expose] public section

namespace DominationUnimodality

structure GridBall where
  x : ℤ
  y : ℤ
  rad : ℤ
  deriving Repr

namespace GridBall

def scale : ℤ := 2^160

theorem scale_pos : 0 < scale := by norm_num [scale]
theorem scale_pos_real : (0 : ℝ) < scale := by exact_mod_cast scale_pos

noncomputable def vec (x y : ℤ) : ℂ := x + y * Complex.I

/-- The error is measured in units of 1/scale. -/
def Covers (a : GridBall) (z : ℂ) : Prop :=
  ‖z * scale - vec a.x a.y‖ ≤ (a.rad : ℝ)

def integer (n : ℤ) : GridBall := ⟨scale*n, 0, 0⟩

def fraction (p q : ℤ) : GridBall := ⟨(scale*p)/q, 0, 1⟩

def plus (a b : GridBall) : GridBall := ⟨a.x+b.x, a.y+b.y, a.rad+b.rad⟩

def minus (a b : GridBall) : GridBall := ⟨a.x-b.x, a.y-b.y, a.rad+b.rad⟩

def rotate (a : GridBall) : GridBall := ⟨-a.y, a.x, a.rad⟩

def weight (a : GridBall) : ℤ := |a.x| + |a.y|

def error (a b : GridBall) : ℤ :=
  a.rad * b.rad + a.rad * b.weight + b.rad * a.weight

def times (a b : GridBall) : GridBall :=
  ⟨(a.x*b.x - a.y*b.y)/scale, (a.x*b.y + a.y*b.x)/scale, error a b / scale + 3⟩

def upper (a : GridBall) : ℤ := a.x + a.rad
def lower (a : GridBall) : ℤ := a.x - a.rad

theorem Covers.rad_nonneg {a : GridBall} {z : ℂ} (h : a.Covers z) : 0 ≤ (a.rad : ℝ) :=
  (norm_nonneg _).trans h

theorem Covers.re_bounds {a : GridBall} {z : ℂ} (h : a.Covers z) :
    (a.lower : ℝ) ≤ z.re * scale ∧ z.re * scale ≤ (a.upper : ℝ) := by
  have e := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  simp [vec] at e
  simp only [lower, upper, Int.cast_add, Int.cast_sub]
  constructor <;> linarith

theorem integer_covers (n : ℤ) : (integer n).Covers (n : ℂ) := by
  simp [Covers, integer, vec, mul_comm]

private theorem round_bound (p : ℤ) {q : ℤ} (hq : 0 < q) :
    ‖(p : ℂ) - (↑(p/q) : ℂ) * q‖ ≤ (q : ℝ) := by
  have h : (p : ℂ) - (↑(p/q) : ℂ) * q = ↑(p%q) := by
    exact_mod_cast (show p - p / q * q = p % q by have := Int.emod_add_ediv_mul p q; omega)
  rw [h, Complex.norm_intCast, abs_of_nonneg (show 0 ≤ (↑(p%q) : ℝ) by
    exact_mod_cast Int.emod_nonneg p hq.ne')]
  exact_mod_cast (Int.emod_lt_of_pos p hq).le

theorem fraction_covers (p : ℤ) {q : ℤ} (hq : 0 < q) :
    (fraction p q).Covers ((p : ℂ) / q) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have nq : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [Covers, fraction, vec, Int.cast_zero, zero_mul, add_zero, Int.cast_one]
  apply le_of_mul_le_mul_right _ hq'
  rw [one_mul, ← show ‖(q : ℂ)‖ = (q : ℝ) by
    rw [Complex.norm_intCast, abs_of_pos hq']] -- multiply the norm by q
  rw [← norm_mul, sub_mul, mul_right_comm, div_mul_cancel₀ _ nq, mul_comm (p : ℂ)]
  simpa only [Int.cast_mul, Complex.norm_intCast, abs_of_pos hq'] using
    round_bound (scale*p) hq

variable {a b : GridBall} {z w : ℂ}

theorem Covers.plus (ha : a.Covers z) (hb : b.Covers w) :
    (a.plus b).Covers (z+w) := by
  unfold Covers at *
  simp only [GridBall.plus, Int.cast_add]
  rw [show (z+w) * scale - vec (a.x+b.x) (a.y+b.y) =
    (z*scale - vec a.x a.y) + (w*scale - vec b.x b.y) by unfold vec; push_cast; ring]
  exact (norm_add_le _ _).trans (add_le_add ha hb)

theorem Covers.minus (ha : a.Covers z) (hb : b.Covers w) :
    (a.minus b).Covers (z-w) := by
  unfold Covers at *
  simp only [GridBall.minus, Int.cast_add]
  rw [show (z-w) * scale - vec (a.x-b.x) (a.y-b.y) =
    (z*scale - vec a.x a.y) - (w*scale - vec b.x b.y) by unfold vec; push_cast; ring]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

theorem Covers.rotate (ha : a.Covers z) : a.rotate.Covers (z * Complex.I) := by
  unfold Covers at *
  dsimp only [GridBall.rotate]
  rw [show z * Complex.I * scale - vec (-a.y) a.x =
    (z * scale - vec a.x a.y) * Complex.I by
      unfold vec; push_cast; ring_nf; simp [Complex.I_sq],
    norm_mul, Complex.norm_I, mul_one]
  exact ha

theorem vec_weight (a : GridBall) : ‖vec a.x a.y‖ ≤ (a.weight : ℝ) := by
  unfold vec weight
  refine (norm_add_le _ _).trans ?_
  simp [Complex.norm_intCast]

private theorem rounding (p q : ℤ) :
    ‖vec p q - vec (p/scale) (q/scale) * scale‖ ≤ 2 * (scale : ℝ) := by
  rw [show vec p q - vec (p/scale) (q/scale) * scale =
    ((p:ℂ) - ↑(p/scale) * scale) + ((q:ℂ) - ↑(q/scale) * scale) * Complex.I by
      unfold vec; ring, two_mul]
  refine (norm_add_le _ _).trans (add_le_add (round_bound p scale_pos) ?_)
  rw [norm_mul, Complex.norm_I, mul_one]
  exact round_bound q scale_pos

private theorem product_error (ha : a.Covers z) (hb : b.Covers w) :
    ‖(z * scale) * (w * scale) - vec a.x a.y * vec b.x b.y‖ ≤ (error a b : ℝ) := by
  let A := vec a.x a.y
  let B := vec b.x b.y
  rw [show z * scale * (w * scale) - A * B =
    (z * scale - A) * (w * scale - B) + (z * scale - A) * B + (w * scale - B) * A by ring]
  unfold error
  push_cast
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) ha.rad_nonneg
  · rw [norm_mul]; exact mul_le_mul ha (vec_weight b) (norm_nonneg _) ha.rad_nonneg
  · rw [norm_mul]; exact mul_le_mul hb (vec_weight a) (norm_nonneg _) hb.rad_nonneg

theorem Covers.times (ha : a.Covers z) (hb : b.Covers w) :
    (a.times b).Covers (z*w) := by
  have h := product_error ha hb
  let p := a.x*b.x - a.y*b.y
  let q := a.x*b.y + a.y*b.x
  have mul : vec a.x a.y * vec b.x b.y = vec p q := by
    unfold vec p q
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [mul] at h
  unfold Covers
  dsimp only [GridBall.times]
  apply le_of_mul_le_mul_right _ scale_pos_real
  have sn : ‖(scale : ℂ)‖ = (scale : ℝ) := by
    rw [Complex.norm_intCast, abs_of_pos scale_pos_real]
  have e : (error a b : ℝ) ≤ (↑(error a b / scale) + 1 : ℝ) * scale := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (error a b) scale_pos).le
  calc
    _ = ‖(z * scale) * (w * scale) - vec (p/scale) (q/scale) * scale‖ := by
      rw [← sn, ← norm_mul, sub_mul]
      congr 2
      ring
    _ ≤ (error a b : ℝ) + 2 * scale :=
      (norm_sub_le_norm_sub_add_norm_sub _ (vec p q) _).trans (add_le_add h (rounding p q))
    _ ≤ _ := by push_cast; linarith


def power (a : GridBall) (n : ℕ) : GridBall :=
  if h : n = 0 then integer 1
  else
    let b := power a (n / 2)
    let c := b.times b
    if n % 2 = 0 then c else c.times a
termination_by n
decreasing_by omega

theorem Covers.power (ha : a.Covers z) (n : ℕ) : (a.power n).Covers (z^n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [GridBall.power]
    split
    · next hn => simpa [hn] using integer_covers 1
    · next hn =>
      have h := ih (n/2) (by omega)
      have sq := h.times h
      dsimp only
      split
      · next he =>
        rw [← pow_add, show n/2+n/2 = n by omega] at sq
        exact sq
      · next ho =>
        have hp := sq.times ha
        rw [← pow_add, ← pow_succ, show n/2+n/2+1 = n by omega] at hp
        exact hp

/-- Account for an analytic approximation error in addition to integer rounding. -/
def widen (a : GridBall) (r : ℤ) : GridBall := ⟨a.x, a.y, a.rad+r⟩

theorem Covers.widen (ha : a.Covers z) {r : ℤ} (h : ‖w-z‖ * scale ≤ (r : ℝ)) :
    (a.widen r).Covers w := by
  have sn : ‖(scale : ℂ)‖ = (scale : ℝ) := by
    rw [Complex.norm_intCast, abs_of_pos scale_pos_real]
  unfold Covers
  simp only [GridBall.widen, Int.cast_add]
  rw [add_comm (a.rad : ℝ)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z * scale) _).trans (add_le_add ?_ ha)
  rwa [← sub_mul, norm_mul, sn]

theorem zero_covers : (integer 0).Covers 0 := by simpa using integer_covers 0
theorem one_covers : (integer 1).Covers 1 := by simpa using integer_covers 1

end GridBall
end DominationUnimodality
