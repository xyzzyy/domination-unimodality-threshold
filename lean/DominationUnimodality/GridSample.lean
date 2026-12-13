module

public import DominationUnimodality.GridTransfer
public import DominationUnimodality.GridRootBall
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Evaluate each positive frequency once, then reuse it at the three ranks. -/

@[expose] public section

namespace DominationUnimodality.GridBall

open scoped ComplexConjugate
open Finset Polynomial

def reflect (x : GridBall) : GridBall := ⟨x.x, -x.y, x.rad⟩

theorem Covers.reflect {a : GridBall} {z : ℂ} (ha : a.Covers z) :
    a.reflect.Covers (conj z) := by
  have h : ‖conj (z * scale - vec a.x a.y)‖ ≤ (a.rad : ℝ) := by
    rw [Complex.norm_conj]
    exact ha
  simpa [Covers, GridBall.reflect, vec, map_sub, map_mul, Complex.conj_I] using h

def realPart (a : GridBall) : GridBall := ⟨a.x, 0, a.rad⟩

theorem Covers.realPart {a : GridBall} {z : ℂ} (ha : a.Covers z) :
    a.realPart.Covers (z.re : ℂ) := by
  have h := (Complex.abs_re_le_norm _).trans ha
  have eq : (z.re : ℂ) * scale - vec a.realPart.x a.realPart.y =
      ↑(z * scale - vec a.x a.y).re := by simp [vec, GridBall.realPart]
  unfold Covers
  rw [eq, Complex.norm_real, Real.norm_eq_abs]
  exact h

theorem Covers.inverse {a : GridBall} {z : ℂ} (ha : a.Covers z) (unit : ‖z‖ = 1) :
    a.reflect.Covers z⁻¹ := by
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have eq : conj z = z⁻¹ := by
    apply mul_left_cancel₀ nz
    rw [mul_inv_cancel₀ nz, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]
    norm_num
  rw [← eq]
  exact ha.reflect

/-- Adjust the exponent that was extracted from all the bundles. -/
def shift (a v : GridBall) (d k : ℕ) : GridBall :=
  if d ≤ 2*k then v.power (2*k-d) else a.power (d-2*k)

theorem shift_covers {a v : GridBall} {w : ℂ} (ha : a.Covers w) (hv : v.Covers w⁻¹)
    (nz : w ≠ 0) (d k : ℕ) :
    (shift a v d k).Covers (w^d / (w^2)^k) := by
  unfold shift
  rw [← pow_mul]
  split
  · next h =>
    rw [show w^(2*k) = w^d*w^(2*k-d) by rw [← pow_add, Nat.add_sub_of_le h],
      ← div_div, div_self (pow_ne_zero _ nz), one_div, ← inv_pow]
    exact hv.power _
  · next h =>
    rw [div_eq_mul_inv, ← pow_sub₀ _ nz (by omega : 2*k ≤ d)]
    exact ha.power _

namespace Family

def point (f : Family) (a v : GridBall) : GridBall :=
  f.evaluate (a.power 2) v

def weighted (f : Family) (a v value : GridBall) (k : ℕ) : GridBall :=
  (value.times (shift a v f.degree k)).realPart

noncomputable def scaled (f : Family) (y : ℝ) : ℝ := y / 2^f.degree

theorem weighted_covers (f : Family) {a v : GridBall} {w : ℂ}
    (ha : a.Covers w) (hv : v.Covers w⁻¹) (nz : w ≠ 0) (k : ℕ) :
    (f.weighted a v (f.point a v) k).Covers
      (f.scaled (ev (w^2) f.poly / (w^2)^k).re : ℂ) := by
  have h := (f.evaluate_covers (ha.power 2) hv).times (shift_covers ha hv nz f.degree k)
  have eq : ev (w^2) f.poly * (w⁻¹/2)^f.degree * (w^f.degree / (w^2)^k) =
      (ev (w^2) f.poly / (w^2)^k) / (2:ℂ)^f.degree := by
    rw [div_pow, inv_pow]
    field_simp
  rw [eq] at h
  have re (z : ℂ) : (z / (2:ℂ)^f.degree).re = f.scaled z.re := by
    unfold scaled
    rw [← Complex.div_ofReal_re]
    push_cast
    rfl
  rw [← re]
  exact h.realPart

def sampleTable (f : Family) (N t : ℕ) : Vector (GridBall × GridBall) t :=
  let root := halfRoot N
  Vector.ofFn fun j =>
    let a := root.power j.val
    (a, f.point a a.reflect)

def sample (f : Family) {t : ℕ} (table : Vector (GridBall × GridBall) t) (k : ℕ)
    (j : Fin t) : GridBall :=
  let pair := table[j.val]
  f.weighted pair.1 pair.1.reflect pair.2 k

theorem sample_covers (f : Family) {N : ℕ} (hn : 0 < N) (t k : ℕ) (j : Fin t) :
    (f.sample (f.sampleTable N t) k j).Covers
      (f.scaled (rootSample f.poly (gridRoot N) k j.val) : ℂ) := by
  let w := Complex.exp ((Real.pi:ℂ) * Complex.I / N)
  have unit : ‖w^j.val‖ = 1 := by
    have h : w = Complex.exp (↑(Real.pi / N : ℝ) * Complex.I) := by
      unfold w
      push_cast
      rw [div_mul_eq_mul_div]
    rw [h, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
  have a := (halfRoot_covers hn).power j.val
  have nz : w^j.val ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have res := f.weighted_covers a (a.inverse unit) nz k
  have eq : (w^j.val)^2 = (gridRoot N)^j.val := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← halfRoot_sq]
  dsimp [w] at eq
  rw [eq] at res
  simpa only [sample, sampleTable, Vector.getElem_ofFn, Fin.eta, rootSample, ev,
    coe_eval₂RingHom] using res


private theorem opposite (P : ℕ[X]) {N j : ℕ} (hn : 0 < N) (hj : j ≤ N) (k : ℕ) :
    rootSample P (gridRoot N) k (N-j) = rootSample P (gridRoot N) k j := by
  have hz := gridRoot_primitive hn
  have unit : ‖gridRoot N ^ j‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hn.ne', one_pow]
  have neg : gridRoot N ^ (N-j) = conj (gridRoot N ^ j) := by
    apply mul_left_cancel₀ (pow_ne_zero j (hz.ne_zero hn.ne'))
    rw [← pow_add, Nat.add_sub_of_le hj, hz.pow_eq_one, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, unit]
    norm_num
  have evconj (z : ℂ) : P.eval₂ (Nat.castRingHom ℂ) (conj z) =
      conj (P.eval₂ (Nat.castRingHom ℂ) z) := by
    simp [eval₂_eq_sum, Polynomial.sum, map_sum]
  unfold rootSample
  rw [neg, evconj, ← map_pow, ← map_div₀, Complex.conj_re]

theorem grid_sum {N t : ℕ} (ht : 2*(t+1) ≤ N) (P : ℕ[X]) (k : ℕ) :
    ∑ j ∈ gridSamples N (t+1), rootSample P (gridRoot N) k j =
      rootSample P (gridRoot N) k 0 +
        2 * ∑ i ∈ range t, rootSample P (gridRoot N) k (i+1) := by
  let g (i : ℕ) := N-(i+1)
  have shape : gridSamples N (t+1) = range (t+1) ∪ (range t).image g := by
    ext j
    simp only [gridSamples, mem_filter, mem_range, mem_union, mem_image, g]
    constructor
    · intro h
      by_cases low : j < t+1
      · exact Or.inl low
      · exact Or.inr ⟨N-j-1, by omega, by omega⟩
    · rintro (low | ⟨i, hi, rfl⟩) <;> omega
  have disjoint : Disjoint (range (t+1)) ((range t).image g) := by
    apply disjoint_left.mpr
    intro j hj h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    simp only [mem_range, g] at hj hi
    omega
  have inj : Set.InjOn g (range t : Finset ℕ) := by
    intro i hi j hj eq
    simp only [mem_coe, mem_range, g] at hi hj eq
    omega
  rw [shape, sum_union disjoint, sum_image inj, sum_range_succ']
  have eq : (∑ i ∈ range t, rootSample P (gridRoot N) k (g i)) =
      ∑ i ∈ range t, rootSample P (gridRoot N) k (i+1) :=
    sum_congr rfl fun i hi => opposite P (by omega) (by have := mem_range.mp hi; omega) k
  rw [eq]
  ring

def average (f : Family) (N t : ℕ) (table : Vector (GridBall × GridBall) (t+1)) (k : ℕ) :
    GridBall :=
  let atZero := f.sample table k 0
  let positive := sum t fun i => f.sample table k i.succ
  (atZero.plus (positive.plus positive)).times (fraction 1 N)

theorem average_covers (f : Family) {N t : ℕ} (ht : 2*(t+1) ≤ N) (k : ℕ) :
    (f.average N t (f.sampleTable N (t+1)) k).Covers
      (f.scaled (gridAverage f.poly N (t+1) k) : ℂ) := by
  have hn : 0 < N := by omega
  let g (j : ℕ) := rootSample f.poly (gridRoot N) k j
  let a := f.sample (f.sampleTable N (t+1)) k
  have h : (sum t fun i => a i.succ).Covers (↑(∑ j ∈ range t, g (j+1)) / (2 : ℂ)^f.degree) := by
    rw [Complex.ofReal_sum, Finset.sum_div, ← Fin.sum_univ_eq_sum_range
      (fun j => (g (j+1) : ℂ) / (2:ℂ)^f.degree)]
    refine sum_covers _ _ fun i => ?_
    simpa only [scaled, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, Fin.val_succ]
      using f.sample_covers hn (t+1) k i.succ
  have factor : (fraction 1 N).Covers ((1 : ℂ)/N) := by
    simpa using fraction_covers 1 (show (0:ℤ) < N by exact_mod_cast hn)
  have hz := f.sample_covers hn (t+1) k 0
  have res := (hz.plus (h.plus h)).times factor
  unfold gridAverage
  rw [grid_sum ht]
  unfold scaled at res ⊢
  push_cast at res ⊢
  unfold average
  dsimp only [a, g, Fin.val_zero] at res
  convert res using 1
  ring

end Family
end DominationUnimodality.GridBall
