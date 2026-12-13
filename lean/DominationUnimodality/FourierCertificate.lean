module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Coefficient certificates from a truncated roots-of-unity sum.
Positive real evaluations control both tails of the alias sum. -/

@[expose] public section

namespace DominationUnimodality

open Finset Polynomial

variable {N : ℕ} {z : ℂ}

private theorem root_filter (hn : 0 < N) (hz : IsPrimitiveRoot z N) (l k : ℕ) :
    ∑ j ∈ range N, (z ^ j) ^ l / (z ^ j) ^ k =
      if z ^ l = z ^ k then (N : ℂ) else 0 := by
  have nz := hz.ne_zero hn.ne'
  simp_rw [← pow_mul, Nat.mul_comm _ l, Nat.mul_comm _ k, pow_mul, ← div_pow]
  split
  · next h => simp [h, div_self (pow_ne_zero k nz)]
  · next h =>
    have hne : z ^ l / z ^ k ≠ 1 := by
      simpa [div_eq_iff (pow_ne_zero k nz)] using h
    have hp : (z ^ l / z ^ k) ^ N = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm l N, Nat.mul_comm k N,
        pow_mul, pow_mul, hz.pow_eq_one, one_pow, one_pow, div_one]
    rw [geom_sum_eq hne, hp, sub_self, zero_div]

/-- The real part of a single weighted sample. -/
noncomputable def rootSample (P : ℕ[X]) (z : ℂ) (k j : ℕ) : ℝ :=
  (P.eval₂ (Nat.castRingHom ℂ) (z ^ j) / (z ^ j) ^ k).re

/-- The full sum counts exactly the coefficients whose exponents have the
same power of the primitive root as the target exponent. -/
theorem rootSample_sum (P : ℕ[X]) (hn : 0 < N) (hz : IsPrimitiveRoot z N) (k : ℕ) :
    ∑ j ∈ range N, rootSample P z k j =
      (N : ℝ) * ∑ l ∈ P.support, if z ^ l = z ^ k then (P.coeff l : ℝ) else 0 := by
  classical
  have h : (∑ j ∈ range N, P.eval₂ (Nat.castRingHom ℂ) (z^j) / (z^j)^k) =
      (N : ℂ) * ∑ l ∈ P.support, if z^l = z^k then (P.coeff l : ℂ) else 0 := by
    simp only [eval₂_eq_sum, Polynomial.sum, Nat.coe_castRingHom, Finset.sum_div]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp_rw [mul_div_assoc, ← mul_sum, root_filter hn hz]
    split <;> simp [mul_comm]
  simpa [rootSample, Complex.re_sum, apply_ite Complex.re] using congrArg Complex.re h

private theorem root_gap (hn : 0 < N) (hz : IsPrimitiveRoot z N) {k l : ℕ}
    (hlt : k < l) (he : z ^ l = z ^ k) : k + N ≤ l := by
  have hpow : z ^ (l-k) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero k (hz.ne_zero hn.ne'))
    rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, he]
  have := Nat.le_of_dvd (by omega : 0 < l - k) (hz.dvd_of_pow_eq_one _ hpow)
  omega

/-- Bounds for aliases to the left and right of the requested coefficient.
The two evaluation points can be rational and need not be reciprocals. -/
noncomputable def aliasBound (P : ℕ[X]) (N k : ℕ) (r s : ℝ) : ℝ :=
  P.eval₂ (Nat.castRingHom ℝ) r / r ^ (k + N) +
  P.eval₂ (Nat.castRingHom ℝ) s / s ^ (k - N)

theorem root_alias_bounds (P : ℕ[X]) (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    (k : ℕ) {r s : ℝ} (hr : 1 ≤ r) (hs : 0 < s) (hs' : s ≤ 1) :
    let A := ∑ l ∈ P.support, if z^l = z^k then (P.coeff l : ℝ) else 0
    (P.coeff k : ℝ) ≤ A ∧ A ≤ P.coeff k + aliasBound P N k r s := by
  classical
  have target : (∑ l ∈ P.support, if l = k then (P.coeff l : ℝ) else 0) =
      (P.coeff k : ℝ) := by
    by_cases h : P.coeff k = 0 <;> simp [mem_support_iff, h]
  have rp : 0 < r := by linarith
  constructor
  · rw [← target]
    refine sum_le_sum fun l _ => ?_
    by_cases h : l = k
    · simp [h]
    · simp only [ite_eq_right h]
      split <;> positivity
  · unfold aliasBound
    rw [← target]
    simp only [eval₂_eq_sum, Polynomial.sum, Nat.coe_castRingHom, Finset.sum_div,
      ← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    have c : 0 ≤ (P.coeff l : ℝ) := by positivity
    by_cases e : z ^ l = z ^ k
    · rw [ite_eq_left e]
      rcases lt_trichotomy k l with h|h|h
      · have bound : (P.coeff l : ℝ) ≤ P.coeff l * r^l / r^(k+N) := by
          rw [le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (root_gap hn hz h e)) c
        rw [ite_eq_right h.ne', zero_add]
        exact bound.trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_left h.symm]
        exact le_add_of_nonneg_right (by positivity)
      · have gap := root_gap hn hz h e.symm
        have bound : (P.coeff l : ℝ) ≤ P.coeff l * s^l / s^(k-N) := by
          rw [le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hs' (by omega)) c
        rw [ite_eq_right h.ne, zero_add]
        exact bound.trans (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right e]
      split <;> positivity

/-- A bound on each omitted evaluation controls the error in the average.
There is no need to bound the polynomial on the arcs between sample points. -/
theorem truncated_root_bounds (P : ℕ[X]) (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    (k : ℕ) {r s : ℝ} (hr : 1 ≤ r) (hs : 0 < s) (hs' : s ≤ 1)
    (J : Finset ℕ) (sub : J ⊆ range N) {err : ℝ} (nonneg : 0 ≤ err)
    (tail : ∀ j ∈ range N, j ∉ J → ‖P.eval₂ (Nat.castRingHom ℂ) (z^j)‖ ≤ err) :
    let B := (∑ j ∈ J, rootSample P z k j) / (N : ℝ)
    B - err - aliasBound P N k r s ≤ P.coeff k ∧ (P.coeff k : ℝ) ≤ B + err := by
  classical
  have unit := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hn.ne'
  have omitted : |∑ j ∈ range N \ J, rootSample P z k j| ≤ (N : ℝ) * err := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _j ∈ range N \ J, err := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj, hj'⟩ := mem_sdiff.mp hj
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_div, norm_pow, norm_pow, unit, one_pow, one_pow, div_one]
        exact tail j hj hj'
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ nonneg
        exact_mod_cast (card_le_card (sdiff_subset (s := range N) (t := J))).trans_eq
          (card_range N)
  have both := sum_sdiff sub (f := rootSample P z k)
  rw [rootSample_sum P hn hz k] at both
  have e := abs_le.mp omitted
  have np : 0 < (N : ℝ) := by exact_mod_cast hn
  have low := mul_le_mul_of_nonneg_left (root_alias_bounds P hn hz k hr hs hs').1 np.le
  have high := mul_le_mul_of_nonneg_left (root_alias_bounds P hn hz k hr hs hs').2 np.le
  dsimp only
  constructor
  · rw [sub_le_iff_le_add, sub_le_iff_le_add, div_le_iff₀ np]
    linarith only [high, both, e.1]
  · rw [← sub_le_iff_le_add, le_div_iff₀ np]
    linarith only [low, both, e.2]

/-- The unit-circle norm cannot exceed the sum of the coefficients. -/
theorem eval₂_norm_le_mass (P : ℕ[X]) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖P.eval₂ (Nat.castRingHom ℂ) w‖ ≤ (Nat.cast (P.eval 1) : ℝ) := by
  simp only [eval₂_eq_sum, eval_eq_sum, Polynomial.sum, Nat.coe_castRingHom,
    one_pow, mul_one, Nat.cast_sum]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hw]

/-- Free binary choices suppress the omitted frequencies by a power of
the normalized factor. This also applies to a product with anchor choices. -/
theorem eval₂_norm_free_choices (P : ℕ[X]) (c : ℕ) {w : ℂ} (hw : ‖w‖ = 1)
    {u : ℝ} (hu : ‖1 + w‖ ≤ 2 * u) :
    ‖(P * (1 + X)^c).eval₂ (Nat.castRingHom ℂ) w‖ ≤
      (Nat.cast ((P * (1 + X)^c).eval 1) : ℝ) * u^c := by
  simp only [eval₂_mul, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, norm_mul, norm_pow,
    eval_mul, eval_pow, eval_add, eval_X, eval_one, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, mul_assoc, ← mul_pow]
  exact mul_le_mul (eval₂_norm_le_mass P hw) (pow_le_pow_left₀ (norm_nonneg _) hu _)
    (by positivity) (by positivity)

/-- Split a sum into terms with at least h free choices and the rest.
In the second group bound each term by its mass, at most 2^h.
For ordinary domination the index set consists of all variable selections. -/
theorem eval₂_norm_forced_choices {ι : Type*} (S : Finset ι) (offset free : ι → ℕ)
    (h : ℕ) {w : ℂ} (hw : ‖w‖ = 1) {u : ℝ} (hu : ‖1 + w‖ ≤ 2 * u) (hu' : u ≤ 1) :
    let P : ℕ[X] := ∑ i ∈ S, X^(offset i) * (1 + X)^(free i)
    ‖P.eval₂ (Nat.castRingHom ℂ) w‖ ≤ (Nat.cast (P.eval 1) : ℝ) * u^h + S.card * (2 : ℝ)^h := by
  have up : 0 ≤ u := by linarith [norm_nonneg (1+w)]
  let F (i : ι) : ℕ[X] := X^(offset i) * (1 + X)^(free i)
  change ‖(∑ i ∈ S, F i).eval₂ _ w‖ ≤ (Nat.cast ((∑ i ∈ S, F i).eval 1) : ℝ) * _ + _
  rw [eval₂_finsetSum, eval_finsetSum, Nat.cast_sum, sum_mul]
  have const : (S.card : ℝ) * 2^h = ∑ _i ∈ S, (2 : ℝ)^h := by simp
  rw [const, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases many : h ≤ free i
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (eval₂_norm_free_choices (X^(offset i)) (free i) hw hu).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one up hu' many) (by positivity))
  · refine le_add_of_nonneg_of_le (by positivity) ((eval₂_norm_le_mass (F i) hw).trans ?_)
    simp only [F, eval_mul, eval_pow, eval_X, eval_add, eval_one, one_pow, one_mul,
      Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

open Real

/-- Sample j is the j-th power of this root. -/
noncomputable def gridRoot (N : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / N)

/-- Include both signs of the frequencies strictly below t. -/
def gridSamples (N t : ℕ) : Finset ℕ :=
  (range N).filter fun j => j < t ∨ N < j + t

/-- A rational upper bound on the normalized free-choice factor. -/
noncomputable def gridDecay (N t : ℕ) : ℝ := 1 - 2 * ((t : ℝ) / N)^2

theorem gridRoot_primitive (hn : 0 < N) : IsPrimitiveRoot (gridRoot N) N :=
  Complex.isPrimitiveRoot_exp N hn.ne'

theorem gridRoot_norm_add (N j : ℕ) :
    ‖1 + gridRoot N ^ j‖ = 2 * |Real.cos (π * j / N)| := by
  let x : ℝ := π * j / N
  have h : 1 + gridRoot N ^ j =
      Complex.exp (x * Complex.I) * (2 * (Real.cos x : ℂ)) := by
    rw [Complex.ofReal_cos, Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add,
      show (x : ℂ) * Complex.I + -↑x * Complex.I = 0 by ring, Complex.exp_zero, add_comm]
    unfold gridRoot
    rw [← Complex.exp_nat_mul]
    congr 2
    dsimp [x]
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]

/-- For every omitted frequency the same rational factor applies.
The estimate uses cos x ≤ 1 - 2 x² / π² at the nearer endpoint. -/
theorem gridRoot_omitted (hn : 0 < N) {j t : ℕ} (hj : j ∈ range N)
    (out : j ∉ gridSamples N t) : ‖1 + gridRoot N ^ j‖ ≤ 2 * gridDecay N t := by
  have jr := mem_range.mp hj
  simp only [gridSamples, mem_filter, hj, true_and, not_or, not_lt] at out
  have np : 0 < (N : ℝ) := by exact_mod_cast hn
  have lo : (t : ℝ) ≤ j := by exact_mod_cast out.1
  have hi : (j : ℝ) + t ≤ N := by exact_mod_cast out.2
  let x : ℝ := π * j / N
  let a : ℝ := π * t / N
  have ha : 0 ≤ a := by unfold a; positivity
  have hax : a ≤ x := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left lo Real.pi_pos.le) np.le
  have hxa : x + a ≤ π := by
    unfold x a
    rw [← add_div, ← mul_add, div_le_iff₀ np]
    exact mul_le_mul_of_nonneg_left hi Real.pi_pos.le
  have hbound : Real.cos a ≤ gridDecay N t := by
    have h := Real.cos_le_one_sub_mul_cos_sq (show |a| ≤ π by rw [abs_of_nonneg ha]; linarith)
    refine h.trans_eq ?_
    unfold a gridDecay
    field_simp
  rw [gridRoot_norm_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change |Real.cos x| ≤ _
  rw [abs_le]
  constructor
  · have h := Real.cos_le_cos_of_nonneg_of_le_pi ha (show π - x ≤ π by linarith)
      (show a ≤ π - x by linarith)
    rw [Real.cos_pi_sub] at h
    linarith
  · exact (Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith) hax).trans hbound

/-- The certificate uses a fixed list of samples for all target coefficients. -/
noncomputable def gridAverage (P : ℕ[X]) (N t k : ℕ) : ℝ :=
  (∑ j ∈ gridSamples N t, rootSample P (gridRoot N) k j) / (N : ℝ)

/-- Uniform suppression of all omitted samples. -/
def GridTail (P : ℕ[X]) (N t : ℕ) (err : ℝ) : Prop :=
  0 ≤ err ∧ ∀ j ∈ range N, j ∉ gridSamples N t →
    ‖P.eval₂ (Nat.castRingHom ℂ) (gridRoot N ^ j)‖ ≤ err

theorem gridDecay_mem {t : ℕ} (hn : 0 < N) (ht : 2 * t ≤ N) :
    0 ≤ gridDecay N t ∧ gridDecay N t ≤ 1 := by
  have np : 0 < (N : ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ (t : ℝ) / N := by positivity
  have hh : (t : ℝ) / N ≤ 1 / 2 := by
    rw [div_le_div_iff₀ np (by norm_num : (0:ℝ) < 2)]
    rw [one_mul, mul_comm]
    exact_mod_cast ht
  unfold gridDecay
  constructor <;> nlinarith

theorem gridTail_free (P : ℕ[X]) (c : ℕ) {t : ℕ} (hn : 0 < N) (ht : 2 * t ≤ N) :
    GridTail (P * (1 + X)^c) N t
      ((Nat.cast ((P * (1 + X)^c).eval 1) : ℝ) * gridDecay N t ^ c) := by
  have h := (gridDecay_mem hn ht).1
  refine ⟨by positivity, fun j hj out => eval₂_norm_free_choices P c ?_
    (gridRoot_omitted hn hj out)⟩
  rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one (gridRoot_primitive hn).pow_eq_one hn.ne',
    one_pow]

theorem gridTail_forced {ι : Type*} (S : Finset ι) (offset free : ι → ℕ)
    (h : ℕ) {t : ℕ} (hn : 0 < N) (ht : 2 * t ≤ N) :
    let P : ℕ[X] := ∑ i ∈ S, X^(offset i) * (1 + X)^(free i)
    GridTail P N t
      ((Nat.cast (P.eval 1) : ℝ) * gridDecay N t ^ h + S.card * (2 : ℝ)^h) := by
  have hu := (gridDecay_mem hn ht).1
  refine ⟨by positivity, fun j hj out => eval₂_norm_forced_choices S offset free h ?_
    (gridRoot_omitted hn hj out) (gridDecay_mem hn ht).2⟩
  rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one (gridRoot_primitive hn).pow_eq_one hn.ne',
    one_pow]

theorem GridTail.mul {P : ℕ[X]} {t : ℕ} {err : ℝ} (tail : GridTail P N t err)
    (hn : 0 < N) (Q : ℕ[X]) : GridTail (P * Q) N t (err * (Nat.cast (Q.eval 1) : ℝ)) := by
  refine ⟨mul_nonneg tail.1 (by positivity), fun j hj out => ?_⟩
  rw [eval₂_mul, norm_mul]
  have h : ‖gridRoot N ^ j‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one (gridRoot_primitive hn).pow_eq_one hn.ne',
      one_pow]
  exact mul_le_mul (tail.2 j hj out) (eval₂_norm_le_mass Q h) (norm_nonneg _) tail.1

theorem GridTail.bounds {P : ℕ[X]} {t : ℕ} {err : ℝ} (tail : GridTail P N t err)
    (hn : 0 < N) (k : ℕ) {r s : ℝ} (hr : 1 ≤ r) (hs : 0 < s) (hs' : s ≤ 1) :
    gridAverage P N t k - err - aliasBound P N k r s ≤ P.coeff k ∧
      (P.coeff k : ℝ) ≤ gridAverage P N t k + err :=
  truncated_root_bounds P hn (gridRoot_primitive hn) k hr hs hs' _
    (filter_subset _ _) tail.1 tail.2

/-- Compare a middle coefficient against a corrected outer coefficient.
The optional loss E covers discarded anchor choices. -/
theorem GridTail.compare {P Q : ℕ[X]} {t : ℕ} {err : ℝ} (tail : GridTail P N t err)
    (hn : 0 < N) {i j : ℕ} {r s : ℝ} (hr : 1 ≤ r) (hs : 0 < s) (hs' : s ≤ 1)
    {E : ℝ} (outer : (P.coeff i : ℝ) ≤ Q.coeff i + E) (middle : Q.coeff j ≤ P.coeff j)
    (check : gridAverage P N t j + err + E <
      gridAverage P N t i - err - aliasBound P N i r s) :
    Q.coeff j < Q.coeff i := by
  have hi := (tail.bounds hn i hr hs hs').1
  have hj := (tail.bounds hn j hr hs hs').2
  have hm : (Q.coeff j : ℝ) ≤ P.coeff j := by exact_mod_cast middle
  have h : (Q.coeff j : ℝ) < Q.coeff i := by linarith
  exact_mod_cast h

end DominationUnimodality
