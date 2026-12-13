module

public import DominationUnimodality.CyclicResidual
public import DominationUnimodality.CyclicTransfer
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Derivation of the normalized cyclic transfer entries of `REPORT.md`
from the actual matrix `cyclicTotalMatrix` at `x = 1`, together with the
quantitative mixed-status and residual corollaries. At `x = 1` one has
`F = 1` and `B = 2 ^ (b * q)`, so dividing an entry of the evaluated
matrix by `F * B` means dividing by `2 ^ (b * q)`. With
`e = (1 - 2 ^ -b) ^ q`, `v = 2 ^ p * e` and `K = max 1 v`, the divided
matrix is `[[v - e, v - e], [e, 1]] / K`, with rows and columns indexed
by `false, true` for “left block not full, left block full”. This is
exactly `cyclicNormalizedEntry e v`; no transposition or conjugation is
needed. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

/-- Evaluation at `x = 1` counts the selections satisfying a predicate. -/
theorem eval_one_rankPolynomial_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    (Valid : Finset α → Prop) [DecidablePred Valid] :
    Polynomial.eval 1 (rankPolynomial Valid) = (univ.filter Valid).card := by
  simp [rankPolynomial, eval_finsetSum]

theorem eval_one_leftSelectionState_true_cyclicNorm (p : ℕ) :
    Polynomial.eval 1 (rankPolynomial (fun s : Finset (Fin p) => leftSelectionState s = true)) = 1 := by
  classical
  rw [eval_one_rankPolynomial_eq_card]
  have hset : univ.filter (fun s : Finset (Fin p) => leftSelectionState s = true) = {univ} := by
    ext s
    simp [leftSelectionState]
  rw [hset]
  simp

theorem eval_one_leftSelectionState_false_cyclicNorm (p : ℕ) :
    Polynomial.eval 1 (rankPolynomial (fun s : Finset (Fin p) => leftSelectionState s = false))
      = 2 ^ p - 1 := by
  classical
  rw [eval_one_rankPolynomial_eq_card]
  have hset : univ.filter (fun s : Finset (Fin p) => leftSelectionState s = false)
      = univ.filter (fun s : Finset (Fin p) => ¬ s = univ) := by
    ext s
    simp [leftSelectionState]
  have htrue : (univ.filter (fun s : Finset (Fin p) => s = univ)).card = 1 := by
    have hs : univ.filter (fun s : Finset (Fin p) => s = univ) = {univ} := by
      ext s
      simp
    rw [hs]
    simp
  have htotal : (univ : Finset (Finset (Fin p))).card = 2 ^ p := by simp
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin p))))
    (fun s : Finset (Fin p) => s = univ)
  rw [hset]
  omega

theorem eval_one_cyclicTotalBundlePolynomial_cyclicNorm (b : ℕ) (a c : Bool) :
    Polynomial.eval 1 (cyclicTotalBundlePolynomial b a c)
      = if (a = true ∧ c = true) then 2 ^ b else 2 ^ b - 1 := by
  classical
  unfold cyclicTotalBundlePolynomial
  rw [eval_one_rankPolynomial_eq_card]
  by_cases h : a = true ∧ c = true
  · rw [ite_eq_left h]
    have hset : univ.filter (fun s : Finset (Fin b) => s.Nonempty ∨ (a = true ∧ c = true))
        = univ := by
      ext s
      simp [h]
    rw [hset]
    simp
  · rw [ite_eq_right h]
    have hset : univ.filter (fun s : Finset (Fin b) => s.Nonempty ∨ (a = true ∧ c = true))
        = univ.filter (fun s : Finset (Fin b) => s.Nonempty) := by
      ext s
      simp [h]
    have hempty : (univ.filter (fun s : Finset (Fin b) => ¬ s.Nonempty)).card = 1 := by
      have hs : univ.filter (fun s : Finset (Fin b) => ¬ s.Nonempty) = {∅} := by
        ext s
        simp [Finset.not_nonempty_iff_eq_empty]
      rw [hs]
      simp
    have htotal : (univ : Finset (Finset (Fin b))).card = 2 ^ b := by simp
    have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin b))))
      (fun s : Finset (Fin b) => s.Nonempty)
    rw [hset]
    omega

/-- The entries of `cyclicTotalMatrix` evaluated at `x = 1`. -/
theorem eval_one_cyclicTotalMatrix_entry_cyclicNorm (p q b : ℕ) (a c : Bool) :
    Polynomial.eval 1 ((cyclicTotalMatrix p q b) a c)
      = (if a then 1 else 2 ^ p - 1) * (if (a = true ∧ c = true) then 2 ^ b else 2 ^ b - 1) ^ q := by
  classical
  have hleft : ∀ a : Bool,
      Polynomial.eval 1 (rankPolynomial (fun s : Finset (Fin p) => leftSelectionState s = a))
        = if a then 1 else 2 ^ p - 1 := by
    intro a
    cases a with
    | false => simp [eval_one_leftSelectionState_false_cyclicNorm]
    | true => simp [eval_one_leftSelectionState_true_cyclicNorm]
  simp [cyclicTotalMatrix, eval_mul, eval_pow, hleft,
    eval_one_cyclicTotalBundlePolynomial_cyclicNorm]

theorem cyclicNorm_base_nonneg (b : ℕ) : (0 : ℝ) ≤ 1 - 1 / 2 ^ b := by
  have hpow : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have hdiv : (1 : ℝ) / 2 ^ b ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
  linarith

theorem cyclicNormE_nonneg (q b : ℕ) : (0 : ℝ) ≤ (1 - 1 / 2 ^ b) ^ q :=
  pow_nonneg (cyclicNorm_base_nonneg b) q

theorem cyclicNormE_le_one (q b : ℕ) : (1 - 1 / (2 : ℝ) ^ b) ^ q ≤ 1 := by
  refine pow_le_one₀ (cyclicNorm_base_nonneg b) ?_
  have h : (0 : ℝ) ≤ 1 / 2 ^ b := by positivity
  linarith

theorem cyclicNormE_le_normV (p q b : ℕ) :
    (1 - 1 / (2 : ℝ) ^ b) ^ q ≤ (2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q := by
  have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  calc (1 - 1 / (2 : ℝ) ^ b) ^ q = 1 * (1 - 1 / 2 ^ b) ^ q := (one_mul _).symm
    _ ≤ 2 ^ p * (1 - 1 / 2 ^ b) ^ q :=
        mul_le_mul_of_nonneg_right h2p (cyclicNormE_nonneg q b)

/-- The key scaling identity: `(2 ^ b - 1) ^ q` is `e` times `(2 ^ b) ^ q`. -/
theorem cyclicNormE_mul_pow (q b : ℕ) :
    ((2 : ℝ) ^ b - 1) ^ q = (1 - 1 / 2 ^ b) ^ q * ((2 : ℝ) ^ b) ^ q := by
  have hu : (0 : ℝ) < 2 ^ b := by positivity
  have h1 : (1 : ℝ) - 1 / 2 ^ b = ((2 : ℝ) ^ b - 1) / 2 ^ b := by
    field_simp
  rw [h1, div_pow, div_mul_cancel₀ _ (pow_ne_zero q hu.ne')]

theorem cyclicNormalizedEntry_false_false_cyclicNorm (e v : ℝ) :
    cyclicNormalizedEntry e v false false = (v - e) / max 1 v := by
  simp [cyclicNormalizedEntry]

theorem cyclicNormalizedEntry_false_true_cyclicNorm (e v : ℝ) :
    cyclicNormalizedEntry e v false true = (v - e) / max 1 v := by
  simp [cyclicNormalizedEntry]

theorem cyclicNormalizedEntry_true_false_cyclicNorm (e v : ℝ) :
    cyclicNormalizedEntry e v true false = e / max 1 v := by
  simp [cyclicNormalizedEntry]

theorem cyclicNormalizedEntry_true_true_cyclicNorm (e v : ℝ) :
    cyclicNormalizedEntry e v true true = 1 / max 1 v := by
  simp [cyclicNormalizedEntry]

/-- The actual transfer matrix at `x = 1`, divided entrywise by
`F * B = 2 ^ (b * q)` and then by `max 1 v`. -/
noncomputable def cyclicNormalizedMatrix (p q b : ℕ) : Matrix Bool Bool ℝ :=
  Matrix.of fun a c =>
    ((Polynomial.eval 1 ((cyclicTotalMatrix p q b) a c) : ℕ) : ℝ) /
      ((2 : ℝ) ^ (b * q) * max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q))

/-- The normalized actual matrix is exactly `cyclicNormalizedEntry`:
dividing by `(FB)(1) = 2 ^ (b * q)` gives `[[v - e, v - e], [e, 1]]`, and
the second division is by `max 1 v`. Rows and columns are indexed by
`false, true`, with no transposition. -/
theorem cyclicNormalizedMatrix_entry (p q b : ℕ) (a c : Bool) :
    cyclicNormalizedMatrix p q b a c
      = cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q) ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q) a c := by
  generalize he_def : (1 - 1 / (2 : ℝ) ^ b) ^ q = e
  generalize hv_def : (2 : ℝ) ^ p * e = v
  generalize hK_def : max 1 v = K
  have hKpos : (0 : ℝ) < K := by
    rw [← hK_def]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 v)
  have hu0 : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have huq : ((2 : ℝ) ^ b) ^ q ≠ 0 := pow_ne_zero q hu0.ne'
  have hrel : ((2 : ℝ) ^ b - 1) ^ q = e * ((2 : ℝ) ^ b) ^ q := by
    rw [← he_def]
    exact cyclicNormE_mul_pow q b
  have hpow : (2 : ℝ) ^ (b * q) = ((2 : ℝ) ^ b) ^ q := by rw [pow_mul]
  have hcastp : (((2 ^ p - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ p - 1 := by
    have h1 : 1 ≤ 2 ^ p := by
      have h : 0 < 2 ^ p := by positivity
      omega
    simp [Nat.cast_sub h1]
  have hcastb : (((2 ^ b - 1 : ℕ) : ℝ)) = (2 : ℝ) ^ b - 1 := by
    have h1 : 1 ≤ 2 ^ b := by
      have h : 0 < 2 ^ b := by positivity
      omega
    simp [Nat.cast_sub h1]
  cases a <;> cases c
  · have hev : Polynomial.eval 1 ((cyclicTotalMatrix p q b) false false)
        = (2 ^ p - 1) * (2 ^ b - 1) ^ q := by
      rw [eval_one_cyclicTotalMatrix_entry_cyclicNorm]
      simp
    simp only [cyclicNormalizedMatrix, Matrix.of_apply,
      cyclicNormalizedEntry_false_false_cyclicNorm]
    rw [hev, hpow, Nat.cast_mul, Nat.cast_pow, hcastp, hcastb, hrel, he_def, hv_def, hK_def,
      ← hv_def]
    field_simp [huq, hKpos.ne']
  · have hev : Polynomial.eval 1 ((cyclicTotalMatrix p q b) false true)
        = (2 ^ p - 1) * (2 ^ b - 1) ^ q := by
      rw [eval_one_cyclicTotalMatrix_entry_cyclicNorm]
      simp
    simp only [cyclicNormalizedMatrix, Matrix.of_apply,
      cyclicNormalizedEntry_false_true_cyclicNorm]
    rw [hev, hpow, Nat.cast_mul, Nat.cast_pow, hcastp, hcastb, hrel, he_def, hv_def, hK_def,
      ← hv_def]
    field_simp [huq, hKpos.ne']
  · have hev : Polynomial.eval 1 ((cyclicTotalMatrix p q b) true false)
        = (2 ^ b - 1) ^ q := by
      rw [eval_one_cyclicTotalMatrix_entry_cyclicNorm]
      simp
    simp only [cyclicNormalizedMatrix, Matrix.of_apply,
      cyclicNormalizedEntry_true_false_cyclicNorm]
    rw [hev, hpow, Nat.cast_pow, hcastb, hrel, he_def, hv_def, hK_def]
    field_simp [huq, hKpos.ne']
  · have hev : Polynomial.eval 1 ((cyclicTotalMatrix p q b) true true)
        = (2 ^ b) ^ q := by
      rw [eval_one_cyclicTotalMatrix_entry_cyclicNorm]
      simp
    simp only [cyclicNormalizedMatrix, Matrix.of_apply,
      cyclicNormalizedEntry_true_true_cyclicNorm]
    rw [hev, hpow, Nat.cast_pow, he_def, hv_def, hK_def]
    field_simp [huq, hKpos.ne']
    push_cast
    ring

theorem cyclicNormalizedMatrix_eq_cyclicNorm (p q b : ℕ) :
    cyclicNormalizedMatrix p q b
      = Matrix.of (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
          ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) := by
  ext a c
  rw [Matrix.of_apply]
  exact cyclicNormalizedMatrix_entry p q b a c

theorem cyclicWordWeight_cyclicNormalizedMatrix (p q b m : ℕ) (w : Fin m → Bool) :
    cyclicWordWeight (fun a c => cyclicNormalizedMatrix p q b a c) w
      = cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
          ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w := by
  unfold cyclicWordWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  exact cyclicNormalizedMatrix_entry p q b (w i) (w (cyclicSucc i))

/-- The normalized trace is the sum of normalized word weights. -/
theorem trace_cyclicNormalizedMatrix_pow_eq_sum (p q b n : ℕ) :
    Matrix.trace ((cyclicNormalizedMatrix p q b) ^ (n + 1))
      = ∑ w : Fin (n + 1) → Bool,
          cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
            ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w := by
  haveI : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  rw [matrix_trace_pow_succ_eq_cycle_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold cyclicWordWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cyclicNormalizedMatrix_entry, cyclicSucc_eq_add_one]

theorem cyclicWordWeight_const_cyclicNorm (M : Bool → Bool → ℝ) (m : ℕ) (b : Bool) :
    cyclicWordWeight M (fun _ : Fin m => b) = (M b b) ^ m := by
  simp [cyclicWordWeight]

theorem cyclicWordWeight_normalized_const_false_cyclicNorm (p q b m : ℕ) :
    cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
      ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) (fun _ : Fin m => false)
      = (((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q - (1 - 1 / 2 ^ b) ^ q) /
          max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ m := by
  rw [cyclicWordWeight_const_cyclicNorm, cyclicNormalizedEntry_false_false_cyclicNorm]

theorem cyclicWordWeight_normalized_const_true_cyclicNorm (p q b m : ℕ) :
    cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
      ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) (fun _ : Fin m => true)
      = (1 / max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ m := by
  rw [cyclicWordWeight_const_cyclicNorm, cyclicNormalizedEntry_true_true_cyclicNorm]

theorem eq_const_of_not_cyclicMixed_cyclicNorm {m : ℕ} [NeZero m] {w : Fin m → Bool}
    (h : ¬ cyclicMixed w) : w = (fun _ => false) ∨ w = (fun _ => true) := by
  have hall : ∀ i j, w i = w j := by
    intro i j
    by_contra hne
    exact h ⟨i, j, hne⟩
  cases h0 : w 0 with
  | false =>
      left
      funext i
      rw [hall i 0, h0]
  | true =>
      right
      funext i
      rw [hall i 0, h0]

theorem filter_not_cyclicMixed_cyclicNorm (n : ℕ) :
    univ.filter (fun w : Fin (n + 1) → Bool => ¬ cyclicMixed w)
      = {(fun _ => false), (fun _ => true)} := by
  classical
  haveI : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro h
    exact eq_const_of_not_cyclicMixed_cyclicNorm h
  · rintro (rfl | rfl)
    · intro hmix
      obtain ⟨i, j, hij⟩ := hmix
      simp at hij
    · intro hmix
      obtain ⟨i, j, hij⟩ := hmix
      simp at hij

/-- The normalized trace splits as the two constant-word weights plus the
mixed contribution. The all-`true` constant weight `(1 / max 1 v) ^ m` is
the normalized pure-left mass. -/
theorem trace_cyclicNormalizedMatrix_eq_const_add_mixed (p q b n : ℕ) :
    Matrix.trace ((cyclicNormalizedMatrix p q b) ^ (n + 1))
      = (((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q - (1 - 1 / 2 ^ b) ^ q) /
            max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
          + (1 / max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
          + ∑ w ∈ univ.filter (fun w : Fin (n + 1) → Bool => cyclicMixed w),
              cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
                ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w := by
  classical
  rw [trace_cyclicNormalizedMatrix_pow_eq_sum]
  have hsum := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin (n + 1) → Bool)))
    (fun w : Fin (n + 1) → Bool => cyclicMixed w)
    (fun w => cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
      ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w)
  have hne : (fun _ : Fin (n + 1) => false) ≠ (fun _ : Fin (n + 1) => true) := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hnon : (∑ w ∈ univ.filter (fun w : Fin (n + 1) → Bool => ¬ cyclicMixed w),
        cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
          ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w)
      = (((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q - (1 - 1 / 2 ^ b) ^ q) /
            max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
          + (1 / max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1) := by
    rw [filter_not_cyclicMixed_cyclicNorm, Finset.sum_pair hne,
      cyclicWordWeight_normalized_const_false_cyclicNorm,
      cyclicWordWeight_normalized_const_true_cyclicNorm]
  linarith

/-- Quantitative corollary for the actual mixed contribution of the
evaluated transfer matrix, via
`sum_cyclicWordWeight_normalized_pow_mixed_le`. -/
theorem sum_cyclicWordWeight_cyclicNormalizedMatrix_mixed_le_cyclicNorm {p q b n : ℕ}
    (hmixed : (((n + 1 : ℕ) : ℝ)) ^ 2 * (1 - 1 / (2 : ℝ) ^ b) ^ q < 1) :
    (∑ w ∈ univ.filter (fun w : Fin (n + 1) → Bool => cyclicMixed w),
        cyclicWordWeight (fun a c => cyclicNormalizedMatrix p q b a c) w)
      ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 * (1 - 1 / 2 ^ b) ^ q /
          (1 - (((n + 1 : ℕ) : ℝ)) ^ 2 * (1 - 1 / 2 ^ b) ^ q) := by
  classical
  have heq : (∑ w ∈ univ.filter (fun w : Fin (n + 1) → Bool => cyclicMixed w),
        cyclicWordWeight (fun a c => cyclicNormalizedMatrix p q b a c) w)
      = ∑ w ∈ univ.filter (fun w : Fin (n + 1) → Bool => cyclicMixed w),
          cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
            ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w :=
    Finset.sum_congr rfl fun w _ => cyclicWordWeight_cyclicNormalizedMatrix p q b (n + 1) w
  rw [heq]
  exact sum_cyclicWordWeight_normalized_pow_mixed_le hmixed

/-- Per-step weights of the pure-right family (all bundles nonempty),
normalized in the same way. It is independent of the next state. -/
noncomputable def cyclicPureRightEntry (e v : ℝ) : Bool → Bool → ℝ := fun a _ =>
  if a = false then (v - e) / max 1 v else e / max 1 v

theorem cyclicPureRightEntry_false_cyclicNorm (e v : ℝ) (c : Bool) :
    cyclicPureRightEntry e v false c = (v - e) / max 1 v := by
  simp [cyclicPureRightEntry]

theorem cyclicPureRightEntry_true_cyclicNorm (e v : ℝ) (c : Bool) :
    cyclicPureRightEntry e v true c = e / max 1 v := by
  simp [cyclicPureRightEntry]

theorem cyclicPureRightEntry_nonneg_cyclicNorm {e v : ℝ} (he : 0 ≤ e) (hve : e ≤ v)
    (a c : Bool) : 0 ≤ cyclicPureRightEntry e v a c := by
  have hK : (0 : ℝ) ≤ max 1 v := le_trans zero_le_one (le_max_left 1 v)
  cases a
  · rw [cyclicPureRightEntry_false_cyclicNorm]
    exact div_nonneg (sub_nonneg.mpr hve) hK
  · rw [cyclicPureRightEntry_true_cyclicNorm]
    exact div_nonneg he hK

/-- Pure-right entries do not exceed the actual normalized entries: the
only difference is the `true, true` entry, where `e / K ≤ 1 / K`. -/
theorem cyclicPureRightEntry_le_cyclicNormalizedEntry_cyclicNorm {p q b : ℕ} (a c : Bool) :
    cyclicPureRightEntry ((1 - 1 / 2 ^ b) ^ q) ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q) a c
      ≤ cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q) ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q) a c := by
  have he1 : (1 - 1 / (2 : ℝ) ^ b) ^ q ≤ 1 := cyclicNormE_le_one q b
  have hKpos : (0 : ℝ) < max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q) :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  cases a <;> cases c
  · rw [cyclicPureRightEntry_false_cyclicNorm, cyclicNormalizedEntry_false_false_cyclicNorm]
  · rw [cyclicPureRightEntry_false_cyclicNorm, cyclicNormalizedEntry_false_true_cyclicNorm]
  · rw [cyclicPureRightEntry_true_cyclicNorm, cyclicNormalizedEntry_true_false_cyclicNorm]
  · rw [cyclicPureRightEntry_true_cyclicNorm, cyclicNormalizedEntry_true_true_cyclicNorm]
    exact (div_le_div_iff_of_pos_right hKpos).mpr he1

theorem cyclicWordWeight_pureRightEntry_le_cyclicNorm {p q b m : ℕ} (w : Fin m → Bool) :
    cyclicWordWeight (cyclicPureRightEntry ((1 - 1 / 2 ^ b) ^ q)
        ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w
      ≤ cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
          ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w := by
  unfold cyclicWordWeight
  refine Finset.prod_le_prod₀
    (fun i _ => cyclicPureRightEntry_nonneg_cyclicNorm (cyclicNormE_nonneg q b)
      (cyclicNormE_le_normV p q b) _ _)
    (fun i _ => cyclicPureRightEntry_le_cyclicNormalizedEntry_cyclicNorm (w i)
      (w (cyclicSucc i)))

theorem cyclicWordWeight_pureRightEntry_nonneg_cyclicNorm {p q b m : ℕ} (w : Fin m → Bool) :
    0 ≤ cyclicWordWeight (cyclicPureRightEntry ((1 - 1 / 2 ^ b) ^ q)
        ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w := by
  unfold cyclicWordWeight
  refine Finset.prod_nonneg fun i _ => ?_
  exact cyclicPureRightEntry_nonneg_cyclicNorm (cyclicNormE_nonneg q b)
    (cyclicNormE_le_normV p q b) _ _

/-- The pure-right mass `(v / K) ^ m` is the sum of pure-right word
weights over all words: the sum factorizes over positions. -/
theorem sum_cyclicWordWeight_pureRightEntry_cyclicNorm (p q b m : ℕ) :
    (∑ w : Fin m → Bool,
        cyclicWordWeight (cyclicPureRightEntry ((1 - 1 / 2 ^ b) ^ q)
          ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w)
      = (((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q) /
          max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ m := by
  classical
  generalize he_def : (1 - 1 / (2 : ℝ) ^ b) ^ q = e
  generalize hv_def : (2 : ℝ) ^ p * e = v
  generalize hK_def : max 1 v = K
  have hfactor : ∀ w : Fin m → Bool,
      cyclicWordWeight (cyclicPureRightEntry e v) w
        = ∏ i, (if w i = false then (v - e) / K else e / K) := by
    intro w
    unfold cyclicWordWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [cyclicPureRightEntry, hK_def]
  have hsumbool : (∑ a : Bool, (if a = false then (v - e) / K else e / K)) = v / K := by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, if_true, Bool.true_eq_false, if_false]
    rw [← add_div]
    congr 1
    ring
  calc (∑ w : Fin m → Bool, cyclicWordWeight (cyclicPureRightEntry e v) w)
      = ∑ w : Fin m → Bool, ∏ i, (if w i = false then (v - e) / K else e / K) :=
        Finset.sum_congr rfl fun w _ => hfactor w
    _ = ∏ _i : Fin m, ∑ a : Bool, (if a = false then (v - e) / K else e / K) :=
        (Fintype.prod_sum (fun _i a => if a = false then (v - e) / K else e / K)).symm
    _ = ∏ _i : Fin m, v / K := Finset.prod_congr rfl fun _ _ => hsumbool
    _ = (v / K) ^ m := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The residual `trace - pure-left - pure-right + intersection` of
`REPORT.md` is the sum over mixed words of the excess of the actual
normalized weight over the pure-right weight. -/
theorem cyclicNormalization_residual_eq_sum_mixed (p q b n : ℕ) :
    Matrix.trace ((cyclicNormalizedMatrix p q b) ^ (n + 1))
        - (1 / max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
        - (((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q) /
            max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
        + ((1 - 1 / 2 ^ b) ^ q / max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
      = ∑ w ∈ univ.filter (fun w : Fin (n + 1) → Bool => cyclicMixed w),
          (cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
              ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w
            - cyclicWordWeight (cyclicPureRightEntry ((1 - 1 / 2 ^ b) ^ q)
                ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w) := by
  classical
  have htrace := trace_cyclicNormalizedMatrix_pow_eq_sum p q b n
  have hpure := sum_cyclicWordWeight_pureRightEntry_cyclicNorm p q b (n + 1)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin (n + 1) → Bool)))
    (fun w : Fin (n + 1) → Bool => cyclicMixed w)
    (fun w => cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
        ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w
      - cyclicWordWeight (cyclicPureRightEntry ((1 - 1 / 2 ^ b) ^ q)
          ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w)
  have huniv : (∑ w : Fin (n + 1) → Bool,
        (cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
            ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w
          - cyclicWordWeight (cyclicPureRightEntry ((1 - 1 / 2 ^ b) ^ q)
              ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w))
      = Matrix.trace ((cyclicNormalizedMatrix p q b) ^ (n + 1))
          - (((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q) /
              max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1) := by
    rw [Finset.sum_sub_distrib, ← htrace, ← hpure]
  have hne : (fun _ : Fin (n + 1) => false) ≠ (fun _ : Fin (n + 1) => true) := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hnon : (∑ w ∈ univ.filter (fun w : Fin (n + 1) → Bool => ¬ cyclicMixed w),
        (cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
            ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w
          - cyclicWordWeight (cyclicPureRightEntry ((1 - 1 / 2 ^ b) ^ q)
              ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w))
      = (1 / max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
          - ((1 - 1 / 2 ^ b) ^ q / max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1) := by
    rw [filter_not_cyclicMixed_cyclicNorm, Finset.sum_pair hne,
      cyclicWordWeight_normalized_const_false_cyclicNorm,
      cyclicWordWeight_normalized_const_true_cyclicNorm,
      cyclicWordWeight_const_cyclicNorm, cyclicWordWeight_const_cyclicNorm,
      cyclicPureRightEntry_false_cyclicNorm, cyclicPureRightEntry_true_cyclicNorm]
    ring
  linarith

/-- The residual of `REPORT.md` is nonnegative. -/
theorem cyclicNormalization_residual_nonneg_cyclicNorm (p q b n : ℕ) :
    0 ≤ Matrix.trace ((cyclicNormalizedMatrix p q b) ^ (n + 1))
        - (1 / max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
        - (((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q) /
            max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
        + ((1 - 1 / 2 ^ b) ^ q / max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1) := by
  classical
  rw [cyclicNormalization_residual_eq_sum_mixed]
  refine Finset.sum_nonneg fun w _ => ?_
  exact sub_nonneg.mpr (cyclicWordWeight_pureRightEntry_le_cyclicNorm w)

/-- Quantitative residual bound matching `REPORT.md`: the normalized
trace minus the two pure masses plus the intersection mass is at most
`m ^ 2 * e / (1 - m ^ 2 * e)`. -/
theorem cyclicNormalization_residual_le_cyclicNorm {p q b n : ℕ}
    (hmixed : (((n + 1 : ℕ) : ℝ)) ^ 2 * (1 - 1 / (2 : ℝ) ^ b) ^ q < 1) :
    Matrix.trace ((cyclicNormalizedMatrix p q b) ^ (n + 1))
        - (1 / max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
        - (((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q) /
            max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
        + ((1 - 1 / 2 ^ b) ^ q / max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
      ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 * (1 - 1 / 2 ^ b) ^ q /
          (1 - (((n + 1 : ℕ) : ℝ)) ^ 2 * (1 - 1 / 2 ^ b) ^ q) := by
  classical
  rw [cyclicNormalization_residual_eq_sum_mixed]
  calc (∑ w ∈ univ.filter (fun w : Fin (n + 1) → Bool => cyclicMixed w),
        (cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
            ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w
          - cyclicWordWeight (cyclicPureRightEntry ((1 - 1 / 2 ^ b) ^ q)
              ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w))
      ≤ ∑ w ∈ univ.filter (fun w : Fin (n + 1) → Bool => cyclicMixed w),
          cyclicWordWeight (cyclicNormalizedEntry ((1 - 1 / 2 ^ b) ^ q)
            ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) w := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hnn := cyclicWordWeight_pureRightEntry_nonneg_cyclicNorm (p := p) (q := q) (b := b) w
        linarith
    _ ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 * (1 - 1 / 2 ^ b) ^ q /
          (1 - (((n + 1 : ℕ) : ℝ)) ^ 2 * (1 - 1 / 2 ^ b) ^ q) :=
        sum_cyclicWordWeight_normalized_pow_mixed_le hmixed

/-- In particular the normalized trace minus the two pure masses alone
is at most `m ^ 2 * e / (1 - m ^ 2 * e)`. -/
theorem cyclicNormalization_trace_sub_pure_le_cyclicNorm {p q b n : ℕ}
    (hmixed : (((n + 1 : ℕ) : ℝ)) ^ 2 * (1 - 1 / (2 : ℝ) ^ b) ^ q < 1) :
    Matrix.trace ((cyclicNormalizedMatrix p q b) ^ (n + 1))
        - (1 / max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
        - (((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q) /
            max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1)
      ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 * (1 - 1 / 2 ^ b) ^ q /
          (1 - (((n + 1 : ℕ) : ℝ)) ^ 2 * (1 - 1 / 2 ^ b) ^ q) := by
  have hres := cyclicNormalization_residual_le_cyclicNorm (p := p) (q := q) (b := b) (n := n) hmixed
  have hnn : (0 : ℝ) ≤ ((1 - 1 / 2 ^ b) ^ q /
      max 1 ((2 : ℝ) ^ p * (1 - 1 / 2 ^ b) ^ q)) ^ (n + 1) :=
    pow_nonneg (div_nonneg (cyclicNormE_nonneg q b)
      (le_trans zero_le_one (le_max_left 1 _))) _
  linarith

/-- The word with transition set `T` and initial value `b`, defined by
the parity of transitions before each position. -/
def cyclicWordOfTransitionSet {m : ℕ} (T : Finset (Fin m)) (b : Bool) (i : Fin m) : Bool :=
  decide (((T.filter fun t => t.val < i.val).card + (if b then 1 else 0)) % 2 = 1)

private theorem card_filter_val_eq_self_cyclicNorm {m : ℕ} (T : Finset (Fin m)) (i : Fin m) :
    (T.filter fun t => t.val = i.val).card = if i ∈ T then 1 else 0 := by
  by_cases hi : i ∈ T
  · rw [if_pos hi]
    have hset : T.filter (fun t => t.val = i.val) = {i} := by
      ext t
      simp only [mem_filter, mem_singleton, Fin.ext_iff]
      constructor
      · rintro ⟨-, h⟩
        exact h
      · intro h
        have hti : t = i := Fin.ext h
        rw [hti]
        exact ⟨hi, rfl⟩
    rw [hset]
    simp
  · rw [if_neg hi]
    have hset : T.filter (fun t => t.val = i.val) = ∅ := by
      ext t
      simp only [mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨ht, hval⟩
      apply hi
      have hti : t = i := Fin.ext hval
      exact hti ▸ ht
    rw [hset]
    simp

private theorem disjoint_filter_val_lt_val_eq_cyclicNorm {m : ℕ}
    (T : Finset (Fin m)) (i : Fin m) :
    Disjoint (T.filter fun t => t.val < i.val) (T.filter fun t => t.val = i.val) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [mem_filter] at ht1 ht2
  omega

private theorem card_filter_val_lt_succ_cyclicNorm {m : ℕ} (T : Finset (Fin m)) (i : Fin m) :
    (T.filter fun t => t.val < i.val + 1).card
      = (T.filter fun t => t.val < i.val).card + (if i ∈ T then 1 else 0) := by
  have hset : T.filter (fun t => t.val < i.val + 1)
      = (T.filter fun t => t.val < i.val) ∪ (T.filter fun t => t.val = i.val) := by
    ext t
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨ht, hlt⟩
      by_cases h : t.val = i.val
      · exact Or.inr ⟨ht, h⟩
      · exact Or.inl ⟨ht, by omega⟩
    · rintro (⟨ht, hlt⟩ | ⟨ht, heq⟩)
      · exact ⟨ht, by omega⟩
      · exact ⟨ht, by omega⟩
  rw [hset, Finset.card_union_of_disjoint (disjoint_filter_val_lt_val_eq_cyclicNorm T i),
    card_filter_val_eq_self_cyclicNorm T i]

private theorem card_filter_val_lt_add_self_of_last_cyclicNorm {m : ℕ}
    (T : Finset (Fin m)) (i : Fin m) (hlast : i.val + 1 = m) :
    (T.filter fun t => t.val < i.val).card + (if i ∈ T then 1 else 0) = T.card := by
  have hset : (T.filter fun t => t.val < i.val) ∪ (T.filter fun t => t.val = i.val) = T := by
    ext t
    simp only [mem_filter, mem_union]
    constructor
    · rintro (⟨ht, -⟩ | ⟨ht, -⟩) <;> exact ht
    · intro ht
      have hlt := t.isLt
      by_cases h : t.val = i.val
      · exact Or.inr ⟨ht, h⟩
      · exact Or.inl ⟨ht, by omega⟩
  calc (T.filter fun t => t.val < i.val).card + (if i ∈ T then 1 else 0)
      = ((T.filter fun t => t.val < i.val) ∪ (T.filter fun t => t.val = i.val)).card := by
        rw [Finset.card_union_of_disjoint (disjoint_filter_val_lt_val_eq_cyclicNorm T i),
          card_filter_val_eq_self_cyclicNorm T i]
    _ = T.card := by rw [hset]

private theorem card_filter_val_lt_zero_cyclicNorm {m : ℕ} [NeZero m] (T : Finset (Fin m)) :
    (T.filter fun t => t.val < (0 : Fin m).val).card = 0 := by
  have h0 : (0 : Fin m).val = 0 := by simp
  rw [Finset.card_eq_zero]
  ext t
  simp only [mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨-, h⟩
  rw [h0] at h
  exact Nat.not_lt_zero _ h

theorem cyclicWordOfTransitionSet_zero_cyclicNorm {m : ℕ} [NeZero m]
    (T : Finset (Fin m)) (b : Bool) :
    cyclicWordOfTransitionSet T b 0 = b := by
  unfold cyclicWordOfTransitionSet
  rw [card_filter_val_lt_zero_cyclicNorm]
  cases b <;> simp

theorem cyclicWordOfTransitionSet_ne_iff_cyclicNorm {m : ℕ} (T : Finset (Fin m)) (b : Bool)
    (j : ℕ) (hcard : T.card = 2 * j) (i : Fin m) :
    cyclicWordOfTransitionSet T b i ≠ cyclicWordOfTransitionSet T b (cyclicSucc i) ↔ i ∈ T := by
  have hb01 : (if b then (1 : ℕ) else 0) = 0 ∨ (if b then (1 : ℕ) else 0) = 1 := by
    cases b <;> simp
  by_cases hlast : i.val + 1 = m
  · have hlt := i.isLt
    haveI : NeZero m := ⟨by omega⟩
    have h0 : (0 : Fin m).val = 0 := by simp
    have hsucc : cyclicSucc i = 0 := by
      apply Fin.ext
      show (i.val + 1) % m = (0 : Fin m).val
      rw [h0, hlast]
      exact Nat.mod_self m
    have htot := card_filter_val_lt_add_self_of_last_cyclicNorm T i hlast
    rw [hcard] at htot
    rw [hsucc]
    simp only [cyclicWordOfTransitionSet, card_filter_val_lt_zero_cyclicNorm]
    rw [ne_eq, decide_eq_decide]
    by_cases hi : i ∈ T
    · simp only [hi, ite_true] at htot ⊢
      rcases hb01 with hb | hb <;> rw [hb] <;> simp only [iff_true, iff_false, not_not] <;> omega
    · simp only [hi, ite_false] at htot ⊢
      rcases hb01 with hb | hb <;> rw [hb] <;> simp only [iff_true, iff_false, not_not] <;> omega
  · have hlt : i.val + 1 < m := by
      have h := i.isLt
      omega
    have hsuccval : (cyclicSucc i).val = i.val + 1 := by
      show (i.val + 1) % m = i.val + 1
      exact Nat.mod_eq_of_lt hlt
    have hcount := card_filter_val_lt_succ_cyclicNorm T i
    simp only [cyclicWordOfTransitionSet, hsuccval]
    rw [ne_eq, decide_eq_decide]
    by_cases hi : i ∈ T
    · simp only [hi, ite_true] at hcount ⊢
      rcases hb01 with hb | hb <;> rw [hb] <;> simp only [iff_true, iff_false, not_not] <;> omega
    · simp only [hi, ite_false] at hcount ⊢
      rcases hb01 with hb | hb <;> rw [hb] <;> simp only [iff_true, iff_false, not_not] <;> omega

theorem cyclicTransitionSet_wordOf_cyclicNorm {m : ℕ} (T : Finset (Fin m)) (b : Bool)
    (j : ℕ) (hcard : T.card = 2 * j) :
    cyclicTransitionSet (cyclicWordOfTransitionSet T b) = T := by
  ext i
  simp only [cyclicTransitionSet, mem_filter, mem_univ, true_and]
  exact cyclicWordOfTransitionSet_ne_iff_cyclicNorm T b j hcard i

theorem cyclicUpDown_wordOf_cyclicNorm {m : ℕ} (T : Finset (Fin m)) (b : Bool)
    (j : ℕ) (hcard : T.card = 2 * j) :
    cyclicUp (cyclicWordOfTransitionSet T b) = j
      ∧ cyclicDown (cyclicWordOfTransitionSet T b) = j := by
  have hcardT : (cyclicTransitionSet (cyclicWordOfTransitionSet T b)).card = 2 * j := by
    rw [cyclicTransitionSet_wordOf_cyclicNorm T b j hcard, hcard]
  have hsum := cyclicTransitionSet_card (cyclicWordOfTransitionSet T b)
  have heq := cyclicUp_eq_cyclicDown (cyclicWordOfTransitionSet T b)
  refine ⟨by omega, by omega⟩

/-- Exact count from `REPORT.md`: on a nonempty cycle exactly
`2 * m.choose (2 * j)` words have `j` transitions of each type. This
upgrades `card_cyclicWords_up_down_le` to equality for `m > 0`. -/
theorem card_cyclicWords_up_down_eq_of_neZero_cyclicNorm {m : ℕ} [NeZero m] (j : ℕ) :
    (univ.filter fun w : Fin m → Bool => cyclicUp w = j ∧ cyclicDown w = j).card
      = 2 * m.choose (2 * j) := by
  classical
  set t : Finset (Finset (Fin m) × Bool) := univ.powersetCard (2 * j) ×ˢ univ with ht_def
  have htcard : t.card = 2 * m.choose (2 * j) := by
    rw [ht_def, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    simp [Nat.mul_comm]
  have hmaps : Set.MapsTo (fun p : Finset (Fin m) × Bool => cyclicWordOfTransitionSet p.1 p.2)
      ↑t ↑(univ.filter fun w : Fin m → Bool => cyclicUp w = j ∧ cyclicDown w = j) := by
    rintro ⟨T, b⟩ hp
    simp only [ht_def, mem_coe, mem_product, Finset.mem_powersetCard, mem_univ, and_true] at hp
    dsimp only
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    exact cyclicUpDown_wordOf_cyclicNorm T b j hp.2
  have hinj : Set.InjOn (fun p : Finset (Fin m) × Bool => cyclicWordOfTransitionSet p.1 p.2) ↑t := by
    rintro ⟨T, b⟩ hp ⟨T', b'⟩ hp' h
    simp only [ht_def, mem_coe, mem_product, Finset.mem_powersetCard, mem_univ, and_true] at hp hp'
    dsimp only at h
    have hb : b = b' := by
      have h0 := congrFun h 0
      rw [cyclicWordOfTransitionSet_zero_cyclicNorm,
        cyclicWordOfTransitionSet_zero_cyclicNorm] at h0
      exact h0
    have hT : T = T' := by
      have h2 := congrArg cyclicTransitionSet h
      rw [cyclicTransitionSet_wordOf_cyclicNorm T b j hp.2,
        cyclicTransitionSet_wordOf_cyclicNorm T' b' j hp'.2] at h2
      exact h2
    exact Prod.ext hT hb
  apply le_antisymm
  · exact card_cyclicWords_up_down_le m j
  · rw [← htcard]
    exact Finset.card_le_card_of_injOn _ hmaps hinj

end DominationUnimodality
