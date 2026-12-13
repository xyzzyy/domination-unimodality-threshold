module

public import DominationUnimodality.BlockPhases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Comparison of the conditional mean sizes in the two block phases. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {m : ℕ}

/-- Subtract the mean loss at each bad block from the all-good mean. -/
noncomputable def statusSizeMean (base : ℝ) (a b : Fin m → ℝ)
    (L R : Finset (Fin m)) : ℝ := base - (∑ i ∈ L, a i) - ∑ j ∈ R, b j

private theorem sum_complement_le (f : Fin m → ℝ) {C : ℝ} (cap : ∀ i, f i ≤ C)
    (s : Finset (Fin m)) :
    ∑ i, f i - ∑ i ∈ s, f i ≤ ((m - s.card : ℕ) : ℝ) * C := by
  have p := sum_sdiff (f := f) (subset_univ s)
  have h : ∑ i ∈ univ \ s, f i ≤ ((univ \ s).card : ℝ) * C := by
    simpa using (sum_le_sum (s := univ \ s) (f := f) (g := fun _ => C) (fun i _ => cap i))
  rw [card_sdiff_of_subset (subset_univ s), card_fin] at h
  linarith

private theorem sum_complement_nonneg (f : Fin m → ℝ) (nonneg : ∀ i, 0 ≤ f i)
    (s : Finset (Fin m)) : 0 ≤ ∑ i, f i - ∑ i ∈ s, f i :=
  sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nonneg i))

/-- The distance from the pure-left reference is at most the total possible
loss from the missing left blocks and the added right blocks. -/
theorem statusSizeMean_left_drift (base : ℝ) (a b : Fin m → ℝ) (L R : Finset (Fin m))
    {A B : ℝ} (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i)
    (ha : ∀ i, a i ≤ A) (hb : ∀ i, b i ≤ B) :
    |statusSizeMean base a b L R - statusSizeMean base a b univ ∅| ≤
      ((m - L.card : ℕ) : ℝ) * A + (R.card : ℝ) * B := by
  have loss0 := sum_complement_nonneg a a0 L
  have loss := sum_complement_le a ha L
  have gain0 : 0 ≤ ∑ i ∈ R, b i := sum_nonneg fun i _ => b0 i
  have gain : ∑ i ∈ R, b i ≤ (R.card : ℝ) * B := by
    simpa using (sum_le_sum (s := R) (f := b) (g := fun _ => B) (fun i _ => hb i))
  unfold statusSizeMean
  rw [sum_empty, sub_zero]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If the per-width losses lie between 350 and 360, the two reference
means have a gap of at least 100md and each phase drifts by at most gap/32. -/
theorem statusSizeMean_phase_separation {d : ℕ} (dLarge : 3 ≤ d) (base : ℝ)
    (a b : Fin m → ℝ) (L R : Finset (Fin m))
    (aLow : ∀ i, 350 * (d / 3 : ℕ) ≤ a i)
    (aHigh : ∀ i, a i ≤ 360 * (d / 3 : ℕ))
    (bLow : ∀ i, 350 * (d - d / 3 : ℕ) ≤ b i)
    (bHigh : ∀ i, b i ≤ 360 * (d - d / 3 : ℕ)) :
    let μL := statusSizeMean base a b univ ∅
    let μR := statusSizeMean base a b ∅ univ
    100 * (m : ℝ) * d ≤ μL - μR ∧
      (blockPhase L → 256 * R.card ≤ m →
        |statusSizeMean base a b L R - μL| ≤ (μL - μR) / 32) ∧
      (blockPhase R → 256 * L.card ≤ m →
        |statusSizeMean base a b L R - μR| ≤ (μL - μR) / 32) := by
  dsimp only
  let p : ℝ := (d / 3 : ℕ)
  let q : ℝ := (d - d / 3 : ℕ)
  have hpq : p + q = (d : ℝ) := by
    dsimp only [p, q]
    exact_mod_cast (show d / 3 + (d - d / 3) = d by omega)
  have p0 : 0 ≤ p := Nat.cast_nonneg _
  have q0 : 0 ≤ q := Nat.cast_nonneg _
  have pUpper : 3*p ≤ d := by
    dsimp only [p]
    exact_mod_cast (show 3 * (d / 3) ≤ d by omega)
  have pLower : (d : ℝ) ≤ 3*p+2 := by
    dsimp only [p]
    exact_mod_cast (show d ≤ 3 * (d / 3) + 2 by omega)
  have dReal : (3 : ℝ) ≤ d := by exact_mod_cast dLarge
  have lBelow : ∑ i, a i ≤ (m : ℝ) * (360 * p) := by
    simpa using (sum_le_sum (s := univ) (f := a) (g := fun _ => 360 * p)
      (fun i _ => aHigh i))
  have rAbove : (m : ℝ) * (350 * q) ≤ ∑ i, b i := by
    simpa using (sum_le_sum (s := univ) (f := fun _ => 350 * q) (g := b)
      (fun i _ => bLow i))
  have gap :
      100 * (m : ℝ) * d ≤ statusSizeMean base a b univ ∅ - statusSizeMean base a b ∅ univ := by
    simp only [statusSizeMean, sum_empty, sub_zero]
    have numeric : 100 * (d : ℝ) ≤ 350*q - 360*p := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left numeric (Nat.cast_nonneg m), lBelow, rAbove]
  have ha0 (i : Fin m) : 0 ≤ a i := (mul_nonneg (by norm_num) p0).trans (aLow i)
  have hb0 (i : Fin m) : 0 ≤ b i := (mul_nonneg (by norm_num) q0).trans (bLow i)
  have two_missing {S : Finset (Fin m)} (phase : blockPhase S) :
      ((m - S.card : ℕ) : ℝ) ≤ 2 * (m : ℝ) / 256 := by
    have sc : S.card ≤ m := by simpa using card_le_univ S
    unfold blockPhase at phase
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr
    exact_mod_cast (show (m - S.card) * 256 ≤ 2 * m by omega)
  have one_added {S : Finset (Fin m)} (small : 256 * S.card ≤ m) :
      (S.card : ℝ) ≤ (m : ℝ) / 256 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr
    exact_mod_cast (Nat.mul_comm 256 S.card ▸ small)
  refine ⟨gap, ?_, ?_⟩
  · intro phase few
    have drift := statusSizeMean_left_drift base a b L R ha0 hb0 aHigh bHigh
    have cost := add_le_add
      (mul_le_mul_of_nonneg_right (two_missing phase) (show 0 ≤ 360*p by positivity))
      (mul_le_mul_of_nonneg_right (one_added few) (show 0 ≤ 360*q by positivity))
    have numeric : (360 * (2*p+q))/256 ≤ 100 * (d : ℝ) / 32 := by linarith
    nlinarith only [drift.trans cost, gap, mul_le_mul_of_nonneg_left numeric (Nat.cast_nonneg m)]
  · intro phase few
    have drift := statusSizeMean_left_drift base b a R L hb0 ha0 bHigh aHigh
    have diff : statusSizeMean base b a R L - statusSizeMean base b a univ ∅ =
        statusSizeMean base a b L R - statusSizeMean base a b ∅ univ := by
      simp only [statusSizeMean, sum_empty, sub_zero]
      ring
    rw [diff] at drift
    have cost := add_le_add
      (mul_le_mul_of_nonneg_right (two_missing phase) (show 0 ≤ 360*q by positivity))
      (mul_le_mul_of_nonneg_right (one_added few) (show 0 ≤ 360*p by positivity))
    have numeric : (360 * (2*q+p))/256 ≤ 100 * (d : ℝ) / 32 := by linarith
    nlinarith only [drift.trans cost, gap, mul_le_mul_of_nonneg_left numeric (Nat.cast_nonneg m)]

end DominationUnimodality
