module

public import DominationUnimodality.Counting
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The first coefficients of the deletion probability polynomial of a valid set. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {α : Type*} [DecidableEq α]

/-- The deletions of size `j` that keep `s` valid. -/
def allowedDeletions (Valid : Finset α → Prop) [DecidablePred Valid]
    (s : Finset α) (j : ℕ) : Finset (Finset α) :=
  (s.powersetCard j).filter fun d => Valid (s \ d)

/-- The probability polynomial in the deletion rate, grouped by the number of deletions. -/
noncomputable def thinningPolynomial (Valid : Finset α → Prop) [DecidablePred Valid]
    (s : Finset α) : Polynomial ℝ :=
  ∑ j ∈ range (s.card + 1),
    C ((allowedDeletions Valid s j).card : ℝ) * (X ^ j * (1 - X) ^ (s.card - j))

theorem thinningPolynomial_eq_sum_deletions (Valid : Finset α → Prop) [DecidablePred Valid]
    (s : Finset α) :
    thinningPolynomial Valid s =
      ∑ d ∈ s.powerset with Valid (s \ d), X ^ d.card * (1 - X) ^ (s.card - d.card) := by
  have mapped (d : Finset α) (hd : d ∈ s.powerset.filter (fun d => Valid (s \ d))) :
      d.card ∈ range (s.card + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (mem_filter.mp hd).1)))
  rw [← sum_fiberwise_of_maps_to mapped, thinningPolynomial]
  apply sum_congr rfl
  intro j _
  have fiber : ((s.powerset.filter (fun d => Valid (s \ d))).filter (fun d => d.card = j)) =
      allowedDeletions Valid s j := by
    ext d
    simp [allowedDeletions, mem_powersetCard, and_assoc, and_comm]
  rw [fiber]
  have constant (d : Finset α) (hd : d ∈ allowedDeletions Valid s j) : d.card = j :=
    (mem_powersetCard.mp (mem_filter.mp hd).1).2
  calc
    _ = ∑ _d ∈ allowedDeletions Valid s j, (X : Polynomial ℝ) ^ j * (1 - X) ^ (s.card - j) := by
      simp [nsmul_eq_mul]
    _ = _ := sum_congr rfl (fun d hd => by rw [constant d hd])

theorem thinningPolynomial_of_invalid (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {s : Finset α} (invalid : ¬ Valid s) :
    thinningPolynomial Valid s = 0 := by
  rw [thinningPolynomial_eq_sum_deletions]
  have noDeletions : s.powerset.filter (fun d => Valid (s \ d)) = ∅ :=
    filter_eq_empty_iff.mpr (fun _ _ valid => invalid (upward sdiff_subset valid))
  rw [noDeletions, sum_empty]

private theorem coeff_one_sub_X_pow (n k : ℕ) :
    ((1 - X : Polynomial ℝ) ^ n).coeff k = (-1 : ℝ) ^ k * n.choose k := by
  induction n generalizing k with
  | zero => rw [pow_zero, coeff_one]; cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [pow_succ', sub_mul, ih]
    | succ k =>
      rw [pow_succ', sub_mul, one_mul, coeff_sub, coeff_X_mul, ih, ih,
        Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

theorem thinningPolynomial_coeff (Valid : Finset α → Prop) [DecidablePred Valid]
    (s : Finset α) (k : ℕ) :
    (thinningPolynomial Valid s).coeff k =
      ∑ j ∈ range (k + 1), ((allowedDeletions Valid s j).card : ℝ) *
        ((-1 : ℝ) ^ (k - j) * (s.card - j).choose (k - j)) := by
  let term (j : ℕ) := ((allowedDeletions Valid s j).card : ℝ) *
    (if j ≤ k then ((1 - X : Polynomial ℝ) ^ (s.card - j)).coeff (k - j) else 0)
  let bound := max k s.card + 1
  have extend : ∑ j ∈ range (s.card + 1), term j = ∑ j ∈ range bound, term j := by
    apply sum_subset (range_mono (Nat.succ_le_succ (le_max_right k s.card)))
    intro j _ h
    have emptyDeletions : s.powersetCard j = ∅ :=
      powersetCard_eq_empty.mpr (Nat.lt_of_not_ge (by simpa [mem_range] using h))
    simp [term, allowedDeletions, emptyDeletions]
  have restrict : ∑ j ∈ range (k + 1), term j = ∑ j ∈ range bound, term j := by
    apply sum_subset (range_mono (Nat.succ_le_succ (le_max_left k s.card)))
    intro j _ h
    have h' : ¬ j ≤ k := by simpa [mem_range, Nat.lt_succ_iff] using h
    simp [term, h']
  simp only [thinningPolynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow_mul']
  calc
    _ = ∑ j ∈ range (k + 1), term j := extend.trans restrict.symm
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      dsimp only [term]
      rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj)), coeff_one_sub_X_pow]

private theorem allowedDeletions_card_zero (Valid : Finset α → Prop) [DecidablePred Valid]
    {s : Finset α} (hs : Valid s) : (allowedDeletions Valid s 0).card = 1 := by
  rw [allowedDeletions, powersetCard_zero, filter_singleton, sdiff_empty,
    ite_eq_left hs, card_singleton]

private theorem allowedDeletions_card_one (Valid : Finset α → Prop) [DecidablePred Valid]
    (s : Finset α) : (allowedDeletions Valid s 1).card = (removable Valid s).card := by
  symm
  apply card_nbij (fun x => ({x} : Finset α))
  · intro x hx
    obtain ⟨hx, hv⟩ := mem_filter.mp hx
    simp [allowedDeletions, mem_powersetCard, hx, sdiff_singleton_eq_erase, hv]
  · intro x _ y _ h
    simpa using h
  · intro d hd
    obtain ⟨subset, cardinality⟩ := mem_powersetCard.mp (mem_filter.mp hd).1
    obtain ⟨x, rfl⟩ := card_eq_one.mp cardinality
    exact ⟨x, mem_filter.mpr ⟨subset (mem_singleton_self x),
      by simpa [sdiff_singleton_eq_erase] using (mem_filter.mp hd).2⟩, rfl⟩

/-- A pair of individually removable elements whose joint deletion makes the set invalid. -/
def obstructingPairs (Valid : Finset α → Prop) [DecidablePred Valid]
    (s : Finset α) : Finset (Finset α) :=
  ((removable Valid s).powersetCard 2).filter fun d => ¬ Valid (s \ d)

private theorem allowedDeletions_card_two (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) (s : Finset α) :
    (allowedDeletions Valid s 2).card + (obstructingPairs Valid s).card =
      (removable Valid s).card.choose 2 := by
  have allowed :
      allowedDeletions Valid s 2 =
        ((removable Valid s).powersetCard 2).filter fun d => Valid (s \ d) := by
    ext d
    simp only [allowedDeletions, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨subset, cardinality⟩, valid⟩
      refine ⟨⟨fun x hx => mem_filter.mpr ⟨subset hx, upward ?_ valid⟩, cardinality⟩, valid⟩
      intro y hy
      exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hy).2 (eq ▸ hx), (mem_sdiff.mp hy).1⟩
    · rintro ⟨⟨subset, cardinality⟩, valid⟩
      exact ⟨⟨fun x hx => (mem_filter.mp (subset hx)).1, cardinality⟩, valid⟩
  rw [allowed, obstructingPairs, card_filter_add_card_filter_not, card_powersetCard]

/-- The probability polynomial for a valid set has constant coefficient one. -/
theorem thinning_coeff_zero (Valid : Finset α → Prop) [DecidablePred Valid]
    {s : Finset α} (valid : Valid s) :
    (thinningPolynomial Valid s).coeff 0 = 1 := by
  simp [thinningPolynomial_coeff Valid s 0, allowedDeletions_card_zero Valid valid]

/-- The linear coefficient is minus the number of essential elements. -/
theorem thinning_coeff_one (Valid : Finset α → Prop) [DecidablePred Valid]
    {s : Finset α} (valid : Valid s) :
    (thinningPolynomial Valid s).coeff 1 = -((essential Valid s).card : ℝ) := by
  have counts := congrArg (Nat.cast : ℕ → ℝ) (card_removable_add_card_essential Valid s)
  rw [thinningPolynomial_coeff Valid s 1]
  simp [sum_range_succ, allowedDeletions_card_zero Valid valid, allowedDeletions_card_one]
  push_cast at counts
  linarith

/-- The quadratic coefficient counts pairs of essential elements and subtracts the
pairs of individually removable elements whose joint deletion makes the set invalid. -/
theorem thinning_coeff_two (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {s : Finset α} (valid : Valid s) :
    (thinningPolynomial Valid s).coeff 2 =
      ((essential Valid s).card.choose 2 : ℝ) - (obstructingPairs Valid s).card := by
  have counts := congrArg (Nat.cast : ℕ → ℝ) (card_removable_add_card_essential Valid s)
  have pairs := congrArg (Nat.cast : ℕ → ℝ) (allowedDeletions_card_two Valid upward s)
  push_cast at counts pairs
  rw [Nat.cast_choose_two] at pairs
  have castPred :
      ((s.card - 1 : ℕ) : ℝ) * (removable Valid s).card =
        ((s.card : ℝ) - 1) * (removable Valid s).card := by
    by_cases h : 1 ≤ s.card
    · rw [Nat.cast_sub h, Nat.cast_one]
    · have hs : s = ∅ := card_eq_zero.mp (by omega)
      simp [hs, removable]
  rw [thinningPolynomial_coeff Valid s 2]
  norm_num [sum_range_succ, allowedDeletions_card_zero Valid valid, allowedDeletions_card_one,
    Nat.cast_choose_two]
  nlinarith only [counts, pairs, castPred, congrArg (fun x => x * (s.card : ℝ)) counts,
    congrArg (fun x => x * ((removable Valid s).card : ℝ)) counts,
    congrArg (fun x => x * ((essential Valid s).card : ℝ)) counts]

end DominationUnimodality
