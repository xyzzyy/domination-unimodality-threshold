module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Counts on adjacent ranks of an upward-closed family of finite sets. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The valid sets of size `k` for the predicate `Valid`. -/
def rank (Valid : Finset α → Prop) [DecidablePred Valid] (k : ℕ) : Finset (Finset α) :=
  (univ.powersetCard k).filter Valid

omit [DecidableEq α] in
theorem mem_rank {Valid : Finset α → Prop} [DecidablePred Valid] {k : ℕ} {s : Finset α} :
    s ∈ rank Valid k ↔ s.card = k ∧ Valid s := by
  simp [rank, mem_powersetCard]

/-- The vertices whose deletion keeps the set valid. -/
def removable (Valid : Finset α → Prop) [DecidablePred Valid] (s : Finset α) : Finset α :=
  s.filter fun x => Valid (s.erase x)

/-- The vertices whose deletion makes the set invalid. -/
def essential (Valid : Finset α → Prop) [DecidablePred Valid] (s : Finset α) : Finset α :=
  s.filter fun x => ¬ Valid (s.erase x)

omit [Fintype α] in
theorem card_removable_add_card_essential (Valid : Finset α → Prop) [DecidablePred Valid]
    (s : Finset α) :
    (removable Valid s).card + (essential Valid s).card = s.card := by
  simpa [removable, essential] using
    card_filter_add_card_filter_not (s := s) (p := fun x => Valid (s.erase x))

/-- The elements outside `s` that make the enlarged set valid. -/
def additions (Valid : Finset α → Prop) [DecidablePred Valid] (s : Finset α) : Finset α :=
  (univ \ s).filter fun x => Valid (insert x s)

/-- Sum weights on the edges between adjacent ranks by either endpoint. -/
theorem rank_edge_sum_filtered {M : Type*} [AddCommMonoid M]
    (Lower Upper : Finset α → Prop) [DecidablePred Lower]
    [DecidablePred Upper] (k : ℕ) (f : Finset α → Finset α → M) :
    ∑ t ∈ rank Upper (k + 1), ∑ x ∈ removable Lower t, f (t.erase x) t =
      ∑ s ∈ rank Lower k, ∑ x ∈ additions Upper s, f s (insert x s) := by
  let fromLower := (rank Lower k).sigma (additions Upper)
  let fromUpper := (rank Upper (k + 1)).sigma (removable Lower)
  have count : ∑ s ∈ fromLower, f s.1 (insert s.2 s.1) =
      ∑ t ∈ fromUpper, f (t.1.erase t.2) t.1 := by
    refine sum_nbij' (fun s => ⟨insert s.2 s.1, s.2⟩) (fun t => ⟨t.1.erase t.2, t.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨s, x⟩ hs
      have h : s ∈ rank Lower k ∧ x ∈ additions Upper s := mem_sigma.mp hs
      obtain ⟨hsize, lower⟩ := mem_rank.mp h.1
      obtain ⟨outside, upper⟩ := mem_filter.mp h.2
      have hx : x ∉ s := (mem_sdiff.mp outside).2
      apply mem_sigma.mpr
      constructor
      · exact mem_rank.mpr ⟨by simpa [hsize] using card_insert_of_notMem hx, upper⟩
      · have erase : (insert x s).erase x = s := erase_insert hx
        simp [removable, erase, lower]
    · rintro ⟨t, x⟩ ht
      have h : t ∈ rank Upper (k + 1) ∧ x ∈ removable Lower t := mem_sigma.mp ht
      obtain ⟨hsize, upper⟩ := mem_rank.mp h.1
      obtain ⟨hx, lower⟩ := mem_filter.mp h.2
      have erasedSize := card_erase_add_one hx
      have erasedRank : (t.erase x).card = k := by omega
      exact mem_sigma.mpr ⟨mem_rank.mpr ⟨erasedRank, lower⟩,
        by simp [additions, insert_erase hx, upper]⟩
    · rintro ⟨s, x⟩ hs
      have h : s ∈ rank Lower k ∧ x ∈ additions Upper s := mem_sigma.mp hs
      have hx : x ∉ s := (mem_sdiff.mp (mem_filter.mp h.2).1).2
      simp [erase_insert hx]
    · rintro ⟨t, x⟩ ht
      have h : t ∈ rank Upper (k + 1) ∧ x ∈ removable Lower t := mem_sigma.mp ht
      have hx : x ∈ t := (mem_filter.mp h.2).1
      simp [insert_erase hx]
    · rintro ⟨s, x⟩ hs
      have h : s ∈ rank Lower k ∧ x ∈ additions Upper s := mem_sigma.mp hs
      have hx : x ∉ s := (mem_sdiff.mp (mem_filter.mp h.2).1).2
      simp [erase_insert hx]
  simpa only [fromLower, fromUpper, sum_sigma'] using count.symm

/-- Count the edges from lower rank sets to upper rank sets with the same predicates
in both directions. -/
theorem rank_edge_count_filtered (Lower Upper : Finset α → Prop) [DecidablePred Lower]
    [DecidablePred Upper] (k : ℕ) :
    ∑ s ∈ rank Upper (k + 1), (removable Lower s).card =
      ∑ s ∈ rank Lower k, (additions Upper s).card := by
  simpa using rank_edge_sum_filtered Lower Upper k (fun _ _ => (1 : ℕ))

/-- Count all pairs consisting of a valid set of size `k` and one unused element.
Equivalently, count valid sets of size `k+1` with one removable element. -/
theorem rank_edge_count (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) (k : ℕ) :
    ∑ s ∈ rank Valid (k + 1), (removable Valid s).card =
      (Fintype.card α - k) * (rank Valid k).card := by
  rw [rank_edge_count_filtered]
  calc
    _ = ∑ _s ∈ rank Valid k, (Fintype.card α - k) := by
      apply sum_congr rfl
      intro s hs
      have h (x : α) : Valid (insert x s) := upward (subset_insert x s) (mem_rank.mp hs).2
      simp [additions, h, card_sdiff_of_subset (subset_univ s), (mem_rank.mp hs).1]
    _ = _ := by simp [Nat.mul_comm]

/-- The number of valid sets of size `k`. -/
def rankCount (Valid : Finset α → Prop) [DecidablePred Valid] (k : ℕ) : ℕ :=
  (rank Valid k).card

/-- The uniform mean of the number of essential elements on rank `k`. -/
def meanEssential (Valid : Finset α → Prop) [DecidablePred Valid] (k : ℕ) : ℚ :=
  (∑ s ∈ rank Valid k, ((essential Valid s).card : ℚ)) / rankCount Valid k

/-- The edge count expressed in terms of the mean number of essential elements. -/
theorem rank_balance (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {k : ℕ} (hk : k ≤ Fintype.card α)
    (nonempty : 0 < rankCount Valid (k + 1)) :
    (rankCount Valid (k + 1) : ℚ) * ((k : ℚ) + 1 - meanEssential Valid (k + 1)) =
      ((Fintype.card α : ℚ) - k) * rankCount Valid k := by
  have total : ∑ s ∈ rank Valid (k + 1),
      (((removable Valid s).card : ℚ) + (essential Valid s).card) =
      (rankCount Valid (k + 1) : ℚ) * ((k : ℚ) + 1) := by
    calc
      _ = ∑ _s ∈ rank Valid (k + 1), ((k : ℚ) + 1) := by
        apply sum_congr rfl
        intro s hs
        exact_mod_cast (card_removable_add_card_essential Valid s).trans (mem_rank.mp hs).1
      _ = _ := by simp [rankCount, nsmul_eq_mul]
  have edges := congrArg (Nat.cast : ℕ → ℚ) (rank_edge_count Valid upward k)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hk] at edges
  rw [sum_add_distrib] at total
  rw [meanEssential, mul_sub, mul_div_cancel₀]
  · simpa [rankCount] using (sub_eq_iff_eq_add.mpr total.symm).trans edges
  · exact_mod_cast Nat.ne_of_gt nonempty

/-- At a populated rank, the coefficient rises through rank `k+1` precisely when the
mean number of essential elements exceeds `2k+1-n`. -/
theorem rankCount_lt_succ_iff (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {k : ℕ} (hk : k < Fintype.card α)
    (nonempty : 0 < rankCount Valid (k + 1)) :
    rankCount Valid k < rankCount Valid (k + 1) ↔
      2 * (k : ℚ) + 1 - Fintype.card α < meanEssential Valid (k + 1) := by
  have hn : 0 < (Fintype.card α : ℚ) - (k : ℚ) := sub_pos.mpr (by exact_mod_cast hk)
  have ha : 0 < (rankCount Valid (k + 1) : ℚ) := by exact_mod_cast nonempty
  have balance := rank_balance Valid upward hk.le nonempty
  have centered :
      ((Fintype.card α : ℚ) - k) * ((rankCount Valid (k + 1) : ℚ) - rankCount Valid k) =
      (rankCount Valid (k + 1) : ℚ) *
        (meanEssential Valid (k + 1) - (2 * (k : ℚ) + 1 - Fintype.card α)) := by
    nlinarith only [balance]
  rw [← Nat.cast_lt (α := ℚ), ← sub_pos, ← sub_pos
    (a := meanEssential Valid (k + 1)), ← mul_pos_iff_of_pos_left hn, centered,
    mul_pos_iff_of_pos_left ha]

/-- Coefficients are nondecreasing below the central rank. -/
theorem rankCount_le_succ_of_below_center (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {k : ℕ} (hk : 2 * k + 1 ≤ Fintype.card α) :
    rankCount Valid k ≤ rankCount Valid (k + 1) := by
  have edgeBound :
      (Fintype.card α - k) * rankCount Valid k ≤ (k + 1) * rankCount Valid (k + 1) := by
    rw [rankCount, ← rank_edge_count Valid upward k]
    calc
      _ ≤ ∑ _s ∈ rank Valid (k + 1), (k + 1) := by
        apply sum_le_sum
        intro s hs
        exact (card_filter_le s _).trans_eq (mem_rank.mp hs).1
      _ = _ := by simp [Nat.mul_comm, rankCount]
  have combined := (Nat.mul_le_mul_right (rankCount Valid k) (show k + 1 ≤
    Fintype.card α - k by omega)).trans edgeBound
  exact Nat.le_of_mul_le_mul_left combined (by omega)

/-- The number of one-element additions that turn an invalid set of size `k` into
a valid set. -/
def repairCount (Valid : Finset α → Prop) [DecidablePred Valid] (k : ℕ) : ℕ :=
  ∑ s ∈ rank (fun t => ¬ Valid t) k, (additions Valid s).card

theorem rank_repair_balance (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) (k : ℕ) :
    (k + 1) * rankCount Valid (k + 1) =
      (Fintype.card α - k) * rankCount Valid k + repairCount Valid k := by
  have repairs : ∑ s ∈ rank Valid (k + 1), (essential Valid s).card = repairCount Valid k :=
    rank_edge_count_filtered (fun t => ¬ Valid t) Valid k
  simp only [rankCount]
  rw [← repairs, ← rank_edge_count Valid upward k, ← sum_add_distrib]
  calc
    _ = ∑ _s ∈ rank Valid (k + 1), (k + 1) := by
      simp [Nat.mul_comm]
    _ = _ := by
      apply sum_congr rfl
      intro s hs
      exact (mem_rank.mp hs).1.symm.trans (card_removable_add_card_essential Valid s).symm

/-- Above the central rank, the coefficients decrease weakly whenever the number of
one-element repairs is at most the number of valid lower rank sets. -/
theorem rankCount_succ_le_of_repairCount_le (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {k : ℕ} (hk : Fintype.card α ≤ 2 * k)
    (repairs : repairCount Valid k ≤ rankCount Valid k) :
    rankCount Valid (k + 1) ≤ rankCount Valid k := by
  apply Nat.le_of_mul_le_mul_left (c := k + 1) _ (by omega)
  rw [rank_repair_balance Valid upward]
  calc
    _ ≤ (Fintype.card α - k) * rankCount Valid k + rankCount Valid k :=
      Nat.add_le_add_left repairs _
    _ = (Fintype.card α - k + 1) * rankCount Valid k := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end DominationUnimodality
