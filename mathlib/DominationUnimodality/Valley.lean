module

public import DominationUnimodality.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second-moment criterion that rules out a strict valley. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- Adding elements to a valid set can only remove essential elements. -/
theorem essential_subset_of_subset (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {s t : Finset α} (hs : Valid s) (hst : s ⊆ t) :
    essential Valid t ⊆ essential Valid s := by
  intro x hx
  have hInvalid := (mem_filter.mp hx).2
  apply mem_filter.mpr
  constructor
  · by_contra hn
    exact hInvalid (upward (subset_erase.mpr ⟨hst, hn⟩) hs)
  · exact fun h => hInvalid (upward (erase_subset_erase x hst) h)

/-- Raw second moment of the number of essential elements at a valid rank. -/
def meanEssentialSq (Valid : Finset α → Prop) [DecidablePred Valid] (k : ℕ) : ℚ :=
  (∑ s ∈ rank Valid k, ((essential Valid s).card : ℚ) ^ 2) / rankCount Valid k

/-- Weight each extension of a valid set by the number of essential elements at
its upper endpoint. This is bounded by the corresponding lower-endpoint sum. -/
theorem weighted_essential_bound (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {k : ℕ} (hk : k ≤ Fintype.card α) :
    ∑ t ∈ rank Valid (k + 1), ((k : ℚ) + 1 - (essential Valid t).card) *
        (essential Valid t).card ≤
      ((Fintype.card α : ℚ) - k) * ∑ s ∈ rank Valid k, ((essential Valid s).card : ℚ) := by
  calc
    _ = ∑ t ∈ rank Valid (k + 1), ∑ _x ∈ removable Valid t,
        ((essential Valid t).card : ℚ) := by
      apply sum_congr rfl
      intro t ht
      have h := (card_removable_add_card_essential Valid t).trans (mem_rank.mp ht).1
      have hr : ((removable Valid t).card : ℚ) + (essential Valid t).card = (k : ℚ) + 1 := by
        exact_mod_cast h
      rw [sum_const, nsmul_eq_mul, ← eq_sub_iff_add_eq.mpr hr]
    _ = ∑ s ∈ rank Valid k, ∑ x ∈ additions Valid s,
        ((essential Valid (insert x s)).card : ℚ) :=
      rank_edge_sum_filtered Valid Valid k (fun _ t => ((essential Valid t).card : ℚ))
    _ ≤ ∑ s ∈ rank Valid k, ∑ _x ∈ additions Valid s, ((essential Valid s).card : ℚ) := by
      apply sum_le_sum
      intro s hs
      apply sum_le_sum
      intro x _
      exact_mod_cast card_le_card
        (essential_subset_of_subset Valid upward (mem_rank.mp hs).2 (subset_insert x s))
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s hs
      have h (x : α) : Valid (insert x s) := upward (subset_insert x s) (mem_rank.mp hs).2
      have ha : (additions Valid s).card = Fintype.card α - k := by
        simp [additions, h, card_sdiff_of_subset (subset_univ s), (mem_rank.mp hs).1]
      rw [sum_const, nsmul_eq_mul, ha, Nat.cast_sub hk]

/-- The first moment is bounded by the raw second moment because the count at
each set is a nonnegative integer. -/
theorem meanEssential_le_meanEssentialSq (Valid : Finset α → Prop) [DecidablePred Valid]
    (k : ℕ) : meanEssential Valid k ≤ meanEssentialSq Valid k := by
  unfold meanEssential meanEssentialSq
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro s _
  have hn : (essential Valid s).card ≤ (essential Valid s).card ^ 2 := by
    cases h : (essential Valid s).card with
    | zero => simp
    | succ a =>
        rw [pow_two]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos a)
  exact_mod_cast hn

private theorem rank_sum_essential (Valid : Finset α → Prop) [DecidablePred Valid]
    {k : ℕ} (h : 0 < rankCount Valid k) :
    ∑ s ∈ rank Valid k, ((essential Valid s).card : ℚ) =
      (rankCount Valid k : ℚ) * meanEssential Valid k := by
  unfold meanEssential
  rw [mul_div_cancel₀]
  exact_mod_cast Nat.ne_of_gt h

private theorem rank_sum_essential_sq (Valid : Finset α → Prop) [DecidablePred Valid]
    {k : ℕ} (h : 0 < rankCount Valid k) :
    ∑ s ∈ rank Valid k, ((essential Valid s).card : ℚ) ^ 2 =
      (rankCount Valid k : ℚ) * meanEssentialSq Valid k := by
  unfold meanEssentialSq
  rw [mul_div_cancel₀]
  exact_mod_cast Nat.ne_of_gt h

/-- The mean increment times the mean predecessor count is bounded by the
variance on the upper rank. -/
theorem essential_increment_mul_le_variance (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {k : ℕ} (hk : k ≤ Fintype.card α)
    (hlo : 0 < rankCount Valid k) (hhi : 0 < rankCount Valid (k + 1)) :
    ((k : ℚ) + 1 - meanEssential Valid (k + 1)) *
        (meanEssential Valid (k + 1) - meanEssential Valid k) ≤
      meanEssentialSq Valid (k + 1) - (meanEssential Valid (k + 1)) ^ 2 := by
  have weighted := weighted_essential_bound Valid upward hk
  simp only [sub_mul, ← pow_two, sum_sub_distrib, ← mul_sum] at weighted
  rw [rank_sum_essential Valid hlo, rank_sum_essential Valid hhi,
    rank_sum_essential_sq Valid hhi] at weighted
  have hA : (0 : ℚ) < rankCount Valid (k + 1) := by exact_mod_cast hhi
  apply le_of_mul_le_mul_left _ hA
  have balance := rank_balance Valid upward hk hhi
  nlinarith only [weighted, congrArg (fun x : ℚ => x * meanEssential Valid k) balance]

/-- As in the middle range of the upper bound, a raw second moment at most
`n/8` bounds the change in the mean count by less than one. -/
theorem essential_increment_lt_one (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {k : ℕ} (hk : k < Fintype.card α)
    (central : Fintype.card α ≤ 2 * (k + 1))
    (hlo : 0 < rankCount Valid k) (hhi : 0 < rankCount Valid (k + 1))
    (moment : meanEssentialSq Valid (k + 1) ≤ (Fintype.card α : ℚ) / 8) :
    meanEssential Valid (k + 1) - meanEssential Valid k < 1 := by
  have inc := essential_increment_mul_le_variance Valid upward hk.le hlo hhi
  have meanBound := (meanEssential_le_meanEssentialSq Valid (k + 1)).trans moment
  have center : (Fintype.card α : ℚ) ≤ 2 * ((k : ℚ) + 1) := by exact_mod_cast central
  have npos : (0 : ℚ) < Fintype.card α := by exact_mod_cast Nat.zero_lt_of_lt hk
  have factorBound : (Fintype.card α : ℚ) / 8 <
      (k : ℚ) + 1 - meanEssential Valid (k + 1) := by linarith
  have factorPos : 0 ≤ (k : ℚ) + 1 - meanEssential Valid (k + 1) := by linarith
  by_contra! notSmall
  have product := mul_le_mul_of_nonneg_left notSmall factorPos
  nlinarith only [product, inc, factorBound, moment,
    sq_nonneg (meanEssential Valid (k + 1))]

/-- Every term between two larger terms is at least the smaller endpoint. -/
def NoStrictValley (a : ℕ → ℕ) : Prop :=
  ∀ i j k, i < j → j < k → min (a i) (a k) ≤ a j

private theorem step_in_interval {β : Type*} [Preorder β] {a : ℕ → β} {i j : ℕ} (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → a k ≤ a (k + 1)) : a i ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    exact (ih (fun r hr hrk => h r hr (by omega))).trans (h k hik (by omega))

/-- A sequence has no strict valley if a strict drop never precedes a strict rise. -/
theorem noStrictValley_of_no_drop_before_rise {a : ℕ → ℕ}
    (signs : ∀ i j, i < j → a (i + 1) < a i → a (j + 1) ≤ a j) :
    NoStrictValley a := by
  intro i j k hij hjk
  by_contra! h
  have hl : a j < a i := h.trans_le (min_le_left _ _)
  have hr : a j < a k := h.trans_le (min_le_right _ _)
  have drop : ∃ t, i ≤ t ∧ t < j ∧ a (t + 1) < a t := by
    by_contra! noDrop
    exact (not_le_of_gt hl) (step_in_interval hij.le noDrop)
  obtain ⟨t, _, htj, hdrop⟩ := drop
  let rev : ℕ → ℕᵒᵈ := a
  have hdec : ∀ r, j ≤ r → r < k → rev r ≤ rev (r + 1) :=
    fun r hjr _ => signs t r (htj.trans_le hjr) hdrop
  have hle : rev j ≤ rev k := step_in_interval hjk.le hdec
  exact (not_le_of_gt hr) hle

/-- A nonempty rank stays nonempty on the next layer of an upward-closed family. -/
theorem rankCount_pos_succ (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) {k : ℕ} (hk : k < Fintype.card α)
    (present : 0 < rankCount Valid k) : 0 < rankCount Valid (k + 1) := by
  by_contra! missing
  have empty : rank Valid (k + 1) = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero missing)
  have counted := rank_edge_count Valid upward k
  rw [empty, sum_empty] at counted
  have positive : 0 < (Fintype.card α - k) * (rank Valid k).card :=
    Nat.mul_pos (Nat.sub_pos_of_lt hk) present
  omega

/-- The raw second-moment estimate in the central range and the repair
criterion at the high ranks together ensure that the sequence has no strict valley. -/
theorem noStrictValley_of_middle_moment (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid)
    (moment : ∀ k, Fintype.card α ≤ 2 * k → 4 * k ≤ 3 * Fintype.card α + 3 →
      meanEssentialSq Valid k ≤ (Fintype.card α : ℚ) / 8)
    (repairs : ∀ k, 3 * Fintype.card α ≤ 4 * k → repairCount Valid k ≤ rankCount Valid k) :
    NoStrictValley (rankCount Valid) := by
  apply noStrictValley_of_no_drop_before_rise
  intro i j hij drop
  by_contra! rise
  let n := Fintype.card α
  have low : n ≤ 2 * i := by
    by_contra! h
    exact (not_le_of_gt drop) (rankCount_le_succ_of_below_center Valid upward (by omega))
  have high : 4 * j < 3 * n := by
    by_contra! h
    exact (not_le_of_gt rise) (rankCount_succ_le_of_repairCount_le Valid upward
      (by omega) (repairs j h))
  have populated (k : ℕ) (lo : i ≤ k) (hi : k ≤ n) : 0 < rankCount Valid k := by
    induction k, lo using Nat.le_induction with
    | base => omega
    | succ k _ ih =>
      exact rankCount_pos_succ Valid upward (by omega) (ih (by omega))
  let shifted (k : ℕ) : ℚ := (2 * (k : ℚ) + 1 - n) - meanEssential Valid (k + 1)
  have atDrop : 0 ≤ shifted i := by
    have sign := rankCount_lt_succ_iff Valid upward (k := i) (by omega)
      (populated (i + 1) (by omega) (by omega))
    simpa only [shifted, sub_nonneg] using le_of_not_gt
      (fun h => (not_le_of_gt drop) (sign.mpr h).le)
  have atRise : shifted j < 0 := by
    have sign := rankCount_lt_succ_iff Valid upward (k := j) (by omega)
      (populated (j + 1) (by omega) (by omega))
    exact sub_neg.mpr (sign.mp rise)
  have compare : shifted i ≤ shifted j := by
    apply step_in_interval hij.le
    intro k hk hkj
    have inc := essential_increment_lt_one Valid upward (k := k + 1)
      (by omega) (by omega) (populated (k + 1) (by omega) (by omega))
      (populated (k + 1 + 1) (by omega) (by omega))
      (moment (k + 1 + 1) (by omega) (by omega))
    simp only [shifted, Nat.cast_add, Nat.cast_one]
    linarith
  exact (not_le_of_gt atRise) (atDrop.trans compare)

/-- A finite sequence is unimodal if its adjacent terms increase weakly up
to a mode and decrease weakly after it. -/
def UnimodalThrough (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ m ≤ n, (∀ k < m, a k ≤ a (k + 1)) ∧
    (∀ k, m ≤ k → k < n → a (k + 1) ≤ a k)

theorem unimodalThrough_of_noStrictValley {a : ℕ → ℕ} (h : NoStrictValley a) (n : ℕ) :
    UnimodalThrough a n := by
  obtain ⟨m, hm, hmax⟩ := exists_max_image (range (n + 1)) a (nonempty_range_add_one)
  have mn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have maxAt (r : ℕ) (hr : r ≤ n) : a r ≤ a m := hmax r (mem_range.mpr (Nat.lt_succ_iff.mpr hr))
  refine ⟨m, mn, ?_, ?_⟩
  · intro k hkm
    by_cases next : k + 1 = m
    · rw [next]
      exact maxAt k (hkm.le.trans mn)
    · have hval := h k (k + 1) m (by omega) (by omega)
      rwa [min_eq_left (maxAt k (hkm.le.trans mn))] at hval
  · intro k hkm hkn
    by_cases mode : m = k
    · rw [← mode]
      exact maxAt (m + 1) (by omega)
    · have hval := h m k (k + 1) (by omega) (by omega)
      rwa [min_eq_right (maxAt (k + 1) (by omega))] at hval

/-- A strict valley within the coefficient range rules out every mode. -/
theorem not_unimodalThrough_of_strictValley {a : ℕ → ℕ} {i j k n : ℕ}
    (ij : i < j) (jk : j < k) (kn : k ≤ n) (valley : a j < min (a i) (a k)) :
    ¬ UnimodalThrough a n := by
  rintro ⟨m, _, rise, fall⟩
  rcases le_or_gt j m with before | after
  · have bound (u : ℕ) (lo : i ≤ u) (hi : u ≤ m) : a i ≤ a u := by
      induction u, lo using Nat.le_induction with
      | base => rfl
      | succ u _ ih => exact (ih (by omega)).trans (rise u (by omega))
    exact (not_le_of_gt (lt_min_iff.mp valley).1) (bound j ij.le before)
  · have bound (u : ℕ) (lo : j ≤ u) (hi : u ≤ n) : a u ≤ a j := by
      induction u, lo using Nat.le_induction with
      | base => rfl
      | succ u _ ih => exact (fall u (by omega) (by omega)).trans (ih (by omega))
    exact (not_le_of_gt (lt_min_iff.mp valley).2) (bound k jk.le kn)

end DominationUnimodality
