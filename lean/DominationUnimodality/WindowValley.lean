module

public import DominationUnimodality.Valley
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Three ordered windows of equal size certify a strict valley by their masses. -/

@[expose] public section

open Finset

namespace DominationUnimodality

/-- If the sum in each outer window exceeds the sum in the middle window,
the minimum middle coefficient lies strictly below both outer maxima. -/
theorem strictValley_of_window_sums (a : ℕ → ℕ) (left middle right : Finset ℕ)
    (nonempty : middle.Nonempty)
    (left_card : left.card = middle.card) (right_card : right.card = middle.card)
    (left_order : ∀ i ∈ left, ∀ j ∈ middle, i < j)
    (right_order : ∀ j ∈ middle, ∀ k ∈ right, j < k)
    (left_sum : (∑ j ∈ middle, a j) < ∑ i ∈ left, a i)
    (right_sum : (∑ j ∈ middle, a j) < ∑ k ∈ right, a k) :
    ∃ i j k, i < j ∧ j < k ∧ a j < min (a i) (a k) := by
  obtain ⟨j, hj, hmin⟩ := exists_min_image middle a nonempty
  have lower : middle.card * a j ≤ ∑ r ∈ middle, a r := by
    simpa using (sum_le_sum (s := middle) (f := fun _ => a j) (g := a) (fun r hr => hmin r hr))
  have above (outer : Finset ℕ) (card_eq : outer.card = middle.card)
      (larger : (∑ r ∈ middle, a r) < ∑ r ∈ outer, a r) : ∃ r ∈ outer, a j < a r := by
    by_contra! none
    have upper : (∑ r ∈ outer, a r) ≤ outer.card * a j := by
      simpa using (sum_le_sum (s := outer) (f := a) (g := fun _ => a j) (fun r hr => none r hr))
    rw [card_eq] at upper
    exact (not_le_of_gt larger) (upper.trans lower)
  obtain ⟨i, hi, hai⟩ := above left left_card left_sum
  obtain ⟨k, hk, hak⟩ := above right right_card right_sum
  exact ⟨i, j, k, left_order i hi j hj, right_order j hj k hk, lt_min hai hak⟩

/-- Group the observations in a window by their sizes. -/
theorem sum_count_by_size {Ω : Type*} (choices : Finset Ω) (size : Ω → ℕ)
    (window : Finset ℕ) :
    ∑ k ∈ window, (choices.filter fun s => size s = k).card =
      (choices.filter fun s => size s ∈ window).card := by
  let inside := choices.filter fun s => size s ∈ window
  have fibers (k : ℕ) (hk : k ∈ window) :
      (inside.filter fun s => size s = k) = choices.filter fun s => size s = k := by
    ext s
    simp only [inside, mem_filter]
    aesop
  have regroup := sum_fiberwise_of_maps_to (s := inside) (t := window) (g := size)
    (fun s hs => (mem_filter.mp hs).2) (fun _ => (1 : ℕ))
  have regroup' : ∑ k ∈ window, (inside.filter fun s => size s = k).card = inside.card := by
    simpa using regroup
  change _ = inside.card
  rw [← regroup']
  apply sum_congr rfl
  intro k hk
  rw [fibers k hk]

/-- If each outer window contains at least 7/20 of all choices, the middle
window contains at most 3/10. The ratio tests use only integer arithmetic. -/
theorem strictValley_of_outer_window_counts {Ω : Type*} (choices : Finset Ω)
    (present : choices.Nonempty) (size : Ω → ℕ) (left middle right : Finset ℕ)
    (nonempty : middle.Nonempty)
    (left_card : left.card = middle.card) (right_card : right.card = middle.card)
    (left_order : ∀ i ∈ left, ∀ j ∈ middle, i < j)
    (right_order : ∀ j ∈ middle, ∀ k ∈ right, j < k)
    (left_mass : 7 * choices.card ≤ 20 * (choices.filter fun s => size s ∈ left).card)
    (right_mass : 7 * choices.card ≤ 20 * (choices.filter fun s => size s ∈ right).card) :
    let a (k : ℕ) := (choices.filter fun s => size s = k).card
    ∃ i j k, i < j ∧ j < k ∧ a j < min (a i) (a k) := by
  classical
  let L := choices.filter fun s => size s ∈ left
  let M := choices.filter fun s => size s ∈ middle
  let R := choices.filter fun s => size s ∈ right
  have ml : Disjoint L M := disjoint_left.mpr
    (fun s hL hM => (not_lt_of_ge le_rfl)
      (left_order (size s) (mem_filter.mp hL).2 (size s) (mem_filter.mp hM).2))
  have mr : Disjoint M R := disjoint_left.mpr
    (fun s hM hR => (not_lt_of_ge le_rfl)
      (right_order (size s) (mem_filter.mp hM).2 (size s) (mem_filter.mp hR).2))
  have lr : Disjoint L R := by
    obtain ⟨k, hk⟩ := nonempty
    exact disjoint_left.mpr (fun s hL hR => (not_lt_of_ge le_rfl)
      ((left_order (size s) (mem_filter.mp hL).2 k hk).trans
        (right_order k hk (size s) (mem_filter.mp hR).2)))
  have union : L.card + M.card + R.card ≤ choices.card := by
    rw [← card_union_of_disjoint ml, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨lr, mr⟩)]
    exact card_le_card
      (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
  have positive : 0 < choices.card := card_pos.mpr present
  change 7 * choices.card ≤ 20 * L.card at left_mass
  change 7 * choices.card ≤ 20 * R.card at right_mass
  apply strictValley_of_window_sums _ left middle right nonempty left_card right_card left_order right_order
  · rw [sum_count_by_size, sum_count_by_size]
    change M.card < L.card
    omega
  · rw [sum_count_by_size, sum_count_by_size]
    change M.card < R.card
    omega

end DominationUnimodality
