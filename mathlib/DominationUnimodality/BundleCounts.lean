module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-! Exact counts for occupied and empty bundles of a fixed width. -/

@[expose] public section

open Finset

namespace DominationUnimodality

/-- The empty bundles in a selection given separately on each of q bundles. -/
def emptyBundleIndices {q s : ℕ} (pick : Fin q → Finset (Fin s)) : Finset (Fin q) :=
  univ.filter fun i => pick i = ∅

/-- All choices on each of q bundles of width s. -/
def allBundleSelections (q s : ℕ) : Finset (Fin q → Finset (Fin s)) :=
  Fintype.piFinset (fun _ : Fin q => (univ : Finset (Fin s)).powerset)

@[simp] theorem mem_allBundleSelections {q s : ℕ} (f : Fin q → Finset (Fin s)) :
    f ∈ allBundleSelections q s := by simp [allBundleSelections]

private theorem card_nonempty_subsets (s : ℕ) :
    (((univ : Finset (Fin s)).powerset).filter Finset.Nonempty).card = 2^s - 1 := by
  have partition := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin s)).powerset) Finset.Nonempty
  have empty : ((univ : Finset (Fin s)).powerset).filter (fun z => ¬ z.Nonempty) = {∅} := by
    ext z
    simp [not_nonempty_iff_eq_empty]
  rw [empty, card_singleton, card_powerset, card_univ, Fintype.card_fin] at partition
  omega

/-- For a fixed empty-bundle pattern, each remaining bundle has 2^s-1
independent choices. -/
theorem card_selections_with_emptyBundleIndices {q s : ℕ} (empty : Finset (Fin q)) :
    ((allBundleSelections q s).filter fun pick =>
      emptyBundleIndices pick = empty).card =
      (2^s - 1)^(q - empty.card) := by
  let choices (i : Fin q) : Finset (Finset (Fin s)) :=
    if i ∈ empty then {∅} else (univ : Finset (Fin s)).powerset.filter Finset.Nonempty
  have same : (allBundleSelections q s).filter
      (fun pick => emptyBundleIndices pick = empty) = Fintype.piFinset choices := by
    ext f
    simp only [mem_filter, mem_allBundleSelections, true_and, Fintype.mem_piFinset]
    rw [Finset.ext_iff]
    simp only [emptyBundleIndices, mem_filter, mem_univ, true_and]
    apply forall_congr'
    intro i
    by_cases h : i ∈ empty <;> simp [choices, h, nonempty_iff_ne_empty]
  rw [same, Fintype.card_piFinset]
  have choice_card (i : Fin q) : (choices i).card = if i ∈ empty then 1 else 2^s - 1 := by
    by_cases h : i ∈ empty
    · simp [choices, h]
    · simp only [choices, ite_eq_right h, card_nonempty_subsets]
  simp_rw [choice_card]
  rw [prod_ite]
  have eq : (univ.filter (fun i => i ∉ empty)) = univ \ empty := by ext i; simp
  simp [eq, card_sdiff_of_subset (subset_univ empty)]

/-- The good-block count is the all-nonempty special case. -/
theorem card_good_bundle_block (q s : ℕ) :
    ((allBundleSelections q s).filter fun pick =>
      ∀ i, (pick i).Nonempty).card = (2^s - 1)^q := by
  have same : (allBundleSelections q s).filter
      (fun pick => ∀ i, (pick i).Nonempty) =
        (allBundleSelections q s).filter (fun pick => emptyBundleIndices pick = ∅) := by
    ext f
    simp [emptyBundleIndices, eq_empty_iff_forall_notMem, nonempty_iff_ne_empty]
  rw [same, card_selections_with_emptyBundleIndices, card_empty, Nat.sub_zero]

/-- The number of selections with exactly k empty bundles. This is the
binomial factor in the ordinary-domination transfer. -/
theorem card_selections_with_empty_count (q s k : ℕ) :
    ((allBundleSelections q s).filter fun pick =>
      (emptyBundleIndices pick).card = k).card =
      q.choose k * (2^s - 1)^(q - k) := by
  let states := (univ : Finset (Fin q)).powersetCard k
  let selections := (allBundleSelections q s).filter
    (fun pick => (emptyBundleIndices pick).card = k)
  have maps : ∀ f ∈ selections, emptyBundleIndices f ∈ states := by
    intro f hf
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hf).2⟩
  have fiber (T : Finset (Fin q)) (hT : T ∈ states) :
      (selections.filter fun f => emptyBundleIndices f = T) =
        (allBundleSelections q s).filter (fun f => emptyBundleIndices f = T) := by
    ext f
    have cardT := (mem_powersetCard.mp hT).2
    simp only [selections, mem_filter, mem_allBundleSelections, true_and]
    aesop
  have sum := (sum_fiberwise_of_maps_to (s := selections) (t := states)
    (g := emptyBundleIndices) maps (fun _ => (1 : ℕ))).symm
  change selections.card = _
  calc
    _ = ∑ _f ∈ selections, (1 : ℕ) := by simp
    _ = ∑ T ∈ states, ∑ _f ∈ selections.filter (fun f => emptyBundleIndices f = T), (1 : ℕ) := sum
    _ = ∑ _T ∈ states, (2^s - 1)^(q - k) := by
      apply sum_congr rfl
      intro T hT
      rw [fiber T hT]
      simp [card_selections_with_emptyBundleIndices, (mem_powersetCard.mp hT).2]
    _ = _ := by simp [states]

end DominationUnimodality
