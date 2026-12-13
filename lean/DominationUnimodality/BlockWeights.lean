module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp

/-! The exact product weights of good and bad block statuses. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {C : I → Type*} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The indices where a block's selection is outside its good choices. -/
def badBlockStatus (good : ∀ i, Finset (C i)) (selection : ∀ i, C i) : Finset I :=
  univ.filter fun i => selection i ∉ good i

/-- The product of the good-choice counts normalizes the status weights. -/
noncomputable def goodBlockNormalizer (good : ∀ i, Finset (C i)) : ℝ :=
  ∏ i, ((good i).card : ℝ)

/-- The per-block relative weight of a bad selection. -/
noncomputable def badBlockWeight (good : ∀ i, Finset (C i)) (i : I) : ℝ :=
  (Fintype.card (C i) : ℝ) / (good i).card - 1

/-- Fixing a bad-block status restricts each block to one of two disjoint
families. Counting the choices factors over the blocks. -/
theorem card_badBlockStatus (good : ∀ i, Finset (C i)) (bad : Finset I) :
    ((univ : Finset (∀ i, C i)).filter fun s => badBlockStatus good s = bad).card =
      ∏ i, if i ∈ bad then Fintype.card (C i) - (good i).card else (good i).card := by
  let allowed (i : I) := if i ∈ bad then univ \ good i else good i
  have exactChoices : (univ : Finset (∀ i, C i)).filter (fun s => badBlockStatus good s = bad) =
      Fintype.piFinset allowed := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
    apply forall_congr'
    intro i
    by_cases h : i ∈ bad <;> simp [badBlockStatus, allowed, h]
  rw [exactChoices, Fintype.card_piFinset]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ bad <;> simp [allowed, h, card_sdiff_of_subset (subset_univ (good i))]

/-- Relative to the all-good count, each bad block contributes its own
bad-to-good ratio. -/
theorem normalized_badBlockStatus (good : ∀ i, Finset (C i)) (bad : Finset I)
    (positive : ∀ i, (good i).Nonempty) :
    (((univ : Finset (∀ i, C i)).filter fun s => badBlockStatus good s = bad).card : ℝ) /
        goodBlockNormalizer good =
      ∏ i ∈ bad, badBlockWeight good i := by
  rw [card_badBlockStatus, Nat.cast_prod, goodBlockNormalizer, ← prod_div_distrib]
  have each (i : I) :
      ((if i ∈ bad then Fintype.card (C i) - (good i).card else (good i).card : ℕ) : ℝ) /
        (good i).card = if i ∈ bad then badBlockWeight good i else 1 := by
    have denominator : ((good i).card : ℝ) ≠ 0 :=
      by exact_mod_cast Nat.ne_of_gt (card_pos.mpr (positive i))
    by_cases h : i ∈ bad
    · simp only [h, ite_true, Nat.cast_sub (card_le_univ (good i)), badBlockWeight]
      rw [sub_div, div_self denominator]
    · simp [h, div_self denominator]
  simp_rw [each]
  rw [prod_ite]
  simp

/-- Sum the relative product weights over all allowed block statuses. -/
theorem normalized_block_total (good : ∀ i, Finset (C i)) (Allowed : Finset I → Prop)
    [DecidablePred Allowed] (positive : ∀ i, (good i).Nonempty) :
    (((univ : Finset (∀ i, C i)).filter fun s => Allowed (badBlockStatus good s)).card : ℝ) /
        goodBlockNormalizer good =
      ∑ bad ∈ univ with Allowed bad, ∏ i ∈ bad, badBlockWeight good i := by
  let accepted := (univ : Finset (∀ i, C i)).filter fun s => Allowed (badBlockStatus good s)
  let statuses := (univ : Finset (Finset I)).filter Allowed
  have summation := (sum_fiberwise_of_maps_to (s := accepted) (t := statuses)
    (g := badBlockStatus good) (fun s hs => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩)
    (fun _ => (1 : ℝ))).symm
  have fiber (S : Finset I) (hS : S ∈ statuses) :
      (accepted.filter fun s => badBlockStatus good s = S) =
        univ.filter (fun s => badBlockStatus good s = S) := by
    ext s
    have allowed := (mem_filter.mp hS).2
    simp only [accepted, mem_filter, mem_univ, true_and]
    aesop
  change (accepted.card : ℝ) / _ = ∑ bad ∈ statuses, _
  simp only [sum_const, nsmul_eq_mul, mul_one] at summation
  rw [summation, sum_div]
  apply sum_congr rfl
  intro S hS
  rw [fiber S hS, normalized_badBlockStatus good S positive]

end DominationUnimodality
