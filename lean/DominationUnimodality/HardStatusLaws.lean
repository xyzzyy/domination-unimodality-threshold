module

public import DominationUnimodality.BlockLaws
public import DominationUnimodality.SoftCountVectors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Conditional moments of the variable selection given its whole block status. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Choose each block locally from its prescribed good or bad family. -/
def blockStatusSelections (q s : I → ℕ) (bad : Finset I) : Finset (BlockBundlePick q s) :=
  Fintype.piFinset fun v =>
    if v ∈ bad then badBlockSelections (q v) (s v) else goodBlockSelections (q v) (s v)

/-- Number selected across all variable blocks. -/
noncomputable def selectedBlockSize (q s : I → ℕ) (x : BlockBundlePick q s) : ℝ :=
  ∑ v, bundleBlockSize (x v)

/-- Within a fixed status, the means add and so do the variances. -/
theorem hardStatus_moments (q s : I → ℕ) (bad : Finset I)
    (widths : ∀ v, 14 ≤ s v) (costs : ∀ v, NearBundleTarget (s v) (q v)) :
    let choices := blockStatusSelections q s bad
    let size := selectedBlockSize q s
    let meanGood (v : I) := countMean (goodBlockSelections (q v) (s v)) bundleBlockSize
    let gap (v : I) := meanGood v - countMean (badBlockSelections (q v) (s v)) bundleBlockSize
    let center := (∑ v, meanGood v) - ∑ v ∈ bad, gap v
    countMean choices size = center ∧
      countSecondMoment choices size center ≤ ∑ v, (q v : ℝ)*s v/2 := by
  let eligible (v : I) := if v ∈ bad then badBlockSelections (q v) (s v) else goodBlockSelections (q v) (s v)
  let good (v : I) := countMean (goodBlockSelections (q v) (s v)) bundleBlockSize
  let gap (v : I) := good v - countMean (badBlockSelections (q v) (s v)) bundleBlockSize
  let center := (∑ v, good v) - ∑ v ∈ bad, gap v
  have nonempty (v : I) : (eligible v).Nonempty := by
    unfold eligible
    split
    · exact badBlockSelections_nonempty _ (costs v).positive
    · exact goodBlockSelections_nonempty _ (by have h := widths v; omega)
  have centerEq : ∑ v, countMean (eligible v) bundleBlockSize = center := by
    have term (v : I) : countMean (eligible v) bundleBlockSize = good v - if v ∈ bad then gap v else 0 := by
      by_cases present : v ∈ bad <;> simp [eligible, present, gap, good]
    simp_rw [term, sum_sub_distrib, ← sum_filter]
    simp [center]
  change countMean (Fintype.piFinset eligible) (fun x => ∑ v, bundleBlockSize (x v)) = center ∧
    countSecondMoment (Fintype.piFinset eligible) (fun x => ∑ v, bundleBlockSize (x v)) center ≤ _
  constructor
  · rw [countMean_restricted_product eligible nonempty (fun _ => bundleBlockSize)]
    exact centerEq
  · rw [← centerEq, countSecondMoment_restricted_product eligible nonempty (fun _ => bundleBlockSize)]
    apply sum_le_sum
    intro v _
    unfold eligible
    split
    · exact selectedBlock_badVariance_le (widths v) (costs v)
    · have bound := countVariance_goodBlock (q v) (by have h := widths v; omega : 0 < s v)
      exact bound.trans (by
        have h : 0 ≤ (q v : ℝ)*s v := by positivity
        linarith)

end DominationUnimodality
