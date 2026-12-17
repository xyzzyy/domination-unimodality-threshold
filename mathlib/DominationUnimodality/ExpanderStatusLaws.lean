module

public import DominationUnimodality.LowerStatusCounts
public import DominationUnimodality.HardStatusLaws
public import DominationUnimodality.PhaseMeans
public import DominationUnimodality.LowerPhaseCounts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-! Transport the block-status laws to the actual expander variable sets. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {m a b q : ℕ} {r : Fin m → ℕ}

abbrev expanderWidths (m a b : ℕ) : Fin m ⊕ Fin m → ℕ :=
  Sum.elim (fun _ => a) (fun _ => b)

abbrev expanderBundleNumbers (q : ℕ) (r : Fin m → ℕ) : Fin m ⊕ Fin m → ℕ :=
  Sum.elim (fun _ => q) r

/-- Split a block's variable selection into its bundle selections. -/
def localBundleChoicesEquiv (count width : ℕ) : Finset (Fin count × Fin width) ≃ BlockChoices count width :=
  (Equiv.finsetCongr (Equiv.sigmaEquivProd _ _).symm).trans selectionEquiv

theorem localBundleChoicesEquiv_mem {count width : ℕ} (s : Finset (Fin count × Fin width))
    (i : Fin count) (x : Fin width) : x ∈ localBundleChoicesEquiv count width s i ↔ (i,x) ∈ s := by
  change x ∈ selectionFiber (s.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding) i ↔ _
  rw [mem_selectionFiber, mem_map_equiv]
  rfl

theorem localBundleChoicesEquiv_card {count width : ℕ} (s : Finset (Fin count × Fin width)) :
    bundleBlockSize (localBundleChoicesEquiv count width s) = s.card := by
  have card := selectionFiber_card (s.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding)
  rw [card_map] at card
  change (∑ i, (((localBundleChoicesEquiv count width s) i).card : ℝ)) = s.card
  rw [← Nat.cast_sum]
  exact_mod_cast card.symm

/-- A selection indexed by both block and bundle, in either order. -/
def expanderBundleChoices :
    Finset (ExpanderVariables m a b q r) ≃
      BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) :=
  expanderBlockChoices.trans (Equiv.piCongrRight fun v =>
    match v with
    | .inl _ => localBundleChoicesEquiv q a
    | .inr i => localBundleChoicesEquiv (r i) b)

theorem expanderBundleChoices_size (s : Finset (ExpanderVariables m a b q r)) :
    selectedBlockSize (expanderBundleNumbers q r) (expanderWidths m a b) (expanderBundleChoices s) = s.card := by
  unfold selectedBlockSize
  rw [expanderBlockChoices_card s, Nat.cast_sum]
  apply sum_congr rfl
  intro v _
  cases v with
  | inl i => exact localBundleChoicesEquiv_card (expanderBlockChoices s (Sum.inl i))
  | inr j => exact localBundleChoicesEquiv_card (expanderBlockChoices s (Sum.inr j))

private theorem localGood {count width : ℕ} (S : Finset (Fin count × Fin width)) :
    localBundleChoicesEquiv count width S ∈ goodBlockSelections count width ↔
      ∀ i : Fin count, ∃ x : Fin width, (i,x) ∈ S := by
  simp only [goodBlockSelections, mem_filter, mem_univ, true_and, nonempty_def]
  simp_rw [localBundleChoicesEquiv_mem]

/-- The bundle representation preserves each block's good status. -/
theorem expanderBundleChoices_good (s : Finset (ExpanderVariables m a b q r)) (v : Fin m ⊕ Fin m) :
    (expanderBundleChoices s v) ∈
        goodBlockSelections (expanderBundleNumbers q r v) (expanderWidths m a b v) ↔
      expanderBlockChoices s v ∈ expanderGoodBlockChoices a b q r v := by
  cases v with
  | inl i =>
    change localBundleChoicesEquiv q a (expanderBlockChoices s (Sum.inl i)) ∈
        goodBlockSelections q a ↔ _
    rw [localGood, expanderGoodBlockChoices, mem_filter]
    simp
  | inr j =>
    change localBundleChoicesEquiv (r j) b (expanderBlockChoices s (Sum.inr j)) ∈
        goodBlockSelections (r j) b ↔ _
    rw [localGood, expanderGoodBlockChoices, mem_filter]
    simp

/-- The selected-variable family for one fixed status, on the actual graph vertices. -/
def expanderVariableStatus (bad : Finset (Fin m ⊕ Fin m)) :
    Finset (Finset (ExpanderVariables m a b q r)) :=
  univ.filter fun s => (leftBadBlocks s).disjSum (rightBadBlocks s) = bad

private theorem expanderBundleChoices_status (s : Finset (ExpanderVariables m a b q r))
    (bad : Finset (Fin m ⊕ Fin m)) :
    expanderBundleChoices s ∈ blockStatusSelections (expanderBundleNumbers q r) (expanderWidths m a b) bad ↔
      s ∈ expanderVariableStatus bad := by
  simp only [expanderVariableStatus, mem_filter, mem_univ, true_and]
  rw [← expanderBlockStatus_eq s]
  rw [blockStatusSelections, Fintype.mem_piFinset, Finset.ext_iff]
  apply forall_congr'
  intro i
  simp only [badBlockStatus, mem_filter, mem_univ, true_and]
  by_cases ib : i ∈ bad
  · simp only [ib, ite_true, badBlockSelections, mem_sdiff, mem_univ, true_and, iff_true]
    exact not_congr (expanderBundleChoices_good s i)
  · simp only [ib, ite_false, iff_false, not_not]
    exact expanderBundleChoices_good s i

theorem expanderBundleChoices_map_status (bad : Finset (Fin m ⊕ Fin m)) :
    (expanderVariableStatus (a:=a) (b:=b) (q:=q) (r:=r) bad).map expanderBundleChoices.toEmbedding =
      blockStatusSelections (expanderBundleNumbers q r) (expanderWidths m a b) bad := by
  ext s
  rw [mem_map_equiv]
  simpa only [Equiv.apply_symm_apply] using
    (expanderBundleChoices_status (expanderBundleChoices.symm s) bad).symm

/-- The sum of the local conditional means and variances controls the
cardinality of actual selected variable sets of the given status. -/
theorem expanderVariableStatus_moments (bad : Finset (Fin m ⊕ Fin m))
    (aBig : 14 ≤ a) (bBig : 14 ≤ b) (qCost : NearBundleTarget a q) (rCost : ∀ j, NearBundleTarget b (r j)) :
    let widths := expanderWidths m a b
    let numbers := expanderBundleNumbers q r
    let good (v : Fin m ⊕ Fin m) :=
      countMean (goodBlockSelections (numbers v) (widths v)) bundleBlockSize
    let gap (v : Fin m ⊕ Fin m) := good v -
      countMean (badBlockSelections (numbers v) (widths v)) bundleBlockSize
    let center := (∑ v, good v) - ∑ v ∈ bad, gap v
    countMean (expanderVariableStatus (a:=a) (b:=b) (q:=q) (r:=r) bad) (fun s => (s.card : ℝ)) = center ∧
      countSecondMoment (expanderVariableStatus (a:=a) (b:=b) (q:=q) (r:=r) bad) (fun s => (s.card : ℝ))
        center ≤ ∑ v, (numbers v : ℝ)*widths v/2 := by
  have widths (v : Fin m ⊕ Fin m) : 14 ≤ expanderWidths m a b v := by cases v <;> assumption
  have costs (v : Fin m ⊕ Fin m) : NearBundleTarget (expanderWidths m a b v) (expanderBundleNumbers q r v) := by
    cases v with
    | inl _ => exact qCost
    | inr j => exact rCost j
  have moments := hardStatus_moments _ _ bad widths costs
  dsimp only at moments ⊢
  rw [← expanderBundleChoices_map_status (a:=a) (b:=b) (q:=q) (r:=r) bad, countMean_map,
    countSecondMoment_map] at moments
  have sizeEq : selectedBlockSize (expanderBundleNumbers q r) (expanderWidths m a b) ∘
      expanderBundleChoices.toEmbedding = (fun s => (s.card : ℝ)) := funext expanderBundleChoices_size
  rwa [sizeEq] at moments

noncomputable def expanderMeanGood (a b q : ℕ) (r : Fin m → ℕ) (v : Fin m ⊕ Fin m) : ℝ :=
  countMean (goodBlockSelections (expanderBundleNumbers q r v) (expanderWidths m a b v)) bundleBlockSize

noncomputable def expanderMeanGap (a b q : ℕ) (r : Fin m → ℕ) (v : Fin m ⊕ Fin m) : ℝ :=
  expanderMeanGood a b q r v -
    countMean (badBlockSelections (expanderBundleNumbers q r v) (expanderWidths m a b v)) bundleBlockSize

/-- Conditional mean of the variable size for a prescribed block status. -/
noncomputable def expanderStatusMean (a b q : ℕ) (r : Fin m → ℕ)
    (bad : Finset (Fin m ⊕ Fin m)) : ℝ :=
  (∑ v, expanderMeanGood a b q r v) - ∑ v ∈ bad, expanderMeanGap a b q r v

theorem expanderVariableStatus_variance (bad : Finset (Fin m ⊕ Fin m))
    (aBig : 14 ≤ a) (bBig : 14 ≤ b) (qCost : NearBundleTarget a q) (rCost : ∀ j, NearBundleTarget b (r j)) :
    countMean (expanderVariableStatus (a:=a) (b:=b) (q:=q) (r:=r) bad) (fun s => (s.card : ℝ)) =
        expanderStatusMean a b q r bad ∧
      countSecondMoment (expanderVariableStatus (a:=a) (b:=b) (q:=q) (r:=r) bad)
        (fun s => (s.card : ℝ)) (expanderStatusMean a b q r bad) ≤
          (Fintype.card (ExpanderVariables m a b q r) : ℝ)/2 := by
  have moments := expanderVariableStatus_moments bad aBig bBig qCost rCost
  refine ⟨moments.1, moments.2.trans_eq ?_⟩
  rw [Fintype.sum_sum_type, expanderVariables_card, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sum, add_div]
  simp [expanderBundleNumbers, expanderWidths, sum_const, nsmul_eq_mul, sum_div, Nat.cast_mul,
    mul_div_assoc, mul_assoc]

theorem expanderStatusMean_eq (bad : Finset (Fin m ⊕ Fin m)) :
    expanderStatusMean a b q r bad =
      statusSizeMean (∑ v, expanderMeanGood a b q r v)
        (fun i => expanderMeanGap a b q r (Sum.inl i))
        (fun i => expanderMeanGap a b q r (Sum.inr i)) bad.toLeft bad.toRight := by
  rw [expanderStatusMean, statusSizeMean,
    sum_sum_eq_sum_toLeft_add_sum_toRight bad (expanderMeanGap a b q r), sub_add_eq_sub_sub]

/-- The reference means for the all-left-bad and all-right-bad statuses
have the required gap, and the asymmetric phases stay close to them. -/
theorem expanderStatusMean_separation {d : ℕ} (dBig : 42 ≤ d) {r : Fin m → ℕ}
    (qCost : NearBundleTarget (d/3) q) (rCost : ∀ j, NearBundleTarget (d-d/3) (r j))
    (bad : Finset (Fin m ⊕ Fin m)) :
    let mean := expanderStatusMean (d/3) (d-d/3) q r
    let μL := mean ((univ : Finset (Fin m)).disjSum ∅)
    let μR := mean ((∅ : Finset (Fin m)).disjSum univ)
    let Δ := μL-μR
    100*(m:ℝ)*d ≤ Δ ∧
      (blockPhase bad.toLeft → 256*bad.toRight.card ≤ m → |mean bad-μL| ≤ Δ/32) ∧
      (blockPhase bad.toRight → 256*bad.toLeft.card ≤ m → |mean bad-μR| ≤ Δ/32) := by
  let gap := expanderMeanGap (d/3) (d-d/3) q r
  have aBounds (i : Fin m) := selectedBlock_gap_bounds (by omega : 14 ≤ d/3) qCost
  have bBounds (j : Fin m) := selectedBlock_gap_bounds (by omega : 14 ≤ d-d/3) (rCost j)
  have eq := statusSizeMean_phase_separation (by omega : 3 ≤ d)
    (∑ v, expanderMeanGood (d/3) (d-d/3) q r v)
    (fun i => gap (Sum.inl i)) (fun j => gap (Sum.inr j)) bad.toLeft bad.toRight
    (fun i => (aBounds i).1) (fun i => (aBounds i).2)
    (fun j => (bBounds j).1) (fun j => (bBounds j).2)
  simp only [expanderStatusMean_eq, toLeft_disjSum, toRight_disjSum]
  exact eq

end DominationUnimodality
