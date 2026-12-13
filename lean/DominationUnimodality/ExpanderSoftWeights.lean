module

public import DominationUnimodality.SoftPatternNormalization
public import DominationUnimodality.ExpanderStatusLaws
public import DominationUnimodality.ExpanderForcedCounts
import Mathlib.Tactic.Ring

/-! The exact soft status weights on expander variable selections. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {m a b q t : ℕ} {r : Fin m → ℕ}

theorem expanderBundleChoices_leftEmpty (p : Finset (ExpanderVariables m a b q r)) (i : Fin m) :
    emptyBundleIndices (expanderBundleChoices p (Sum.inl i)) = leftExpanderEmptyBundles p i := by
  change emptyBundleIndices (localBundleChoicesEquiv q a
    (expanderBlockChoices p (Sum.inl i))) = _
  ext j
  simp only [emptyBundleIndices, leftExpanderEmptyBundles, mem_filter, mem_univ, true_and,
    eq_empty_iff_forall_notMem]
  change (∀ x : Fin a, x ∉ expanderBundleChoices p (Sum.inl i) j) ↔
    ∀ x : Fin a, leftBundleVertex r i j x ∉ p
  apply forall_congr'
  intro x
  apply not_congr
  change x ∈ localBundleChoicesEquiv q a (expanderBlockChoices p (Sum.inl i)) j ↔ _
  rw [localBundleChoicesEquiv_mem]
  change (j, x) ∈ selectionFiber (p.toLeft.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding) i ↔ _
  rw [mem_selectionFiber, mem_map_equiv, mem_toLeft]
  rfl

theorem expanderBundleChoices_rightEmpty (p : Finset (ExpanderVariables m a b q r)) (i : Fin m) :
    emptyBundleIndices (expanderBundleChoices p (Sum.inr i)) = rightExpanderEmptyBundles p i := by
  change emptyBundleIndices (localBundleChoicesEquiv (r i) b
    (expanderBlockChoices p (Sum.inr i))) = _
  ext j
  simp only [emptyBundleIndices, rightExpanderEmptyBundles, mem_filter, mem_univ, true_and,
    eq_empty_iff_forall_notMem]
  change (∀ x : Fin b, x ∉ expanderBundleChoices p (Sum.inr i) j) ↔
    ∀ x : Fin b, rightExpanderBundleVertex r i j x ∉ p
  apply forall_congr'
  intro x
  apply not_congr
  change x ∈ localBundleChoicesEquiv (r i) b (expanderBlockChoices p (Sum.inr i)) j ↔ _
  rw [localBundleChoicesEquiv_mem]
  change (j, x) ∈ selectionFiber p.toRight i ↔ _
  rw [mem_selectionFiber, mem_toRight]
  rfl

theorem expanderBundleChoices_softStatus (p : Finset (ExpanderVariables m a b q r)) :
    bundlePatternStatus Prod.fst
      (blockIndexedPattern (expanderBundleNumbers q r) (expanderWidths m a b)
        (expanderBundleChoices p)) = (leftBadBlocks p).disjSum (rightBadBlocks p) := by
  ext v
  rw [mem_bundlePatternStatus, blockIndexedPattern_counts]
  cases v with
  | inl i =>
    change 0 < (emptyBundleIndices (expanderBundleChoices p (Sum.inl i))).card ↔ _
    rw [expanderBundleChoices_leftEmpty]
    simp [leftExpanderEmptyBundles, leftBadBlocks, card_pos, nonempty_def]
  | inr i =>
    change 0 < (emptyBundleIndices (expanderBundleChoices p (Sum.inr i))).card ↔ _
    rw [expanderBundleChoices_rightEmpty]
    simp [rightExpanderEmptyBundles, rightBadBlocks, card_pos, nonempty_def]

theorem expanderBundleChoices_softForced (E : Finset (Fin m × Fin m))
    (p : Finset (ExpanderVariables m a b q r)) :
    ((forcedClauses (expanderNeighborhood (E:=E) (t:=t)) p).card : ℝ) =
      (t:ℝ)*∑ e ∈ softBlockEdges E,
        (blockEmptyCounts (expanderBundleNumbers q r) (expanderWidths m a b)
          (expanderBundleChoices p) e.1:ℝ) *
        blockEmptyCounts (expanderBundleNumbers q r) (expanderWidths m a b)
          (expanderBundleChoices p) e.2 := by
  rw [card_expanderForcedClauses, Nat.cast_sum, softBlockEdges, sum_map, mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [softBlockEdgeEmbedding, Function.Embedding.coeFn_mk, blockEmptyCounts,
    expanderBundleChoices_leftEmpty, expanderBundleChoices_rightEmpty, Nat.cast_mul]
  exact mul_comm _ (t:ℝ)

/-- The weighted variable-selection sum equals the normalized soft family. -/
theorem normalized_expanderSoftFamily (E : Finset (Fin m × Fin m))
    (ha : 0 < a) (hb : 0 < b) (F : Finset (Finset (Fin m ⊕ Fin m))) :
    (∑ p ∈ (univ : Finset (Finset (ExpanderVariables m a b q r))).filter
      (fun p => (leftBadBlocks p).disjSum (rightBadBlocks p) ∈ F),
        (1/2:ℝ)^((forcedClauses (expanderNeighborhood (E:=E) (t:=t)) p).card : ℝ)) /
      (∏ v, (((2:ℕ)^expanderWidths m a b v-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)) =
    bundlePatternFamilyWeight (softBlockEdges E) Prod.fst
      (Sum.elim (fun _ : Fin m => bundleOdds a) (fun _ : Fin m => bundleOdds b))
      (t:ℝ) (indexedBundleSet (expanderBundleNumbers q r)) F := by
  have hWidth (v : Fin m ⊕ Fin m) : 0 < expanderWidths m a b v := by cases v <;> assumption
  have hOdds : (fun v => bundleOdds (expanderWidths m a b v)) =
      Sum.elim (fun _ : Fin m => bundleOdds a) (fun _ : Fin m => bundleOdds b) := by
    funext v
    cases v <;> rfl
  have mass := normalized_bundleSelectionFamily (softBlockEdges E) (expanderBundleNumbers q r)
    (expanderWidths m a b) (t:ℝ) hWidth F
  rw [hOdds] at mass
  rw [← mass]
  apply congrArg (fun x : ℝ => x / _)
  refine sum_equiv (expanderBundleChoices (a:=a) (b:=b) (q:=q) (r:=r)) ?_ ?_
  · intro p
    simp [expanderBundleChoices_softStatus]
  · intro p _
    rw [expanderBundleChoices_softForced]

/-- Weight a family of variable selections by their fraction of valid
clause completions. -/
noncomputable def expanderSoftFamilyMass (E : Finset (Fin m × Fin m)) (a b q t : ℕ)
    (r : Fin m → ℕ) (F : Finset (Finset (Fin m ⊕ Fin m))) : ℝ :=
  ∑ p ∈ (univ : Finset (Finset (ExpanderVariables m a b q r))).filter
    (fun p => (leftBadBlocks p).disjSum (rightBadBlocks p) ∈ F),
      (1/2:ℝ)^((forcedClauses (expanderNeighborhood (E:=E) (t:=t)) p).card : ℝ)

/-- Suitable bundle counts give two light phases in the actual weighted
variable selections of the expander construction. -/
theorem exists_expanderSoftPhaseWeights {m a b : ℕ} (mLarge : 262144 ≤ m)
    (aLarge : 14 ≤ a) (bLarge : 14 ≤ b) (E : Finset (Fin m × Fin m))
    (symmetric : ∀ i j, (i, j) ∈ E ↔ (j, i) ∈ E)
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ E) :
    ∃ q : ℕ, ∃ r : Fin m → ℕ, NearBundleTarget a q ∧ (∀ i, NearBundleTarget b (r i)) ∧
      let mass := expanderSoftFamilyMass E a b q 48 r
      (12/25)*mass univ ≤ mass (lightSoftStatusFamily E (leftIndependentStatuses E)) ∧
        (12/25)*mass univ ≤ mass (lightSoftStatusFamily E (rightIndependentStatuses E)) := by
  obtain ⟨q, r, qCost, rCost, light⟩ :=
    exists_roundedSoftPhases mLarge aLarge bLarge E symmetric expands
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  let N : ℝ := ∏ v, (((2:ℕ)^expanderWidths m a b v-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)
  have Npos : 0 < N := by
    apply prod_pos
    intro v _
    have width : 0 < expanderWidths m a b v := by cases v <;> assumption
    have power : (2:ℕ) ≤ 2^expanderWidths m a b v := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) width
    apply pow_pos
    exact_mod_cast (show 0 < (2:ℕ)^expanderWidths m a b v-1 by omega)
  have convert (F : Finset (Finset (Fin m ⊕ Fin m))) :
      expanderSoftFamilyMass E a b q 48 r F / N =
        bundlePatternFamilyWeight (softBlockEdges E) Prod.fst
          (Sum.elim (fun _ : Fin m => bundleOdds a) (fun _ : Fin m => bundleOdds b))
          48 (indexedBundleSet (Sum.elim (fun _ => q) r)) F :=
    normalized_expanderSoftFamily (q:=q) (r:=r) (t:=48) E ha hb F
  refine ⟨q, r, qCost, rCost, ?_⟩
  have compare {F : Finset (Finset (Fin m ⊕ Fin m))}
      (h : (12/25)*(expanderSoftFamilyMass E a b q 48 r univ / N) ≤
        expanderSoftFamilyMass E a b q 48 r F / N) :
      (12/25)*expanderSoftFamilyMass E a b q 48 r univ ≤ expanderSoftFamilyMass E a b q 48 r F := by
    have h' := mul_le_mul_of_nonneg_right h Npos.le
    rw [mul_assoc, div_mul_cancel₀ _ Npos.ne', div_mul_cancel₀ _ Npos.ne'] at h'
    exact h'
  dsimp only at light
  simp_rw [← convert] at light
  exact ⟨compare light.1, compare light.2⟩

end DominationUnimodality
