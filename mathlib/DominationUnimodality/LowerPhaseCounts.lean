module

public import DominationUnimodality.LowerStatusCounts
public import DominationUnimodality.RoundedHardPhases
import Mathlib.Tactic.Linarith

/-! Balance the actual variable selections of the expander construction. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {m a b q t : ℕ} {r : Fin m → ℕ}

def expanderValidChoices (E : Finset (Fin m × Fin m)) :
    Finset (Finset (ExpanderVariables m a b q r)) :=
  univ.filter (satisfiesClauses (expanderNeighborhood (E:=E) (t:=t)))

def expanderLeftPhaseChoices (E : Finset (Fin m × Fin m)) :
    Finset (Finset (ExpanderVariables m a b q r)) :=
  (expanderValidChoices (t:=t) E).filter fun S => blockPhase (leftBadBlocks S)

def expanderRightPhaseChoices (E : Finset (Fin m × Fin m)) :
    Finset (Finset (ExpanderVariables m a b q r)) :=
  (expanderValidChoices (t:=t) E).filter fun S => blockPhase (rightBadBlocks S)

/-- The rounded choices put at least two fifths of the actual variable
selections in each hard phase. -/
theorem exists_expanderPhaseCounts (E : Finset (Fin m × Fin m)) (mBig : 80 ≤ m)
    (aBig : 14 ≤ a) (bBig : 14 ≤ b) (copies : 0 < t)
    (symmetric : ∀ i j, (i,j) ∈ E ↔ (j,i) ∈ E)
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i,j) ∈ E) :
    ∃ q : ℕ, ∃ r : Fin m → ℕ, NearBundleTarget a q ∧ (∀ j, NearBundleTarget b (r j)) ∧
      let Z := expanderValidChoices (a:=a) (b:=b) (q:=q) (r:=r) (t:=t) E
      2*Z.card ≤ 5*(expanderLeftPhaseChoices (t:=t) E : Finset (Finset (ExpanderVariables m a b q r))).card ∧
        2*Z.card ≤ 5*(expanderRightPhaseChoices (t:=t) E : Finset (Finset (ExpanderVariables m a b q r))).card := by
  obtain ⟨q, r, qCost, rCost, fair⟩ := exists_roundedHardPhases mBig aBig bBig E symmetric expands
  let good := expanderGoodBlockChoices a b q r
  let D := goodBlockNormalizer good
  let w := Sum.elim (fun _ : Fin m => bundleBadRatio a q) (fun j => bundleBadRatio b (r j))
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have weights : badBlockWeight good = w := by
    funext v
    cases v
    · exact expanderBlockWeight_left _
    · exact expanderBlockWeight_right _
  have norm0 : 0 < D := by
    apply prod_pos
    intro v _
    exact_mod_cast card_pos.mpr (expanderGoodBlockChoices_nonempty (q:=q) (r:=r) ha hb v)
  let Z := expanderValidChoices (a:=a) (b:=b) (q:=q) (r:=r) (t:=t) E
  let left := (expanderLeftPhaseChoices (t:=t) E : Finset (Finset (ExpanderVariables m a b q r)))
  let right := (expanderRightPhaseChoices (t:=t) E : Finset (Finset (ExpanderVariables m a b q r)))
  have total : (Z.card : ℝ)/D = statusFamilyWeight (allIndependentStatuses E) w := by
    have eq := normalized_expanderBlockCount (q:=q) (r:=r) E (fun _ => True) copies ha hb
    simpa [Z, D, good, weights, statusFamilyWeight, allIndependentStatuses, expanderValidChoices] using eq
  have sumL : (left.card : ℝ)/D = statusFamilyWeight (leftIndependentStatuses E) w := by
    have eq := normalized_expanderBlockCount (q:=q) (r:=r) E (fun S => blockPhase S.toLeft) copies ha hb
    simpa [left, D, good, weights, statusFamilyWeight, leftIndependentStatuses, allIndependentStatuses,
      expanderLeftPhaseChoices, expanderValidChoices, filter_filter] using eq
  have sumR : (right.card : ℝ)/D = statusFamilyWeight (rightIndependentStatuses E) w := by
    have eq := normalized_expanderBlockCount (q:=q) (r:=r) E (fun S => blockPhase S.toRight) copies ha hb
    simpa [right, D, good, weights, statusFamilyWeight, rightIndependentStatuses, allIndependentStatuses,
      expanderRightPhaseChoices, expanderValidChoices, filter_filter] using eq
  change (2/5)*statusFamilyWeight (allIndependentStatuses E) w ≤ _ ∧
    (2/5)*statusFamilyWeight (allIndependentStatuses E) w ≤ _ at fair
  rw [← total, ← sumL, ← sumR] at fair
  refine ⟨q, r, qCost, rCost, ?_, ?_⟩
  · have mass := mul_le_mul_of_nonneg_right fair.1 norm0.le
    rw [mul_assoc, div_mul_cancel₀ _ norm0.ne', div_mul_cancel₀ _ norm0.ne'] at mass
    exact_mod_cast (show 2 * (Z.card : ℝ) ≤ 5 * left.card by linarith only [mass])
  · have mass := mul_le_mul_of_nonneg_right fair.2 norm0.le
    rw [mul_assoc, div_mul_cancel₀ _ norm0.ne', div_mul_cancel₀ _ norm0.ne'] at mass
    exact_mod_cast (show 2 * (Z.card : ℝ) ≤ 5 * right.card by linarith only [mass])

end DominationUnimodality
