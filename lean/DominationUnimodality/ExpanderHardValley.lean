module

public import DominationUnimodality.ExpanderStatusLaws
public import DominationUnimodality.IndependentExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The strict valley for the balanced expander variables with independent free choices. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {m a b q t : ℕ} {r : Fin m → ℕ}

def expanderStatusOf (S : Finset (ExpanderVariables m a b q r)) : Finset (Fin m ⊕ Fin m) :=
  (leftBadBlocks S).disjSum (rightBadBlocks S)

theorem expanderStatusOf_independent {E : Finset (Fin m × Fin m)} (copies : 0 < t)
    {S : Finset (ExpanderVariables m a b q r)} :
    satisfiesClauses (expanderNeighborhood (E:=E) (t:=t)) S ↔
      independentStatus E (expanderStatusOf S).toLeft (expanderStatusOf S).toRight := by
  rw [satisfies_expanderClauses_iff copies, expanderStatusOf, toLeft_disjSum, toRight_disjSum]

private theorem expanderPhase_fiber {E : Finset (Fin m × Fin m)} (copies : 0 < t)
    (family : Finset (Fin m ⊕ Fin m) → Prop) [DecidablePred family]
    (bad : Finset (Fin m ⊕ Fin m))
    (present : bad ∈ ((expanderValidChoices (a:=a) (b:=b) (q:=q) (r:=r) (t:=t) E).filter
      (fun S => family (expanderStatusOf S))).image expanderStatusOf) :
    (((expanderValidChoices (a:=a) (b:=b) (q:=q) (r:=r) (t:=t) E).filter
      (fun S => family (expanderStatusOf S))).filter (fun S => expanderStatusOf S = bad)) =
        expanderVariableStatus bad := by
  obtain ⟨S, hS, eq⟩ := mem_image.mp present
  have hFamily : family bad := eq ▸ (mem_filter.mp hS).2
  have ind : independentStatus E bad.toLeft bad.toRight := by
    rw [← eq, ← expanderStatusOf_independent (t:=t) copies]
    exact (mem_filter.mp (mem_filter.mp hS).1).2
  ext S
  simp only [expanderValidChoices, expanderVariableStatus, mem_filter, mem_univ, true_and,
    expanderStatusOf_independent copies]
  constructor
  · exact And.right
  · change expanderStatusOf S = bad → _
    rintro rfl
    exact ⟨⟨ind, hFamily⟩, rfl⟩

theorem expanderValidChoices_present (E : Finset (Fin m × Fin m)) (_copies : 0 < t)
    (ha : 0 < a) (hb : 0 < b) :
    (expanderValidChoices (a:=a) (b:=b) (q:=q) (r:=r) (t:=t) E).Nonempty := by
  refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  intro c
  have nonempty : (expanderNeighborhood (a:=a) (b:=b) c).Nonempty :=
    card_pos.mp (expanderNeighborhood_card c ▸ (by omega : 0 < a+b))
  exact nonempty.imp fun x hx => ⟨mem_univ _, hx⟩

/-- Exact phase counts, the block size estimates, and a squared-gap budget
suffice for a strict valley after augmenting the valid variable sets. -/
theorem expanderHard_strictValley {d : ℕ} (dBig : 42 ≤ d) (mBig : 80 ≤ m)
    (E : Finset (Fin m × Fin m)) (copies : 0 < t)
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ E)
    (qCost : NearBundleTarget (d/3) q) (rCost : ∀ j, NearBundleTarget (d-d/3) (r j))
    {F : Type*} [Fintype F] [DecidableEq F]
    (Q : Finset F → Prop) [DecidablePred Q] (extraPresent : (univ.filter Q).Nonempty)
    (extraVariance : countSecondMoment (univ.filter Q) (fun x => (x.card : ℝ))
          (countMean (univ.filter Q) (fun x => (x.card : ℝ))) ≤ (Fintype.card F:ℝ)/2)
    (amplitude : 8192*((Fintype.card (ExpanderVariables m (d/3) (d-d/3) q r) + Fintype.card F : ℕ) : ℝ) ≤
      (100*(m:ℝ)*d)^2)
    (phaseMass :
      let Z := expanderValidChoices (a:=d/3) (b:=d-d/3) (q:=q) (r:=r) (t:=t) E
      2*Z.card ≤ 5*(expanderLeftPhaseChoices (t:=t) E :
        Finset (Finset (ExpanderVariables m (d/3) (d-d/3) q r))).card ∧
      2*Z.card ≤ 5*(expanderRightPhaseChoices (t:=t) E :
        Finset (Finset (ExpanderVariables m (d/3) (d-d/3) q r))).card) :
    let poly := rankPolynomial (satisfiesClauses (expanderNeighborhood (a:=d/3) (b:=d-d/3)
      (q:=q) (r:=r) (t:=t) (E:=E))) * rankPolynomial Q
    ¬ UnimodalThrough poly.coeff
      (Fintype.card (ExpanderVariables m (d/3) (d-d/3) q r) + Fintype.card F) := by
  classical
  let a := d/3
  let b := d-d/3
  let V := ExpanderVariables m a b q r
  let L : Finset (Finset V) := expanderLeftPhaseChoices (t:=t) E
  let R : Finset (Finset V) := expanderRightPhaseChoices (t:=t) E
  let σ : Finset V → Finset (Fin m ⊕ Fin m) := expanderStatusOf
  let mean := expanderStatusMean a b q r
  let μL := mean ((univ : Finset (Fin m)).disjSum ∅)
  let μR := mean ((∅ : Finset (Fin m)).disjSum univ)
  have aBig : 14 ≤ a := by dsimp [a]; omega
  have bBig : 14 ≤ b := by dsimp [b]; omega
  have μRnonneg : 0 ≤ μR := by
    have h := (expanderVariableStatus_variance ((∅ : Finset (Fin m)).disjSum univ)
      aBig bBig qCost rCost).1
    change _ = μR at h
    rw [← h]
    exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have gap (S : Finset (Fin m ⊕ Fin m)) :
      100*(m:ℝ)*d ≤ μL-μR ∧
      (blockPhase S.toLeft → 256*S.toRight.card ≤ m → |mean S-μL| ≤ (μL-μR)/32) ∧
      (blockPhase S.toRight → 256*S.toLeft.card ≤ m → |mean S-μR| ≤ (μL-μR)/32) :=
    expanderStatusMean_separation dBig qCost rCost S
  have mReal : (80:ℝ) ≤ m := by exact_mod_cast mBig
  have dReal : (42:ℝ) ≤ d := by exact_mod_cast dBig
  have gapBig : 64 ≤ μL-μR := by
    have h := mul_le_mul mReal dReal (by norm_num : (0:ℝ) ≤ 42) (Nat.cast_nonneg _)
    nlinarith only [(gap ∅).1, h]
  have allBudget :
      (Fintype.card V:ℝ)/2 + (Fintype.card F:ℝ)/2 ≤ ((μL-μR)/32)^2/16 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 100*m*d by positivity) (gap ∅).1 2
    push_cast at amplitude
    nlinarith only [h, amplitude]
  have allowedL : L = (expanderValidChoices (t:=t) E).filter (fun S : Finset V =>
      blockPhase (σ S).toLeft) := by
    ext S
    simp [L, expanderLeftPhaseChoices, σ, expanderStatusOf]
  have allowedR : R = (expanderValidChoices (t:=t) E).filter (fun S : Finset V =>
      blockPhase (σ S).toRight) := by
    ext S
    simp [R, expanderRightPhaseChoices, σ, expanderStatusOf]
  have ind (S : Finset V) (h : S ∈ expanderValidChoices (t:=t) E) :
      independentStatus E (σ S).toLeft (σ S).toRight :=
    (expanderStatusOf_independent copies).mp (mem_filter.mp h).2
  have driftL : ∀ bad ∈ L.image σ, |mean bad-μL| ≤ (μL-μR)/32 := by
    intro bad h
    obtain ⟨S, hS, rfl⟩ := mem_image.mp h
    rw [allowedL] at hS
    have left := (mem_filter.mp hS).2
    exact (gap (σ S)).2.1 left
      (independentStatus_of_left_phase expands (ind S (mem_filter.mp hS).1) left).le
  have driftR : ∀ bad ∈ R.image σ, |mean bad-μR| ≤ (μL-μR)/32 := by
    intro bad h
    obtain ⟨S, hS, rfl⟩ := mem_image.mp h
    rw [allowedR] at hS
    have right := (mem_filter.mp hS).2
    have small := independentStatus_small_side expands (ind S (mem_filter.mp hS).1)
    have left : 256*(σ S).toLeft.card ≤ m := by unfold blockPhase at right; omega
    exact (gap (σ S)).2.2 right left
  have fiber (phase : Finset (Finset V)) (hp : phase = R ∨ phase = L)
      (bad : Finset (Fin m ⊕ Fin m)) (hb : bad ∈ phase.image σ) :
      (phase.filter (fun S => σ S = bad)) = expanderVariableStatus bad := by
    obtain rfl | rfl := hp
    · rw [allowedR] at hb ⊢
      exact expanderPhase_fiber copies (fun s => blockPhase s.toRight) bad hb
    · rw [allowedL] at hb ⊢
      exact expanderPhase_fiber copies (fun s => blockPhase s.toLeft) bad hb
  have valid := expanderValidChoices_present (q:=q) (r:=r) E copies
    (by omega : 0 < a) (by omega : 0 < b)
  have lowSub : R ⊆ expanderValidChoices (t:=t) E := filter_subset _ _
  have highSub : L ⊆ expanderValidChoices (t:=t) E := filter_subset _ _
  obtain ⟨i,j,k,ij,jk,kn,valley⟩ := strictValley_of_independent_extension
    (satisfiesClauses (expanderNeighborhood (a:=a) (b:=b) (q:=q) (r:=r) (t:=t) (E:=E)))
    Q R L σ mean μR μL μRnonneg gapBig valid extraPresent lowSub highSub phaseMass.2 phaseMass.1
    driftR driftL
    (fun phase hp bad hb => by
      rw [fiber phase (by simpa only [mem_insert, mem_singleton] using hp) bad hb]
      exact (expanderVariableStatus_variance bad aBig bBig qCost rCost).1)
    (fun phase hp bad hb => by
      rw [fiber phase (by simpa only [mem_insert, mem_singleton] using hp) bad hb]
      exact (add_le_add (expanderVariableStatus_variance bad aBig bBig qCost rCost).2 extraVariance).trans
        allBudget)
  exact not_unimodalThrough_of_strictValley ij jk kn valley

end DominationUnimodality
