module

public import DominationUnimodality.BlockGraph
import Mathlib.Tactic.Linarith

/-! The expansion and crossing arguments used to separate and balance the two families. -/

@[expose] public section

open Finset

namespace DominationUnimodality

/-- An independent bad-block choice on each side of a bipartite block graph. -/
def independentStatus {m : ℕ} (edges : Finset (Fin m × Fin m))
    (left right : Finset (Fin m)) : Prop :=
  ∀ i ∈ left, ∀ j ∈ right, (i, j) ∉ edges

/-- A phase has at least 1-2/256 of the blocks bad on its own side. -/
def blockPhase {m : ℕ} (s : Finset (Fin m)) : Prop := 254 * m ≤ 256 * s.card

/-- No independent status can have at least m/256 bad blocks on both sides. -/
theorem independentStatus_small_side {m : ℕ} {edges : Finset (Fin m × Fin m)}
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ edges)
    {S T : Finset (Fin m)} (status : independentStatus edges S T) :
    256 * S.card < m ∨ 256 * T.card < m := by
  by_contra! large
  obtain ⟨i, hi, j, hj, edge⟩ := expands S T large.1 large.2
  exact status i hi j hj edge

/-- In the left phase, the right side has fewer than m/256 bad blocks. -/
theorem independentStatus_of_left_phase {m : ℕ} {edges : Finset (Fin m × Fin m)}
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ edges)
    {S T : Finset (Fin m)} (status : independentStatus edges S T) (left : blockPhase S) :
    256 * T.card < m := by
  have small := independentStatus_small_side expands status
  unfold blockPhase at left
  omega

/-- Outside both phases, the total number of bad blocks is smaller than
(1-1/256)m. This is the counting loss that bounds the residual weight. -/
theorem independentStatus_outside_phases {m : ℕ} {edges : Finset (Fin m × Fin m)}
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ edges)
    {S T : Finset (Fin m)} (status : independentStatus edges S T)
    (left : ¬ blockPhase S) (right : ¬ blockPhase T) :
    256 * (S.card + T.card) < 255 * m := by
  have small := independentStatus_small_side expands status
  unfold blockPhase at left right
  omega

/-- At the first crossing of the two family weights, their difference is
bounded by the contribution of the bundle that was just added. -/
theorem exists_balanced_crossing (L R Z : ℕ → ℝ) (steps : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (positive : ∀ j ≤ steps, 0 ≤ Z j)
    (atStart : R 0 ≤ L 0) (atEnd : L steps ≤ R steps)
    (leftMonotone : ∀ j < steps, L j ≤ L (j + 1))
    (totalMonotone : ∀ j < steps, Z j ≤ Z (j + 1))
    (rightIncrease : ∀ j < steps, R (j + 1) - R j ≤ δ * Z j) :
    ∃ j ≤ steps, 0 ≤ R j - L j ∧ R j - L j ≤ δ * Z j := by
  classical
  let crossing := fun j => j ≤ steps ∧ L j ≤ R j
  have done : ∃ j, crossing j := ⟨steps, le_rfl, atEnd⟩
  have hj := Nat.find_spec done
  change Nat.find done ≤ steps ∧ L (Nat.find done) ≤ R (Nat.find done) at hj
  refine ⟨Nat.find done, hj.1, sub_nonneg.mpr hj.2, ?_⟩
  by_cases initial : Nat.find done = 0
  · rw [initial] at hj ⊢
    rw [sub_eq_zero.mpr (le_antisymm atStart hj.2)]
    exact mul_nonneg hδ (positive 0 hj.1)
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero initial
    have hiStep : i < steps := by omega
    have before : R i < L i := by
      by_contra! after
      exact Nat.find_min done (by omega : i < Nat.find done) ⟨hiStep.le, after⟩
    rw [hi]
    calc
      _ ≤ R (i + 1) - R i := by linarith [leftMonotone i hiStep]
      _ ≤ δ * Z i := rightIncrease i hiStep
      _ ≤ _ := mul_le_mul_of_nonneg_left (totalMonotone i hiStep) hδ

/-- Small residual mass and a small difference between the two families
give the same lower bound on the mass of each family. -/
theorem balanced_family_mass {L R Z ε δ : ℝ}
    (residual : Z - (L + R) ≤ ε * Z)
    (difference : 0 ≤ R - L) (close : R - L ≤ δ * Z) :
    (1 - ε - δ) * Z / 2 ≤ L ∧ (1 - ε - δ) * Z / 2 ≤ R := by
  constructor <;> nlinarith only [residual, difference, close]

end DominationUnimodality
