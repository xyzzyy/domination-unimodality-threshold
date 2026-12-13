module

public import DominationUnimodality.BundleCounts
public import DominationUnimodality.SoftBalance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact reference weights for ordinary-domination empty-count vectors. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev BlockBundlePick (q s : I → ℕ) := ∀ v, Fin (q v) → Finset (Fin (s v))

/-- The number of empty bundles in every block. -/
def blockEmptyCounts (q s : I → ℕ) (pick : BlockBundlePick q s) (v : I) : ℕ :=
  (emptyBundleIndices (pick v)).card

/-- Count exactly the variable selections with a given empty-count vector. -/
theorem blockEmptyCounts_card (q s u : I → ℕ) :
    ((univ : Finset (BlockBundlePick q s)).filter (fun pick => blockEmptyCounts q s pick = u)).card =
      ∏ v, (q v).choose (u v) * (2^(s v)-1)^(q v-u v) := by
  let localChoices (v : I) := (allBundleSelections (q v) (s v)).filter
    (fun p => (emptyBundleIndices p).card = u v)
  have fibers : ((univ : Finset (BlockBundlePick q s)).filter
      (fun pick => blockEmptyCounts q s pick = u)) = Fintype.piFinset localChoices := by
    ext p
    simp [localChoices, Fintype.mem_piFinset, funext_iff, blockEmptyCounts]
  rw [fibers, Fintype.card_piFinset]
  apply prod_congr rfl
  intro v _
  exact card_selections_with_empty_count (q v) (s v) (u v)

/-- Dividing by the all-hit count gives the expected binomial factor and
a power of the reciprocal of the nonempty-choice count for every block. -/
theorem blockEmptyCounts_normalized (q s u : I → ℕ) (width : ∀ v, 0 < s v) (valid : ∀ v, u v ≤ q v) :
    (((univ : Finset (BlockBundlePick q s)).filter (fun pick => blockEmptyCounts q s pick = u)).card : ℝ) /
        (∏ v, (((2:ℕ)^(s v)-1 : ℕ) : ℝ)^(q v)) =
      ∏ v, ((q v).choose (u v) : ℝ) * ((((2:ℕ)^(s v)-1 : ℕ) : ℝ)⁻¹)^(u v) := by
  rw [blockEmptyCounts_card, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro v _
  let N : ℝ := (((2:ℕ)^(s v)-1 : ℕ) : ℝ)
  have N0 : 0 < N := by
    have wide : (2:ℕ) ≤ 2^(s v) := by
      simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ)) (width v)
    dsimp only [N]
    exact_mod_cast (show 0 < (2:ℕ)^(s v)-1 by omega)
  simp only [Nat.cast_mul, Nat.cast_pow]
  change ((q v).choose (u v) : ℝ) * N^(q v-u v) / N^(q v) =
    ((q v).choose (u v) : ℝ) * (N⁻¹)^(u v)
  have eq : N^(q v) = N^(q v-u v)*N^(u v) := by
    rw [← pow_add, Nat.sub_add_cancel (valid v)]
  rw [eq, inv_pow, ← div_eq_mul_inv, mul_comm (N^(q v-u v)) (N^(u v)),
    mul_div_mul_right _ _ (pow_pos N0 _).ne']

/-- The total weight of the empty-count vector is its normalized variable
count times the interaction penalty for the forced clause copies. -/
theorem softCountVectorWeight_eq (E : Finset (I × I)) (q s u : I → ℕ)
    (t : ℝ) (width : ∀ v, 0 < s v) (valid : ∀ v, u v ≤ q v) :
    ((((univ : Finset (BlockBundlePick q s)).filter (fun pick => blockEmptyCounts q s pick = u)).card : ℝ) /
      (∏ v, (((2:ℕ)^(s v)-1 : ℕ) : ℝ)^(q v))) *
      (1/2 : ℝ)^(t * ∑ e ∈ E, (u e.1 : ℝ) * (u e.2 : ℝ)) =
    (∏ v, ((q v).choose (u v) : ℝ)) *
      emptyPatternWeight E (fun v => (((2:ℕ)^(s v)-1 : ℕ) : ℝ)⁻¹) t u := by
  rw [blockEmptyCounts_normalized q s u width valid, prod_mul_distrib, emptyPatternWeight, mul_assoc]

end DominationUnimodality
