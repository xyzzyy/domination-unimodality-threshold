module

public import DominationUnimodality.DefectWeights
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity

/-! Sum the soft-status bound over the isolated and defective bad blocks. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [DecidableEq I]

/-- Restrict the edge set to the chosen bad blocks. -/
def internalEdges (edges : Finset (I × I)) (X : Finset I) : Finset (I × I) :=
  edges.filter fun e => e.1 ∈ X ∧ e.2 ∈ X

/-- The bad blocks that have a bad neighbor. -/
def defectsInStatus (edges : Finset (I × I)) (X : Finset I) : Finset I :=
  defectVertices (internalEdges edges X)

/-- The bad blocks that have no bad neighbor. -/
def isolatedBadBlocks (edges : Finset (I × I)) (X : Finset I) : Finset I :=
  X \ defectsInStatus edges X

theorem defectsInStatus_subset (edges : Finset (I × I)) (X : Finset I) :
    defectsInStatus edges X ⊆ X := by
  intro v hv
  simp only [defectsInStatus, defectVertices, mem_union, mem_image] at hv
  obtain ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ := hv
  · exact (mem_filter.mp he).2.1
  · exact (mem_filter.mp he).2.2

/-- The isolated bad blocks and the defects determine the full status. -/
theorem isolatedBadBlocks_union_defects (edges : Finset (I × I)) (X : Finset I) :
    isolatedBadBlocks edges X ∪ defectsInStatus edges X = X :=
  sdiff_union_of_subset (defectsInStatus_subset edges X)

/-- No two isolated bad blocks are joined by an edge. -/
theorem isolatedBadBlocks_independent (edges : Finset (I × I)) (X : Finset I) :
    internalEdges edges (isolatedBadBlocks edges X) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨edge, fst, snd⟩ := mem_filter.mp he
  rw [isolatedBadBlocks, mem_sdiff] at fst snd
  apply fst.2
  exact mem_union_left _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨edge, fst.1, snd.1⟩, rfl⟩)

/-- Split the contribution of each status between its isolated and defective
blocks. The same estimate permits an arbitrary restriction on the defects. -/
theorem sum_soft_status_le (edges : Finset (I × I)) (statuses isolated defects : Finset (Finset I))
    (W H K : Finset I → ℝ) (H0 : ∀ s, 0 ≤ H s) (K0 : ∀ s, 0 ≤ K s)
    (hIso : ∀ X ∈ statuses, isolatedBadBlocks edges X ∈ isolated)
    (hDef : ∀ X ∈ statuses, defectsInStatus edges X ∈ defects)
    (hWeight : ∀ X ∈ statuses, W X ≤ H (isolatedBadBlocks edges X) * K (defectsInStatus edges X)) :
    ∑ X ∈ statuses, W X ≤ (∑ A ∈ isolated, H A) * (∑ B ∈ defects, K B) := by
  let key (X : Finset I) := (isolatedBadBlocks edges X, defectsInStatus edges X)
  have key_inj : Function.Injective key := by
    intro X Y h
    simpa only [key, isolatedBadBlocks_union_defects] using congrArg (fun p : Finset I × Finset I =>
      p.1 ∪ p.2) h
  classical
  calc
    _ ≤ ∑ p ∈ isolated ×ˢ defects, H p.1 * K p.2 := by
      refine sum_le_sum_of_injOn key key_inj.injOn ?_ hWeight ?_
      · intro p hp
        obtain ⟨X, hX, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨hIso X hX, hDef X hX⟩
      · intro p _ _
        exact mul_nonneg (H0 _) (K0 _)
    _ = _ := by rw [sum_product, sum_mul]; simp only [mul_sum]

omit [DecidableEq I] in
/-- The sum of the defect weights over all subsets is the binomial partition function. -/
theorem sum_defect_subsets (s : Finset I) (ρ : ℝ) :
    ∑ B ∈ s.powerset, ρ^B.card = (1+ρ)^s.card := by
  rw [sum_powerset_apply_card, add_comm (1 : ℝ) ρ, add_pow]
  simp only [nsmul_eq_mul, one_pow, mul_one, mul_comm]

omit [DecidableEq I] in
/-- A binomial exponential bound on the combined weight of large defect sets. -/
theorem sum_large_defect_subsets_le (s : Finset I) (k : ℕ) {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (ht : 1 ≤ t) :
    (∑ B ∈ s.powerset.filter (fun B => k ≤ B.card), ρ^B.card) ≤
      (1+t*ρ)^s.card / t^k := by
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le ht) _)).mpr
  rw [sum_mul, ← sum_defect_subsets]
  calc
    _ ≤ ∑ B ∈ s.powerset.filter (fun B => k ≤ B.card), (t*ρ)^B.card := by
      apply sum_le_sum
      intro B hB
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (mem_filter.mp hB).2) (pow_nonneg hρ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => pow_nonneg (mul_nonneg (zero_le_one.trans ht) hρ) _)

section PhaseComparison

variable [Fintype I]

omit [Fintype I] in
theorem defectsInStatus_of_independent {E : Finset (I × I)} {X : Finset I}
    (independent : internalEdges E X = ∅) : defectsInStatus E X = ∅ := by
  simp [defectsInStatus, independent, defectVertices]

omit [Fintype I] in
theorem isolatedBadBlocks_of_independent {E : Finset (I × I)} {X : Finset I}
    (independent : internalEdges E X = ∅) : isolatedBadBlocks E X = X := by
  simp [isolatedBadBlocks, defectsInStatus_of_independent independent]

/-- Adding defects can increase the weight of an independent family by
at most the binomial partition factor. -/
theorem soft_family_weight_compare (E : Finset (I × I)) (family : Finset (Finset I))
    (W H : Finset I → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (w0 : ∀ X, 0 ≤ W X) (h0 : ∀ X, 0 ≤ H X)
    (independent : ∀ X ∈ family, internalEdges E X = ∅)
    (exactWeight : ∀ X ∈ family, W X = H X)
    (pointwise : ∀ X, W X ≤ H (isolatedBadBlocks E X) * ρ^(defectsInStatus E X).card) :
    let soft := (univ : Finset (Finset I)).filter (fun X => isolatedBadBlocks E X ∈ family)
    (∑ X ∈ family, H X) ≤ (∑ X ∈ soft, W X) ∧
      (∑ X ∈ soft, W X) ≤ (∑ X ∈ family, H X) * (1+ρ)^(Fintype.card I) := by
  let soft := (univ : Finset (Finset I)).filter (fun X => isolatedBadBlocks E X ∈ family)
  have sub : family ⊆ soft := by
    intro X hx
    exact mem_filter.mpr ⟨mem_univ _, (isolatedBadBlocks_of_independent (independent X hx)).symm ▸ hx⟩
  constructor
  · calc
      _ = ∑ X ∈ family, W X := (sum_congr rfl exactWeight).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun X _ _ => w0 X)
  · have bound := sum_soft_status_le E soft family (univ : Finset I).powerset W H (fun X => ρ^X.card)
      h0 (fun X => pow_nonneg hρ _) (fun X hX => (mem_filter.mp hX).2)
      (fun X _ => mem_powerset.mpr (subset_univ _)) (fun X _ => pointwise X)
    rwa [sum_defect_subsets, card_univ] at bound

/-- The contribution with at least k defects gains an extra factor from
the bound on the binomial tail. -/
theorem soft_family_large_defects (E : Finset (I × I)) (family : Finset (Finset I))
    (W H : Finset I → ℝ) (k : ℕ) {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hθ : 1 ≤ θ) (h0 : ∀ X, 0 ≤ H X)
    (pointwise : ∀ X, W X ≤ H (isolatedBadBlocks E X) * ρ^(defectsInStatus E X).card) :
    let soft := (univ : Finset (Finset I)).filter
      (fun X => isolatedBadBlocks E X ∈ family ∧ k ≤ (defectsInStatus E X).card)
    (∑ X ∈ soft, W X) ≤ (∑ X ∈ family, H X) * ((1+θ*ρ)^(Fintype.card I)/θ^k) := by
  let soft := (univ : Finset (Finset I)).filter
    (fun X => isolatedBadBlocks E X ∈ family ∧ k ≤ (defectsInStatus E X).card)
  let defects := (univ : Finset I).powerset.filter (fun B => k ≤ B.card)
  have partition := sum_soft_status_le E soft family defects W H (fun X => ρ^X.card)
    h0 (fun X => pow_nonneg hρ _) (fun X hX => (mem_filter.mp hX).2.1)
    (fun X hX => mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), (mem_filter.mp hX).2.2⟩)
    (fun X _ => pointwise X)
  exact partition.trans (mul_le_mul_of_nonneg_left
    (by simpa only [card_univ] using sum_large_defect_subsets_le (univ : Finset I) k hρ hθ)
    (sum_nonneg fun X _ => h0 X))

end PhaseComparison

end DominationUnimodality
