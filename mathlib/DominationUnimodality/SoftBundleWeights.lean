module

public import DominationUnimodality.SoftBundlePath
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Factor the normalized bundle-pattern weight within each block status. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {B I : Type*} [DecidableEq B] [DecidableEq I] [Fintype I]

omit [DecidableEq B] in
theorem mem_bundlePatternStatus (block : B → I) (P : Finset B) (i : I) :
    i ∈ bundlePatternStatus block P ↔ 0 < bundlePatternCounts block P i := by
  simp [bundlePatternStatus]

set_option maxHeartbeats 800000 in
/-- Without interactions, the positive empty counts factor over the bad blocks. -/
theorem bundlePattern_separable_sum (block : B → I) (available : Finset B)
    (X : Finset I) (z : I → ℝ) :
    (∑ P ∈ available.powerset.filter (fun P => bundlePatternStatus block P = X),
      ∏ v, z v ^ bundlePatternCounts block P v) =
        ∏ v ∈ X, ((1+z v)^bundlePatternCounts block available v-1) := by
  let take (P : Finset B) (v : I) := P.filter (fun b => block b = v)
  let build (Q : I → Finset B) := univ.biUnion Q
  let localPatterns (v : I) := (take available v).powerset.filter (fun P => 0 < P.card ↔ v ∈ X)
  have takeMem {P : Finset B} (hP : P ∈ available.powerset.filter
      (fun P => bundlePatternStatus block P = X)) : take P ∈ Fintype.piFinset localPatterns := by
    rw [Fintype.mem_piFinset]
    intro v
    have h := mem_filter.mp hP
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (filter_subset_filter _ (mem_powerset.mp h.1)), ?_⟩
    rw [← h.2, mem_bundlePatternStatus]
    rfl
  have localSub {Q : I → Finset B} (hQ : Q ∈ Fintype.piFinset localPatterns) (v : I) :
      Q v ⊆ take available v :=
    mem_powerset.mp (mem_filter.mp (Fintype.mem_piFinset.mp hQ v)).1
  have takeBuild {Q : I → Finset B} (hQ : Q ∈ Fintype.piFinset localPatterns) : take (build Q) = Q := by
    funext v
    ext b
    constructor
    · intro h
      obtain ⟨h, eq⟩ := mem_filter.mp h
      obtain ⟨u, _, hu⟩ := mem_biUnion.mp h
      have eq' := (mem_filter.mp (localSub hQ u hu)).2
      rwa [← eq, eq']
    · intro h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨v, mem_univ _, h⟩,
        (mem_filter.mp (localSub hQ v h)).2⟩
  have buildMem {Q : I → Finset B} (hQ : Q ∈ Fintype.piFinset localPatterns) :
      build Q ∈ available.powerset.filter (fun P => bundlePatternStatus block P = X) := by
    apply mem_filter.mpr
    constructor
    · apply mem_powerset.mpr
      intro b hb
      obtain ⟨v, _, hv⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp (localSub hQ v hv)).1
    · ext v
      rw [mem_bundlePatternStatus]
      change 0 < (take (build Q) v).card ↔ v ∈ X
      rw [takeBuild hQ]
      exact (mem_filter.mp (Fintype.mem_piFinset.mp hQ v)).2
  have buildTake (P : Finset B) : build (take P) = P := by
    ext b
    constructor
    · intro h
      obtain ⟨v, _, hv⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hv).1
    · exact fun h => mem_biUnion.mpr ⟨block b, mem_univ _, mem_filter.mpr ⟨h, rfl⟩⟩
  calc
    _ = ∑ Q ∈ Fintype.piFinset localPatterns, ∏ v, z v ^ (Q v).card :=
      sum_nbij' take build (fun _ => takeMem) (fun _ => buildMem)
        (fun P _ => buildTake P) (fun _ => takeBuild) (fun _ _ => rfl)
    _ = ∏ v, ∑ P ∈ localPatterns v, z v ^ P.card :=
      (prod_univ_sum (κ := fun _ : I => Finset B) localPatterns (fun v P => z v ^ P.card)).symm
    _ = _ := by
      have hEq := prod_filter (s := (univ : Finset I)) (fun v => v ∈ X)
        (fun v => (1+z v)^bundlePatternCounts block available v-1)
      simp only [filter_mem_eq_inter, univ_inter] at hEq
      rw [hEq]
      apply prod_congr rfl
      intro v _
      by_cases hv : v ∈ X
      · simp only [hv, ite_true]
        have localEq : localPatterns v = ((take available v).powerset).erase ∅ := by
          ext P
          simp [localPatterns, hv, card_pos, nonempty_iff_ne_empty, and_comm]
        have h := sum_erase_add (s := (take available v).powerset)
          (f := fun P => z v ^ P.card) (empty_mem_powerset (take available v))
        rw [localEq]
        rw [sum_defect_subsets] at h
        simp only [card_empty, pow_zero] at h
        change (∑ P ∈ ((take available v).powerset).erase ∅, z v ^ P.card) =
          (1+z v)^(take available v).card-1
        linarith only [h]
      · have localEq : localPatterns v = {∅} := by
          ext P
          simp [localPatterns, hv, Nat.pos_iff_ne_zero, and_comm]
          intro h
          simp [h]
        simp [localEq, hv]

omit [DecidableEq B] in
/-- Restrict the interaction sum to the edges joining two bad blocks. -/
theorem bundlePattern_interaction_sum (E : Finset (I × I)) (block : B → I) (P : Finset B) :
    (∑ e ∈ internalEdges E (bundlePatternStatus block P),
      (bundlePatternCounts block P e.1 : ℝ) * bundlePatternCounts block P e.2) =
    ∑ e ∈ E, (bundlePatternCounts block P e.1 : ℝ) * bundlePatternCounts block P e.2 := by
  apply sum_subset (filter_subset _ _)
  intro e he hout
  have h : ¬ (0 < bundlePatternCounts block P e.1 ∧ 0 < bundlePatternCounts block P e.2) := by
    simpa [internalEdges, he, mem_bundlePatternStatus] using hout
  by_cases h₁ : 0 < bundlePatternCounts block P e.1
  · have h₂ := Nat.eq_zero_of_not_pos (fun h₂ => h ⟨h₁, h₂⟩)
    simp [h₂]
  · simp [Nat.eq_zero_of_not_pos h₁]

omit [DecidableEq B] in
theorem sum_bundlePatternStatusWeights (E : Finset (I × I)) (block : B → I)
    (z : I → ℝ) (t : ℝ) (available : Finset B) (family : Finset (Finset I)) :
    (∑ X ∈ family, bundlePatternFamilyWeight E block z t available {X}) =
      bundlePatternFamilyWeight E block z t available family := by
  unfold bundlePatternFamilyWeight
  simp only [mem_singleton]
  exact sum_fiberwise_eq_sum_filter _ _ _ _

/-- The reference model has the hard weight on every independent status. -/
theorem bundlePatternStatusWeight_of_independent (E : Finset (I × I)) (block : B → I)
    (z : I → ℝ) (t : ℝ) (available : Finset B) {X : Finset I}
    (hX : internalEdges E X = ∅) :
    bundlePatternFamilyWeight E block z t available {X} =
      ∏ v ∈ X, ((1+z v)^bundlePatternCounts block available v-1) := by
  unfold bundlePatternFamilyWeight
  simp only [mem_singleton]
  rw [← bundlePattern_separable_sum]
  apply sum_congr rfl
  intro P hP
  rw [emptyPatternWeight, ← bundlePattern_interaction_sum, (mem_filter.mp hP).2, hX]
  simp

/-- Replacing the soft interaction by a separate penalty at each defective
block gives a product of the hard weight and one small factor per defect. -/
theorem bundlePatternStatusWeight_le (E : Finset (I × I)) (block : B → I)
    (z : I → ℝ) (t : ℝ) (available : Finset B) (X : Finset I) {ρ : ℝ}
    (t0 : 0 ≤ t) (z0 : ∀ v, 0 ≤ z v)
    (small : ∀ v, (1+z v*(1/2:ℝ)^(t/2))^bundlePatternCounts block available v-1 ≤ ρ) :
    bundlePatternFamilyWeight E block z t available {X} ≤
      (∏ v ∈ isolatedBadBlocks E X, ((1+z v)^bundlePatternCounts block available v-1)) *
        ρ^(defectsInStatus E X).card := by
  let D := defectsInStatus E X
  let A := isolatedBadBlocks E X
  let y (v : I) := if v ∈ D then z v*(1/2:ℝ)^(t/2) else z v
  have factors (P : Finset B) :
      (∏ v, z v ^ bundlePatternCounts block P v) *
        (∏ v ∈ D, (1/2:ℝ)^(t * bundlePatternCounts block P v / 2)) =
      ∏ v, y v ^ bundlePatternCounts block P v := by
    have hEq := prod_filter (s := (univ : Finset I)) (fun v => v ∈ D)
      (fun v => (1/2:ℝ)^(t * bundlePatternCounts block P v / 2))
    simp only [filter_mem_eq_inter, univ_inter] at hEq
    rw [hEq, ← prod_mul_distrib]
    apply prod_congr rfl
    intro v _
    by_cases hv : v ∈ D
    · simp only [y, hv, ite_true, mul_pow]
      congr 1
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
      congr 1
      ring
    · simp [y, hv]
  have pointwise (P : Finset B) (hP : bundlePatternStatus block P = X) :
      emptyPatternWeight E z t (bundlePatternCounts block P) ≤
        ∏ v, y v ^ bundlePatternCounts block P v := by
    rw [emptyPatternWeight, ← bundlePattern_interaction_sum, hP, ← factors]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun v _ => pow_nonneg (z0 v) _)
    apply defect_penalty_le_product (internalEdges E X) _ t0 (fun _ => Nat.cast_nonneg _)
    intro e he
    rw [← hP, internalEdges] at he
    have ht := (mem_filter.mp he).2
    constructor
    · exact_mod_cast (mem_bundlePatternStatus block P e.1).mp ht.1
    · exact_mod_cast (mem_bundlePatternStatus block P e.2).mp ht.2
  have partition :
      (∏ v ∈ X, ((1+y v)^bundlePatternCounts block available v-1)) =
        (∏ v ∈ A, ((1+y v)^bundlePatternCounts block available v-1)) *
          (∏ v ∈ D, ((1+y v)^bundlePatternCounts block available v-1)) := by
    have disj : Disjoint A D := disjoint_left.mpr fun _ hv hd => (mem_sdiff.mp hv).2 hd
    rw [← prod_union disj, isolatedBadBlocks_union_defects E X]
  have prodA :
      (∏ v ∈ A, ((1+y v)^bundlePatternCounts block available v-1)) =
        ∏ v ∈ A, ((1+z v)^bundlePatternCounts block available v-1) := by
    apply prod_congr rfl
    intro v hv
    have h : v ∉ D := (mem_sdiff.mp hv).2
    simp only [y, ite_eq_right h]
  have prodD :
      (∏ v ∈ D, ((1+y v)^bundlePatternCounts block available v-1)) ≤ ρ^D.card := by
    rw [← prod_const]
    apply prod_le_prod₀
    · intro v _
      have y0 : 0 ≤ y v := by
        by_cases hv : v ∈ D
        · simpa only [y, ite_eq_left hv] using
            mul_nonneg (z0 v) (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (t/2))
        · simpa only [y, ite_eq_right hv] using z0 v
      exact sub_nonneg.mpr (one_le_pow₀ (by linarith : 1 ≤ 1+y v))
    · intro v hv
      simpa [y, hv] using small v
  calc
    _ ≤ ∑ P ∈ available.powerset.filter (fun P => bundlePatternStatus block P = X),
        ∏ v, y v ^ bundlePatternCounts block P v := by
      unfold bundlePatternFamilyWeight
      simp only [mem_singleton]
      exact sum_le_sum fun P hP => pointwise P (mem_filter.mp hP).2
    _ = _ := bundlePattern_separable_sum block available X y
    _ ≤ _ := by
      rw [partition, prodA]
      exact mul_le_mul_of_nonneg_left prodD
        (prod_nonneg fun v _ => sub_nonneg.mpr (one_le_pow₀ (by linarith [z0 v])))

end DominationUnimodality
