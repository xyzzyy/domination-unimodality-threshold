module

public import DominationUnimodality.RoundedSoftPhases
public import DominationUnimodality.SoftCountVectors
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-! Count the concrete variable selections above each empty-bundle pattern. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [DecidableEq I] [Fintype I]

def bundleIndexEmbedding (q : I → ℕ) (v : I) : Fin (q v) ↪ I × ℕ :=
  ⟨fun i => (v, i.val), fun _i _j h => Fin.ext (congrArg Prod.snd h)⟩

def blockIndexedPattern (q s : I → ℕ) (pick : BlockBundlePick q s) : Finset (I × ℕ) :=
  univ.biUnion (fun v => (emptyBundleIndices (pick v)).map (bundleIndexEmbedding q v))

theorem mem_blockIndexedPattern (q s : I → ℕ) (pick : BlockBundlePick q s) (v : I) (n : ℕ) :
    (v,n) ∈ blockIndexedPattern q s pick ↔ ∃ i ∈ emptyBundleIndices (pick v), (i:ℕ) = n := by
  simp only [blockIndexedPattern, mem_biUnion, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨w, i, hi, h⟩
    obtain ⟨rfl, eq⟩ : w = v ∧ (i:ℕ) = n := Prod.mk.inj h
    exact ⟨i, hi, eq⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨v, i, hi, rfl⟩

theorem blockIndexedPattern_subset (q s : I → ℕ) (pick : BlockBundlePick q s) :
    blockIndexedPattern q s pick ⊆ indexedBundleSet q := by
  rintro ⟨v,n⟩ h
  obtain ⟨i, _, rfl⟩ := (mem_blockIndexedPattern q s pick v n).mp h
  exact (mem_indexedBundleSet _ _).mpr i.isLt

theorem blockIndexedPattern_counts (q s : I → ℕ) (pick : BlockBundlePick q s) (v : I) :
    bundlePatternCounts Prod.fst (blockIndexedPattern q s pick) v = blockEmptyCounts q s pick v := by
  have eq : (blockIndexedPattern q s pick).filter (fun b => b.1 = v) =
      (emptyBundleIndices (pick v)).map (bundleIndexEmbedding q v) := by
    ext p
    rcases p with ⟨w,n⟩
    constructor
    · intro h
      obtain ⟨hp, he⟩ := mem_filter.mp h
      change w = v at he
      subst w
      obtain ⟨i, hi, he⟩ := (mem_blockIndexedPattern q s pick v n).mp hp
      exact mem_map.mpr ⟨i, hi, Prod.ext rfl he⟩
    · intro h
      obtain ⟨i, hi, h⟩ := mem_map.mp h
      obtain ⟨rfl,rfl⟩ : v = w ∧ (i:ℕ) = n := Prod.mk.inj h
      exact mem_filter.mpr ⟨(mem_blockIndexedPattern _ _ pick _ _).mpr ⟨i,hi,rfl⟩, rfl⟩
  rw [bundlePatternCounts, eq, card_map, blockEmptyCounts]

private def indexedPatternFiber (q : I → ℕ) (P : Finset (I × ℕ)) (v : I) : Finset (Fin (q v)) :=
  univ.filter (fun i => (v, i.val) ∈ P)

private theorem indexedPatternFiber_card (q : I → ℕ) (P : Finset (I × ℕ))
    (hP : P ⊆ indexedBundleSet q) (v : I) :
    (indexedPatternFiber q P v).card = bundlePatternCounts Prod.fst P v := by
  have eq : (indexedPatternFiber q P v).map (bundleIndexEmbedding q v) = P.filter (fun p => p.1 = v) := by
    ext p
    rcases p with ⟨w,n⟩
    constructor
    · intro h
      obtain ⟨i, hi, eq⟩ := mem_map.mp h
      obtain ⟨rfl,rfl⟩ : v = w ∧ (i:ℕ) = n := Prod.mk.inj eq
      exact mem_filter.mpr ⟨(mem_filter.mp hi).2, rfl⟩
    · intro h
      obtain ⟨hp,rfl⟩ := mem_filter.mp h
      have hn := (mem_indexedBundleSet _ _).mp (hP hp)
      exact mem_map.mpr ⟨⟨n,hn⟩, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩
  rw [bundlePatternCounts, ← eq, card_map]

private theorem blockIndexedPattern_eq_iff (q s : I → ℕ) (pick : BlockBundlePick q s)
    (P : Finset (I × ℕ)) (hP : P ⊆ indexedBundleSet q) :
    blockIndexedPattern q s pick = P ↔ ∀ v, emptyBundleIndices (pick v) = indexedPatternFiber q P v := by
  constructor
  · intro h v
    ext i
    simp only [indexedPatternFiber, mem_filter, mem_univ, true_and, ← h, mem_blockIndexedPattern]
    constructor
    · exact fun hi => ⟨i, hi, rfl⟩
    · rintro ⟨j,hj,hij⟩
      simpa [Fin.ext hij] using hj
  · intro h
    ext p
    rcases p with ⟨v,n⟩
    rw [mem_blockIndexedPattern, h v]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro hp
      have hn := (mem_indexedBundleSet _ _).mp (hP hp)
      exact ⟨⟨n,hn⟩, mem_filter.mpr ⟨mem_univ _,hp⟩, rfl⟩

/-- Divide the number of selections with a specified pattern by the
number for the completely nonempty pattern. -/
theorem blockIndexedPattern_normalized (q s : I → ℕ) (width : ∀ v, 0 < s v)
    (P : Finset (I × ℕ)) (hP : P ⊆ indexedBundleSet q) :
    (((univ : Finset (BlockBundlePick q s)).filter (fun pick => blockIndexedPattern q s pick = P)).card : ℝ) /
      (∏ v, (((2:ℕ)^(s v)-1 : ℕ) : ℝ)^(q v)) =
    ∏ v, bundleOdds (s v) ^ bundlePatternCounts Prod.fst P v := by
  let choices (v : I) := (allBundleSelections (q v) (s v)).filter
    (fun p => emptyBundleIndices p = indexedPatternFiber q P v)
  have fibers : (univ : Finset (BlockBundlePick q s)).filter
      (fun pick => blockIndexedPattern q s pick = P) = Fintype.piFinset choices := by
    ext pick
    rw [Fintype.mem_piFinset]
    simp [choices, blockIndexedPattern_eq_iff q s pick P hP]
  rw [fibers, Fintype.card_piFinset, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro v _
  have p : (2:ℕ) ≤ 2^(s v) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) (width v)
  have N0 : 0 < (((2:ℕ)^(s v)-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < (2:ℕ)^(s v)-1 by omega)
  let k := (indexedPatternFiber q P v).card
  have valid : k ≤ q v := by simpa [k] using card_le_univ (indexedPatternFiber q P v)
  let N : ℝ := (((2:ℕ)^(s v)-1 : ℕ) : ℝ)
  have eq : N^(q v) = N^(q v-k) * N^k := by rw [← pow_add, Nat.sub_add_cancel valid]
  have odds : bundleOdds (s v) = N⁻¹ := by
    simp [N, bundleOdds, Nat.cast_sub (show 1 ≤ (2:ℕ)^(s v) by omega)]
  rw [show (choices v).card = ((2:ℕ)^(s v)-1)^(q v-k) from
    card_selections_with_emptyBundleIndices _, Nat.cast_pow, odds, ← indexedPatternFiber_card q P hP v]
  change N^(q v-k)/N^(q v) = (N⁻¹)^k
  rw [eq, inv_pow, ← one_div, mul_comm (N^(q v-k)) (N^k)]
  calc
    _ = (1*N^(q v-k))/(N^k*N^(q v-k)) := by rw [one_mul]
    _ = _ := mul_div_mul_right _ _ (pow_pos (show 0 < N from N0) _).ne'

/-- Weight each actual bundle selection by its unforced-clause fraction
and divide by the completely nonempty variable count. -/
theorem normalized_bundleSelectionFamily (E : Finset (I × I)) (q s : I → ℕ)
    (t : ℝ) (width : ∀ v, 0 < s v) (F : Finset (Finset I)) :
    (∑ pick ∈ (univ : Finset (BlockBundlePick q s)).filter
      (fun pick => bundlePatternStatus Prod.fst (blockIndexedPattern q s pick) ∈ F),
        (1/2:ℝ)^(t*∑ e ∈ E, (blockEmptyCounts q s pick e.1:ℝ)*blockEmptyCounts q s pick e.2)) /
      (∏ v, (((2:ℕ)^(s v)-1 : ℕ) : ℝ)^(q v)) =
    bundlePatternFamilyWeight E Prod.fst (fun v => bundleOdds (s v)) t (indexedBundleSet q) F := by
  let A := (indexedBundleSet q).powerset.filter (fun P => bundlePatternStatus Prod.fst P ∈ F)
  let f := blockIndexedPattern q s
  let g (P : Finset (I × ℕ)) :=
    (1/2:ℝ)^(t*∑ e ∈ E, (bundlePatternCounts Prod.fst P e.1:ℝ)*bundlePatternCounts Prod.fst P e.2)
  let N : ℝ := ∏ v, (((2:ℕ)^(s v)-1 : ℕ) : ℝ)^(q v)
  have filterEq : (univ : Finset (BlockBundlePick q s)).filter
      (fun pick => bundlePatternStatus Prod.fst (blockIndexedPattern q s pick) ∈ F) =
      univ.filter (fun pick => f pick ∈ A) := by
    ext p
    simp only [A, f, mem_filter, mem_univ, true_and, mem_powerset]
    exact ⟨fun h => ⟨blockIndexedPattern_subset q s p, h⟩, And.right⟩
  rw [filterEq]
  simp_rw [← blockIndexedPattern_counts q s]
  change (∑ pick ∈ univ.filter (fun pick => f pick ∈ A), g (f pick))/N = _
  have fiberwise := sum_fiberwise_eq_sum_filter (univ : Finset (BlockBundlePick q s)) A f (g ∘ f)
  simp only [Function.comp_apply] at fiberwise
  rw [← fiberwise, sum_div]
  unfold bundlePatternFamilyWeight
  change ∑ P ∈ A, (∑ pick ∈ univ.filter (fun pick => f pick = P), g (f pick))/N =
    ∑ P ∈ A, emptyPatternWeight E (fun v => bundleOdds (s v)) t (bundlePatternCounts Prod.fst P)
  apply sum_congr rfl
  intro P hP
  have eq : ∑ pick ∈ univ.filter (fun pick => f pick = P), g (f pick) =
      ∑ _ ∈ univ.filter (fun pick => f pick = P), g P := by
    exact sum_congr rfl (fun pick hp => congrArg g (mem_filter.mp hp).2)
  rw [eq, sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]
  rw [show (((univ : Finset (BlockBundlePick q s)).filter (fun pick => f pick = P)).card : ℝ) / N =
    ∏ v, bundleOdds (s v)^bundlePatternCounts Prod.fst P v from
      blockIndexedPattern_normalized q s width P (mem_powerset.mp (mem_filter.mp hP).1)]
  exact mul_comm _ _

end DominationUnimodality
