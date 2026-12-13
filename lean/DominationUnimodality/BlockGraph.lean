module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A sparse symmetric block graph with an edge between every two large parts. -/

@[expose] public section

open Finset

namespace DominationUnimodality

private abbrev Tables (m D : ℕ) := (Fin m × Fin D) → Fin m

private def avoidingTables {m D : ℕ} (S T : Finset (Fin m)) : Finset (Tables m D) :=
  Fintype.piFinset fun i => if i.1 ∈ S then univ \ T else univ

private theorem mem_avoidingTables {m D : ℕ} (S T : Finset (Fin m)) (f : Tables m D) :
    f ∈ avoidingTables S T ↔ ∀ i ∈ S, ∀ j, f (i, j) ∉ T := by
  rw [avoidingTables, Fintype.mem_piFinset]
  constructor
  · intro h i hi j
    have step := h (i, j)
    simpa only [hi, ite_true, mem_sdiff, mem_univ, true_and] using step
  · rintro h ⟨i, j⟩
    dsimp
    by_cases hi : i ∈ S
    · simp [hi, h i hi j]
    · simp [hi]

private theorem card_avoidingTables {m D : ℕ} (S T : Finset (Fin m)) :
    (avoidingTables (D := D) S T).card =
      (m - T.card) ^ (S.card * D) * m ^ ((m - S.card) * D) := by
  rw [avoidingTables, Fintype.card_piFinset, Fintype.prod_prod_type]
  have inner (i : Fin m) : (∏ _j : Fin D, (if i ∈ S then univ \ T else univ).card) =
      if i ∈ S then (m - T.card)^D else m^D := by
    by_cases h : i ∈ S <;> simp [h, card_sdiff_of_subset (subset_univ T)]
  simp only [inner]
  rw [prod_ite]
  have hs : (univ.filter (fun i => i ∈ S)) = S := by ext i; simp
  have hn : (univ.filter (fun i => i ∉ S)) = univ \ S := by ext i; simp
  simp only [hs, hn, prod_const, card_sdiff_of_subset (subset_univ S), card_univ,
    Fintype.card_fin, ← pow_mul]
  rw [Nat.mul_comm D S.card, Nat.mul_comm D (m - S.card)]

private theorem avoidingTables_bound {m D : ℕ} (hm : 0 < m) (hD : 262144 ≤ D)
    (S T : Finset (Fin m)) (largeS : m ≤ 256 * S.card) (largeT : m ≤ 256 * T.card) :
    ((avoidingTables (D := D) S T).card : ℝ) ≤ (m : ℝ)^(m * D) * Real.exp (-4 * m) := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have tcard : T.card ≤ m := by simpa using card_le_univ T
  have scard : S.card ≤ m := by simpa using card_le_univ S
  have dBig : (262144 : ℝ) ≤ D := by exact_mod_cast hD
  have Sbig : (m : ℝ) ≤ 256 * (S.card : ℝ) := by exact_mod_cast largeS
  have Tbig : (m : ℝ) ≤ 256 * (T.card : ℝ) := by exact_mod_cast largeT
  have magnitude : 4 * (m : ℝ)^2 ≤ (S.card : ℝ) * T.card * D := by
    calc
      _ ≤ (262144 : ℝ) * S.card * T.card := by
        nlinarith only [mul_le_mul Sbig Tbig mp.le (by positivity)]
      _ = (S.card : ℝ) * T.card * 262144 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left dBig (by positivity)
  have exponent : ((S.card * D : ℕ) : ℝ) * (-((T.card : ℝ) / m)) ≤ -4 * (m : ℝ) := by
    apply (mul_le_mul_iff_right₀ mp).mp
    push_cast
    field_simp
    nlinarith only [magnitude]
  have oneEntry : (m : ℝ) - T.card ≤ m * Real.exp (-((T.card : ℝ) / m)) := calc
    _ = (m : ℝ) * (1 - (T.card : ℝ) / m) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(T.card / (m : ℝ))))
      mp.le
  rw [card_avoidingTables, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub tcard]
  calc
    _ ≤ ((m : ℝ) * Real.exp (-((T.card : ℝ)/m)))^(S.card * D) * (m : ℝ)^((m-S.card)*D) := by
      have nonneg : (0 : ℝ) ≤ m - T.card := sub_nonneg.mpr (by exact_mod_cast tcard)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nonneg oneEntry _) (by positivity)
    _ = (m : ℝ)^(m*D) * Real.exp (((S.card*D : ℕ) : ℝ) * (-((T.card : ℝ)/m))) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_right_comm, ← pow_add,
        ← Nat.add_mul, Nat.add_sub_cancel' scard]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by positivity)

private theorem exists_table_hits_large {m D : ℕ} (hm : 0 < m) (hD : 262144 ≤ D) :
    ∃ f : Tables m D, ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j, f (i, j) ∈ T := by
  classical
  let pairs : Finset (Finset (Fin m) × Finset (Fin m)) :=
    univ.filter fun p => m ≤ 256 * p.1.card ∧ m ≤ 256 * p.2.card
  let bad : Finset (Tables m D) := pairs.biUnion fun p => avoidingTables p.1 p.2
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have countPairs : (pairs.card : ℝ) ≤ (4 : ℝ)^m := by
    have bound : pairs.card ≤ 4^m := calc
      _ ≤ Fintype.card (Finset (Fin m) × Finset (Fin m)) := card_le_univ _
      _ = _ := by rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]; norm_num
    exact_mod_cast bound
  have union_le : (bad.card : ℝ) ≤ (4 : ℝ)^m * ((m : ℝ)^(m*D) * Real.exp (-4 * m)) := calc
    _ ≤ ∑ p ∈ pairs, ((avoidingTables (D := D) p.1 p.2).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := pairs) (t := fun p => avoidingTables (D := D) p.1 p.2))
    _ ≤ ∑ _p ∈ pairs, ((m : ℝ)^(m*D) * Real.exp (-4 * m)) := by
      apply sum_le_sum
      intro p hp
      exact avoidingTables_bound hm hD p.1 p.2 (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right countPairs (by positivity)
  have factor : (4 : ℝ)^m * Real.exp (-4 * m) < 1 := by
    have e4 : (4 : ℝ) < Real.exp 4 := by linarith only [Real.add_one_le_exp 4]
    have qlt : (4 : ℝ) * Real.exp (-4) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_lt_one (Real.exp_pos 4)).mpr e4
    rw [mul_comm (-4 : ℝ), Real.exp_nat_mul, ← mul_pow]
    exact pow_lt_one₀ (by positivity) qlt (Nat.ne_of_gt hm)
  have strict : (bad.card : ℝ) < (m : ℝ)^(m*D) := by
    have := mul_lt_mul_of_pos_right factor (pow_pos mp (m*D))
    nlinarith only [union_le, this]
  have notFull : bad.card < (univ : Finset (Tables m D)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast strict
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card notFull
  refine ⟨f, fun S T hS hT => ?_⟩
  by_contra! missing
  exact hf (mem_biUnion.mpr ⟨(S, T), by simp [pairs, hS, hT],
    (mem_avoidingTables S T f).mpr missing⟩)

/-- On each side use m block indices. There is a symmetric incidence matrix
with a diagonal matching, O(m) edges, and no empty large rectangle. -/
theorem exists_sparse_symmetric_blockGraph {m : ℕ} (hm : 0 < m) :
    ∃ edges : Finset (Fin m × Fin m),
      edges.card ≤ (2 * 262144 + 1) * m ∧
      (∀ i, (i, i) ∈ edges) ∧
      (∀ i j, (i, j) ∈ edges ↔ (j, i) ∈ edges) ∧
      (∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
        ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ edges) := by
  obtain ⟨f, hf⟩ := exists_table_hits_large (D := 262144) hm le_rfl
  let forward : Finset (Fin m × Fin m) :=
    univ.image fun x : Fin m × Fin 262144 => (x.1, f x)
  let diagonal : Finset (Fin m × Fin m) := univ.image fun i : Fin m => (i, i)
  let edges := (forward ∪ forward.image Prod.swap) ∪ diagonal
  refine ⟨edges, ?_, ?_, ?_, ?_⟩
  · have hFor : forward.card ≤ m * 262144 := by
      simpa [Fintype.card_prod] using (card_image_le (s := (univ : Finset (Fin m × Fin 262144)))
        (f := fun x => (x.1, f x)))
    have hDiag : diagonal.card ≤ m := by
      simpa using (card_image_le (s := (univ : Finset (Fin m))) (f := fun i => (i, i)))
    calc
      _ ≤ (forward ∪ forward.image Prod.swap).card + diagonal.card := card_union_le _ _
      _ ≤ (forward.card + (forward.image Prod.swap).card) + diagonal.card :=
        Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ (m * 262144 + m * 262144) + m := by
        exact Nat.add_le_add (Nat.add_le_add hFor (card_image_le.trans hFor)) hDiag
      _ = _ := by ring
  · intro i
    exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  · have swap (i j : Fin m) (hij : (i, j) ∈ edges) : (j, i) ∈ edges := by
      obtain h | h := mem_union.mp hij
      · obtain fwd | rev := mem_union.mp h
        · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(i, j), fwd, rfl⟩))
        · obtain ⟨⟨a, b⟩, mem, eq⟩ := mem_image.mp rev
          have eq' : (a, b) = (j, i) := by simpa using congrArg Prod.swap eq
          exact mem_union_left _ (mem_union_left _ (eq' ▸ mem))
      · obtain ⟨k, _, eq⟩ := mem_image.mp h
        have same : i = j := (congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq)
        simpa [same] using hij
    exact fun i j => ⟨swap i j, swap j i⟩
  · intro S T hS hT
    obtain ⟨i, hi, c, hit⟩ := hf S T hS hT
    exact ⟨i, hi, f (i, c), hit,
      mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(i, c), mem_univ _, rfl⟩))⟩

end DominationUnimodality
