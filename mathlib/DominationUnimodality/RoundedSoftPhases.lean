module

public import DominationUnimodality.SoftPhaseEndpoints
public import DominationUnimodality.SoftBundleWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Balance the concrete normalized ordinary-domination reference model. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- Use initial segments of the natural numbers to index the bundles in each block. -/
def indexedBundleSet (q : I → ℕ) : Finset (I × ℕ) :=
  univ.biUnion (fun i => (range (q i)).map (Function.Embedding.sectR i ℕ))

theorem mem_indexedBundleSet (q : I → ℕ) (p : I × ℕ) :
    p ∈ indexedBundleSet q ↔ p.2 < q p.1 := by
  rcases p with ⟨i,j⟩
  simp only [indexedBundleSet, mem_biUnion, mem_univ, true_and, mem_map, mem_range]
  constructor
  · rintro ⟨v, k, hk, h⟩
    obtain ⟨rfl, rfl⟩ : v = i ∧ k = j := Prod.mk.inj h
    exact hk
  · exact fun h => ⟨i, j, h, rfl⟩

theorem indexedBundleSet_counts (q : I → ℕ) (i : I) :
    bundlePatternCounts Prod.fst (indexedBundleSet q) i = q i := by
  have h : (indexedBundleSet q).filter (fun b => b.1 = i) =
      (range (q i)).map (Function.Embedding.sectR i ℕ) := by
    ext p
    rcases p with ⟨v,j⟩
    simp only [mem_filter, mem_indexedBundleSet, mem_map, mem_range]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨j, h, rfl⟩
    · rintro ⟨k, hk, h⟩
      obtain ⟨rfl, rfl⟩ : i = v ∧ k = j := Prod.mk.inj h
      exact ⟨hk, rfl⟩
  unfold bundlePatternCounts
  rw [h, card_map, card_range]

theorem indexedBundleSet_update (q : I → ℕ) (i : I) :
    indexedBundleSet (Function.update q i (q i+1)) =
      insert (i, q i) (indexedBundleSet q) := by
  ext p
  rcases p with ⟨v,j⟩
  by_cases h : v = i
  · subst v
    simp only [mem_indexedBundleSet, Function.update_self, mem_insert, Prod.mk.injEq, true_and]
    omega
  · simp [mem_indexedBundleSet, Function.update_of_ne h, h, Prod.mk.injEq]

/-- Increase the right counts in order, adding one bundle at each step. -/
theorem exists_rounded_right_path {m qMin qMax : ℕ} (ordered : qMin ≤ qMax) :
    ∃ (r : ℕ → Fin m → ℕ) (steps : ℕ),
      r 0 = (fun _ => qMin) ∧ r steps = (fun _ => qMax) ∧
      (∀ j i, qMin ≤ r j i ∧ r j i ≤ qMax) ∧
      (∀ j < steps, ∃ i, r (j+1) = Function.update (r j) i (r j i+1)) := by
  let D := qMax-qMin
  let steps := m*D
  let r (j : ℕ) (i : Fin m) := qMin + min D (j-(i:ℕ)*D)
  have qEq : qMin+D = qMax := Nat.add_sub_of_le ordered
  refine ⟨r, steps, ?_, ?_, ?_, ?_⟩
  · funext i
    simp [r]
  · funext i
    have h := Nat.mul_le_mul_right D (show (i:ℕ)+1 ≤ m from i.isLt)
    dsimp [steps, r]
    rw [Nat.add_mul, Nat.one_mul] at h
    rw [min_eq_left (by omega), qEq]
  · intro j i
    exact ⟨Nat.le_add_right _ _, (Nat.add_le_add_left (min_le_left _ _) _).trans qEq.le⟩
  · intro j hj
    have D0 : 0 < D := by
      by_contra! h
      have hD : D = 0 := by omega
      simp [steps, hD] at hj
    have iLarge : j/D < m := (Nat.div_lt_iff_lt_mul D0).mpr hj
    let i : Fin m := ⟨j/D, iLarge⟩
    have hmod := Nat.mod_lt j D0
    have hjEq : (i:ℕ)*D+j%D = j := by
      simpa [i, mul_comm, add_comm] using Nat.mod_add_div j D
    refine ⟨i, ?_⟩
    funext k
    rcases lt_trichotomy k i with h | rfl | h
    · have hd := Nat.mul_le_mul_right D (show (k:ℕ)+1 ≤ (i:ℕ) from h)
      rw [Nat.add_mul, Nat.one_mul] at hd
      simp only [r, Function.update_of_ne h.ne]
      rw [min_eq_left (by omega), min_eq_left (by omega)]
    · rw [Function.update_self]
      have h₁ : j-(i:ℕ)*D = j%D := by omega
      have h₂ : j+1-(i:ℕ)*D = j%D+1 := by omega
      simp [r, h₁, h₂, min_eq_right hmod.le, min_eq_right (by omega : j%D+1 ≤ D), add_assoc]
    · have hd := Nat.mul_le_mul_right D (show (i:ℕ)+1 ≤ (k:ℕ) from h)
      rw [Nat.add_mul, Nat.one_mul] at hd
      simp only [r, Function.update_of_ne h.ne']
      rw [Nat.sub_eq_zero_of_le (by omega : j+1 ≤ (k:ℕ)*D),
        Nat.sub_eq_zero_of_le (by omega : j ≤ (k:ℕ)*D)]

/-- The concrete soft reference model has two light phases with each
phase containing at least 12/25 of the normalized total weight. -/
theorem exists_roundedSoftPhases {m a b : ℕ} (mLarge : 262144 ≤ m)
    (aLarge : 14 ≤ a) (bLarge : 14 ≤ b) (E : Finset (Fin m × Fin m))
    (symmetric : ∀ i j, (i, j) ∈ E ↔ (j, i) ∈ E)
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ E) :
    ∃ q : ℕ, ∃ r : Fin m → ℕ, NearBundleTarget a q ∧ (∀ i, NearBundleTarget b (r i)) ∧
      let z := Sum.elim (fun _ : Fin m => bundleOdds a) (fun _ : Fin m => bundleOdds b)
      let A := indexedBundleSet (Sum.elim (fun _ => q) r)
      let mass := bundlePatternFamilyWeight (softBlockEdges E) Prod.fst z 48 A
      (12/25)*mass univ ≤ mass (lightSoftStatusFamily E (leftIndependentStatuses E)) ∧
        (12/25)*mass univ ≤ mass (lightSoftStatusFamily E (rightIndependentStatuses E)) := by
  obtain ⟨qLeft, qMin, qMax, ordered, leftCost, rightCost, lowAdvantage, highAdvantage⟩ :=
    exists_soft_endpoint_bundle_counts aLarge bLarge
  obtain ⟨r, steps, rStart, rStop, rRange, rStep⟩ := exists_rounded_right_path (m := m) ordered
  let J := softBlockEdges E
  let s : Fin m ⊕ Fin m → ℕ := Sum.elim (fun _ => a) (fun _ => b)
  let q (j : ℕ) : Fin m ⊕ Fin m → ℕ := Sum.elim (fun _ => qLeft) (r j)
  let z (v : Fin m ⊕ Fin m) := bundleOdds (s v)
  let w (j : ℕ) (v : Fin m ⊕ Fin m) := bundleBadRatio (s v) (q j v)
  let available (j : ℕ) := indexedBundleSet (q j)
  let mass (j : ℕ) := bundlePatternFamilyWeight J Prod.fst z 48 (available j)
  let W (j : ℕ) (X : Finset (Fin m ⊕ Fin m)) := mass j {X}
  let L := softStatusFamily E (leftIndependentStatuses E)
  let R := softStatusFamily E (rightIndependentStatuses E)
  have widthLarge (v : Fin m ⊕ Fin m) : 14 ≤ s v := by cases v <;> assumption
  have wide (v : Fin m ⊕ Fin m) : 0 < s v := by have := widthLarge v; omega
  have cost (j : ℕ) (v : Fin m ⊕ Fin m) : NearBundleTarget (s v) (q j v) := by
    rcases v with (i | i)
    · exact leftCost
    · exact rightCost _ (rRange j i).1 (rRange j i).2
  have zBounds (j : ℕ) (v : Fin m ⊕ Fin m) := bundleOdds_soft_bounds (widthLarge v) (cost j v)
  have z0 (v : Fin m ⊕ Fin m) : 0 ≤ z v := (zBounds 0 v).1
  have zsmall (v : Fin m ⊕ Fin m) : z v ≤ 1/100 := (zBounds 0 v).2.1
  have wRange (j : ℕ) (v : Fin m ⊕ Fin m) := bundleBadRatio_bounds (wide v) (cost j v).1 (cost j v).2
  have w0 (j : ℕ) (v : Fin m ⊕ Fin m) : 0 ≤ w j v := (Real.exp_nonneg _).trans (wRange j v).1
  have W0 (j : ℕ) (X : Finset (Fin m ⊕ Fin m)) : 0 ≤ W j X := by
    unfold W mass bundlePatternFamilyWeight
    exact sum_nonneg fun _ _ => emptyPatternWeight_nonneg J z z0 48 _
  have wEq (j : ℕ) (v : Fin m ⊕ Fin m) :
      (1+z v)^bundlePatternCounts Prod.fst (available j) v-1 = w j v := by
    change (1+bundleOdds (s v))^bundlePatternCounts Prod.fst (indexedBundleSet (q j)) v-1 =
      bundleBadRatio (s v) (q j v)
    rw [indexedBundleSet_counts, bundleBadRatio_eq_odds _ (wide v)]
  have familySum (j : ℕ) (F : Finset (Finset (Fin m ⊕ Fin m))) : ∑ X ∈ F, W j X = mass j F :=
    sum_bundlePatternStatusWeights J Prod.fst z 48 (available j) F
  have Wexact (j : ℕ) (X : Finset (Fin m ⊕ Fin m)) (hX : X ∈ allIndependentStatuses E) :
      W j X = ∏ v ∈ X, w j v := by
    have h := (softBlockEdges_independent_iff E X).mpr (mem_filter.mp hX).2
    have eq := bundlePatternStatusWeight_of_independent J Prod.fst z 48 (available j) h
    simpa only [wEq] using eq
  have Wbound (j : ℕ) (X : Finset (Fin m ⊕ Fin m)) :
      W j X ≤ (∏ v ∈ isolatedBadBlocks J X, w j v) * (1/10000:ℝ)^(defectsInStatus J X).card := by
    have small (v : Fin m ⊕ Fin m) :
        (1+z v*(1/2:ℝ)^((48:ℝ)/2))^bundlePatternCounts Prod.fst (available j) v-1 ≤ 1/10000 := by
      change (1+z v*(1/2:ℝ)^((48:ℝ)/2))^bundlePatternCounts Prod.fst
        (indexedBundleSet (q j)) v-1 ≤ 1/10000
      rw [indexedBundleSet_counts]
      exact (zBounds j v).2.2.1
    simpa only [wEq] using bundlePatternStatusWeight_le J Prod.fst z 48 (available j) X
      (by norm_num) z0 (by norm_num) small
  have wStart : w 0 = Sum.elim (fun _ => bundleBadRatio a qLeft) (fun _ => bundleBadRatio b qMin) := by
    funext v
    cases v <;> simp [w, s, q, rStart]
  have wStop : w steps = Sum.elim (fun _ => bundleBadRatio a qLeft) (fun _ => bundleBadRatio b qMax) := by
    funext v
    cases v <;> simp [w, s, q, rStop]
  have endpoint {j : ℕ} {x y : ℝ} (eq : w j = Sum.elim (fun _ => x) (fun _ => y)) :
      (Real.exp (1/200)*y ≤ x → (∑ X ∈ R, W j X) ≤ ∑ X ∈ L, W j X) ∧
        (Real.exp (1/200)*x ≤ y → (∑ X ∈ L, W j X) ≤ ∑ X ∈ R, W j X) := by
    have i : Fin m := ⟨0, by omega⟩
    have x0 : 0 ≤ x := by simpa [eq] using w0 j (Sum.inl i)
    have y0 : 0 ≤ y := by simpa [eq] using w0 j (Sum.inr i)
    apply softPhaseEndpoint_order E mLarge symmetric expands (W j) (a := x) (b := y) x0 y0
      (by norm_num) le_rfl (W0 j)
    · simpa only [eq] using Wexact j
    · simpa only [eq] using Wbound j
  have stepBound (j : ℕ) (hj : j < steps) (F : Finset (Finset (Fin m ⊕ Fin m))) :
      mass j F ≤ mass (j+1) F ∧ mass (j+1) F - mass j F ≤ (1/100)*mass j univ := by
    obtain ⟨i, ri⟩ := rStep j hj
    let v : Fin m ⊕ Fin m := Sum.inr i
    have qNext : q (j+1) = Function.update (q j) v (q j v+1) := by
      funext u
      rcases u with (k | k)
      · rw [Function.update_of_ne (by simp [v])]
        rfl
      · by_cases h : k = i
        · subst k
          simp [q, v, ri]
        · rw [Function.update_of_ne (fun h' => h (Sum.inr.inj h'))]
          simp [q, ri, Function.update_of_ne h]
    have availableNext : available (j+1) = insert (v, q j v) (available j) := by
      unfold available
      rw [qNext, indexedBundleSet_update]
    have fresh : (v, q j v) ∉ available j := by simp [available, mem_indexedBundleSet]
    have h := bundlePatternFamilyWeight_insert J Prod.fst z 48 (available j) F _
      fresh z0 (by norm_num)
    rw [← availableNext] at h
    refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (zsmall v) ?_)⟩
    change 0 ≤ mass j univ
    rw [← familySum j]
    exact sum_nonneg fun X _ => W0 j X
  obtain ⟨j, _, light⟩ := exists_softPhaseMass E mLarge expands W w steps
    (ρ := 1/10000) (by norm_num) le_rfl (fun j _ => W0 j) (fun j _ => w0 j)
    (fun j _ v => (wRange j v).2) (fun j _ i => (wRange j (Sum.inl i)).1)
    (fun j _ => Wexact j) (fun j _ => Wbound j)
    ((endpoint wStart).1 lowAdvantage) ((endpoint wStop).2 highAdvantage)
    (fun j hj => by simpa only [familySum] using (stepBound j hj L).1)
    (fun j hj => by simpa only [familySum] using (stepBound j hj univ).1)
    (fun j hj => by simpa only [familySum] using (stepBound j hj R).2)
  refine ⟨qLeft, r j, leftCost, (fun i => cost j (Sum.inr i)), ?_⟩
  have zEq : z = Sum.elim (fun _ : Fin m => bundleOdds a) (fun _ : Fin m => bundleOdds b) := by
    funext v
    cases v <;> rfl
  simpa only [familySum, mass, available, q, J, zEq] using light

end DominationUnimodality
