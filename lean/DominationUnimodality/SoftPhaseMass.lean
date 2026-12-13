module

public import DominationUnimodality.HardPhaseMass
public import DominationUnimodality.SoftPhases
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Balance the ordinary-domination phases and bound the excluded defect mass. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {m : ℕ}

def softBlockEdgeEmbedding (m : ℕ) :
    (Fin m × Fin m) ↪ ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) where
  toFun e := (Sum.inl e.1, Sum.inr e.2)
  inj' := by
    intro e f h
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))

/-- The edges between the left and right blocks on their disjoint union. -/
def softBlockEdges (E : Finset (Fin m × Fin m)) :
    Finset ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) :=
  E.map (softBlockEdgeEmbedding m)

theorem softBlockEdges_independent_iff (E : Finset (Fin m × Fin m)) (X : Finset (Fin m ⊕ Fin m)) :
    internalEdges (softBlockEdges E) X = ∅ ↔ independentStatus E X.toLeft X.toRight := by
  constructor
  · intro he i hi j hj hh
    have hp : (Sum.inl i, Sum.inr j) ∈ internalEdges (softBlockEdges E) X :=
      mem_filter.mpr ⟨mem_map.mpr ⟨(i,j), hh, rfl⟩, mem_toLeft.mp hi, mem_toRight.mp hj⟩
    exact notMem_empty _ (he ▸ hp)
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨whereEdge, hf, hg⟩ := mem_filter.mp he
    obtain ⟨⟨i,j⟩, hEdge, rfl⟩ := mem_map.mp whereEdge
    exact h i (mem_toLeft.mpr hf) j (mem_toRight.mpr hg) hEdge

theorem softBlockEdges_loopless (E : Finset (Fin m × Fin m)) :
    ∀ e ∈ softBlockEdges E, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_map.mp he
  simp [softBlockEdgeEmbedding]

/-- Include every status whose isolated bad blocks belong to the given family. -/
def softStatusFamily (E : Finset (Fin m × Fin m)) (family : Finset (Finset (Fin m ⊕ Fin m))) :
    Finset (Finset (Fin m ⊕ Fin m)) :=
  univ.filter fun X => isolatedBadBlocks (softBlockEdges E) X ∈ family

/-- These statuses have fewer than one defective block per 1024 blocks on one side. -/
def lightSoftStatusFamily (E : Finset (Fin m × Fin m)) (family : Finset (Finset (Fin m ⊕ Fin m))) :
    Finset (Finset (Fin m ⊕ Fin m)) :=
  (softStatusFamily E family).filter fun X => 1024 * (defectsInStatus (softBlockEdges E) X).card < m

theorem softStatusFamily_weight_compare (E : Finset (Fin m × Fin m))
    (F : Finset (Finset (Fin m ⊕ Fin m))) (sub : F ⊆ allIndependentStatuses E)
    (W : Finset (Fin m ⊕ Fin m) → ℝ) (w : Fin m ⊕ Fin m → ℝ)
    {ρ : ℝ} (ρ0 : 0 ≤ ρ) (W0 : ∀ X, 0 ≤ W X) (w0 : ∀ v, 0 ≤ w v)
    (exactWeight : ∀ X ∈ allIndependentStatuses E, W X = ∏ v ∈ X, w v)
    (pointwise : ∀ X, W X ≤ (∏ v ∈ isolatedBadBlocks (softBlockEdges E) X, w v) *
      ρ^(defectsInStatus (softBlockEdges E) X).card) :
    statusFamilyWeight F w ≤ (∑ X ∈ softStatusFamily E F, W X) ∧
      (∑ X ∈ softStatusFamily E F, W X) ≤ statusFamilyWeight F w*(1+ρ)^(2*m) := by
  have cardBlocks : Fintype.card (Fin m ⊕ Fin m) = 2*m := by
    rw [Fintype.card_sum]; simp; omega
  simpa only [cardBlocks, softStatusFamily, statusFamilyWeight] using
    soft_family_weight_compare (softBlockEdges E) F W (fun X => ∏ v ∈ X, w v) ρ0 W0
      (fun X => prod_nonneg (fun v _ => w0 v))
      (fun X hX => (softBlockEdges_independent_iff E X).mpr ((mem_filter.mp (sub hX)).2))
      (fun X hX => exactWeight X (sub hX)) pointwise

/-- Explicit bounds for the partition factor, the residual phase, and the defect tail. -/
theorem soft_phase_numerical_bounds {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρsmall : ρ ≤ 1/10000)
    (large : 262144 ≤ m) :
    (1+ρ)^(2*m) ≤ (Real.exp (1/200))^(253 * (m:ℝ)/256) ∧
      (1+ρ)^(2*m) * Real.exp (-(m:ℝ)/4) ≤ 1/100 ∧
      (1+2*ρ)^(2*m) / (2:ℝ)^((m+1023)/1024 : ℕ) ≤ 1/100 := by
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have mm : (262144:ℝ) ≤ m := by exact_mod_cast large
  have powExp {x : ℝ} (x0 : 0 ≤ x) :
      (1+x)^(2*m) ≤ Real.exp (2*(m:ℝ)*x) := by
    calc
      _ ≤ (Real.exp x)^(2*m) := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have ρmul := mul_le_mul_of_nonneg_left ρsmall m0
  have expInv {r c : ℝ} (c0 : 0 < c) (largeR : 1/c ≤ 1+r) :
      Real.exp (-r) ≤ c := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos r)).mpr
    have hexp : 1+r ≤ Real.exp r := by linarith only [Real.add_one_le_exp r]
    have h := mul_le_mul_of_nonneg_left (largeR.trans hexp) c0.le
    rw [mul_one_div, div_self c0.ne'] at h
    exact h
  constructor
  · refine (powExp ρ0).trans ?_
    rw [← Real.exp_mul, Real.exp_le_exp]
    linarith only [ρmul, m0]
  constructor
  · calc
      _ ≤ Real.exp (2*(m:ℝ)*ρ) * Real.exp (-(m:ℝ)/4) :=
        mul_le_mul_of_nonneg_right (powExp ρ0) (Real.exp_nonneg _)
      _ ≤ Real.exp (-(m:ℝ)/8) := by rw [← Real.exp_add, Real.exp_le_exp]; linarith only [ρmul, m0]
      _ ≤ _ := by
        rw [show -(m:ℝ)/8 = -((m:ℝ)/8) by ring]
        apply expInv (by norm_num)
        linarith only [mm]
  · let k := (m+1023)/1024
    have hk : (m:ℝ)/1024 ≤ k := by
      have h : m ≤ k*1024 := by dsimp [k]; omega
      exact (div_le_iff₀ (by norm_num : (0:ℝ) < 1024)).mpr (by exact_mod_cast h)
    have ln2 : (69:ℝ)/100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    calc
      _ ≤ Real.exp (2*(m:ℝ)*(2*ρ)) / (2:ℝ)^k :=
        div_le_div_of_nonneg_right (powExp (by positivity)) (by positivity)
      _ = Real.exp (2*(m:ℝ)*(2*ρ) - k*Real.log 2) := by
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      _ ≤ Real.exp (-(m:ℝ)/4096) := by
        rw [Real.exp_le_exp]
        have h₁ := mul_le_mul_of_nonneg_left ln2 (Nat.cast_nonneg (α:=ℝ) k)
        have h₂ := mul_le_mul_of_nonneg_right hk (by norm_num : (0:ℝ) ≤ 69/100)
        linarith only [h₁, h₂, ρmul, m0]
      _ ≤ _ := by
        have h : Real.exp (-((m:ℝ)/8192)) ≤ 1/10 :=
          expInv (by norm_num) (by linarith only [mm])
        rw [show -(m:ℝ)/4096 = -((m:ℝ)/8192) + -((m:ℝ)/8192) by ring, Real.exp_add]
        exact (mul_self_le_mul_self (Real.exp_nonneg _) h).trans (by norm_num)

/-- The complement of the two near-pure families among independent statuses. -/
def residualIndependentStatuses (E : Finset (Fin m × Fin m)) :
    Finset (Finset (Fin m ⊕ Fin m)) :=
  univ.filter fun S => independentStatus E S.toLeft S.toRight ∧
    ¬ blockPhase S.toLeft ∧ ¬ blockPhase S.toRight

/-- Both near-pure families have substantial mass after excluding large defect sets.
The path hypotheses express the effect of adding one bundle at a time. -/
theorem exists_softPhaseMass (E : Finset (Fin m × Fin m)) (large : 262144 ≤ m)
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ E)
    (W : ℕ → Finset (Fin m ⊕ Fin m) → ℝ) (w : ℕ → Fin m ⊕ Fin m → ℝ) (steps : ℕ)
    {ρ : ℝ} (ρ0 : 0 ≤ ρ) (ρsmall : ρ ≤ 1/10000)
    (W0 : ∀ j ≤ steps, ∀ X, 0 ≤ W j X)
    (w0 : ∀ j ≤ steps, ∀ v, 0 ≤ w j v)
    (w_upper : ∀ j ≤ steps, ∀ v, w j v ≤ Real.exp 710)
    (w_lower : ∀ j ≤ steps, ∀ i, Real.exp 709 ≤ w j (Sum.inl i))
    (exactWeight : ∀ j ≤ steps, ∀ X ∈ allIndependentStatuses E,
      W j X = ∏ v ∈ X, w j v)
    (pointwise : ∀ j ≤ steps, ∀ X, W j X ≤
      (∏ v ∈ isolatedBadBlocks (softBlockEdges E) X, w j v) *
        ρ^(defectsInStatus (softBlockEdges E) X).card)
    (atStart : (∑ X ∈ softStatusFamily E (rightIndependentStatuses E), W 0 X) ≤
      ∑ X ∈ softStatusFamily E (leftIndependentStatuses E), W 0 X)
    (atEnd : (∑ X ∈ softStatusFamily E (leftIndependentStatuses E), W steps X) ≤
      ∑ X ∈ softStatusFamily E (rightIndependentStatuses E), W steps X)
    (leftMonotone : ∀ j < steps, (∑ X ∈ softStatusFamily E (leftIndependentStatuses E), W j X) ≤
      ∑ X ∈ softStatusFamily E (leftIndependentStatuses E), W (j+1) X)
    (totalMonotone : ∀ j < steps, (∑ X, W j X) ≤ ∑ X, W (j+1) X)
    (rightIncrease : ∀ j < steps, (∑ X ∈ softStatusFamily E (rightIndependentStatuses E), W (j+1) X) -
      (∑ X ∈ softStatusFamily E (rightIndependentStatuses E), W j X) ≤ (1/100) * ∑ X, W j X) :
    ∃ j ≤ steps, let Z := ∑ X, W j X
      (12/25)*Z ≤ (∑ X ∈ lightSoftStatusFamily E (leftIndependentStatuses E), W j X) ∧
        (12/25)*Z ≤ ∑ X ∈ lightSoftStatusFamily E (rightIndependentStatuses E), W j X := by
  classical
  let LS := softStatusFamily E (leftIndependentStatuses E)
  let RS := softStatusFamily E (rightIndependentStatuses E)
  let ES := softStatusFamily E (residualIndependentStatuses E)
  let L (j : ℕ) := ∑ X ∈ LS, W j X
  let R (j : ℕ) := ∑ X ∈ RS, W j X
  let Z (j : ℕ) := ∑ X, W j X
  have Z0 (j : ℕ) (hj : j ≤ steps) : 0 ≤ Z j := sum_nonneg (fun X _ => W0 j hj X)
  obtain ⟨j, hj, sign, close⟩ := exists_balanced_crossing L R Z steps
    (δ := 1/100) (by norm_num) Z0 atStart atEnd leftMonotone totalMonotone rightIncrease
  have cardBlocks : Fintype.card (Fin m ⊕ Fin m) = 2*m := by
    rw [Fintype.card_sum]; simp; omega
  let J := softBlockEdges E
  let H (s : Finset (Fin m ⊕ Fin m)) := ∏ v ∈ s, w j v
  have H0 (s) : 0 ≤ H s := prod_nonneg fun v _ => w0 j hj v
  have iso (X) : independentStatus E (isolatedBadBlocks J X).toLeft (isolatedBadBlocks J X).toRight :=
    (softBlockEdges_independent_iff E _).mp (isolatedBadBlocks_independent J X)
  have leftRight : Disjoint LS RS := by
    apply disjoint_left.mpr
    intro X hL hR
    have l := (mem_filter.mp (mem_filter.mp hL).2).2
    have r := (mem_filter.mp (mem_filter.mp hR).2).2
    change blockPhase (isolatedBadBlocks J X).toRight at r
    have small := independentStatus_of_left_phase expands (iso X) l
    unfold blockPhase at r
    omega
  have restDisjoint : Disjoint (LS ∪ RS) ES := by
    apply disjoint_left.mpr
    intro X hh hE
    have h := (mem_filter.mp (mem_filter.mp hE).2).2
    obtain hL | hR := mem_union.mp hh
    · exact h.2.1 ((mem_filter.mp (mem_filter.mp hL).2).2)
    · exact h.2.2 ((mem_filter.mp (mem_filter.mp hR).2).2)
  have cover : LS ∪ RS ∪ ES = univ := by
    ext X
    have i := iso X
    simp [LS, RS, ES, softStatusFamily, residualIndependentStatuses,
      leftIndependentStatuses, rightIndependentStatuses, allIndependentStatuses, J, i]
    tauto
  have partition : Z j = L j + R j + ∑ X ∈ ES, W j X := by
    unfold Z L R
    rw [← cover, sum_union restDisjoint, sum_union leftRight]
  have compare {F : Finset (Finset (Fin m ⊕ Fin m))} (sub : F ⊆ allIndependentStatuses E) :
      (∑ X ∈ F, H X) ≤ (∑ X ∈ softStatusFamily E F, W j X) ∧
        (∑ X ∈ softStatusFamily E F, W j X) ≤ (∑ X ∈ F, H X)*(1+ρ)^(2*m) := by
    exact softStatusFamily_weight_compare E F sub (W j) (w j) ρ0 (W0 j hj) (w0 j hj)
      (exactWeight j hj) (pointwise j hj)
  have hardLe : (∑ X ∈ allIndependentStatuses E, H X) ≤ Z j := by
    have h := (compare (F := allIndependentStatuses E) (by rfl)).1
    have hh : softStatusFamily E (allIndependentStatuses E) = univ := by
      ext X
      simpa [softStatusFamily, allIndependentStatuses, J] using iso X
    simpa only [hh] using h
  let pure := (univ : Finset (Fin m)).map (Function.Embedding.inl : Fin m ↪ Fin m ⊕ Fin m)
  have pureMem : pure ∈ allIndependentStatuses E := by
    simp [pure, allIndependentStatuses, independentStatus]
  have pureLe : (∏ i, w j (Sum.inl i)) ≤ Z j := by
    have h := single_le_sum (s := allIndependentStatuses E) (f := H) (fun X _ => H0 X) pureMem
    simpa [pure, H] using h.trans hardLe
  obtain ⟨_, residualBound, defectBound⟩ := soft_phase_numerical_bounds ρ0 ρsmall large
  have residualHard := residualIndependentWeight_exponential E expands (w j) (w0 j hj)
    (w_upper j hj) (w_lower j hj)
  have residualSoft : (∑ X ∈ ES, W j X) ≤ (1/100)*Z j := by
    have comp := (compare (F := residualIndependentStatuses E)
      (fun X hX => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hX).2.1⟩)).2
    calc
      _ ≤ _ := comp
      _ ≤ (Real.exp (-(m:ℝ)/4) * ∏ i, w j (Sum.inl i))*(1+ρ)^(2*m) :=
        mul_le_mul_of_nonneg_right residualHard (by positivity)
      _ = ((1+ρ)^(2*m) * Real.exp (-(m:ℝ)/4)) * ∏ i, w j (Sum.inl i) := by ring
      _ ≤ (1/100)*Z j :=
        mul_le_mul residualBound pureLe (prod_nonneg fun i _ => w0 j hj (Sum.inl i)) (by norm_num)
  have balanced := balanced_family_mass (L:=L j) (R:=R j) (Z:=Z j)
    (ε:=1/100) (δ:=1/100) (by linarith only [partition, residualSoft]) sign close
  have remove {F : Finset (Finset (Fin m ⊕ Fin m))} (sub : F ⊆ allIndependentStatuses E)
      (full : (1-1/100-1/100)*Z j/2 ≤ ∑ X ∈ softStatusFamily E F, W j X) :
      (12/25)*Z j ≤ ∑ X ∈ lightSoftStatusFamily E F, W j X := by
    let k := (m+1023)/1024
    have ceil (d : ℕ) : (¬ 1024*d < m) ↔ k ≤ d := by dsimp [k]; omega
    have heaviest := soft_family_large_defects J F (W j) H k ρ0 (by norm_num : (1:ℝ) ≤ 2)
      H0 (pointwise j hj)
    dsimp only at heaviest
    rw [cardBlocks] at heaviest
    have Hle : (∑ X ∈ F, H X) ≤ Z j :=
      (sum_le_sum_of_subset_of_nonneg sub (fun X _ _ => H0 X)).trans hardLe
    have tail : (∑ X ∈ (softStatusFamily E F).filter
      (fun X => ¬ 1024*(defectsInStatus J X).card < m), W j X) ≤ (1/100)*Z j := by
      rw [softStatusFamily, filter_filter]
      simp_rw [ceil]
      exact heaviest.trans (by
        rw [mul_comm (∑ X ∈ F, H X)]
        exact mul_le_mul defectBound Hle (sum_nonneg fun X _ => H0 X) (by norm_num))
    have p := sum_filter_add_sum_filter_not (s:=softStatusFamily E F)
      (fun X => 1024*(defectsInStatus J X).card < m) (W j)
    change (∑ X ∈ lightSoftStatusFamily E F, W j X) + _ = _ at p
    linarith only [p, tail, full]
  exact ⟨j, hj, remove (filter_subset _ _) balanced.1, remove (filter_subset _ _) balanced.2⟩

end DominationUnimodality
