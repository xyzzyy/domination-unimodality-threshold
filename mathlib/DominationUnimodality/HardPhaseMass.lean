module

public import DominationUnimodality.HardBalance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both independent-status phases have substantial mass at the balanced point. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {m : ℕ}

def allIndependentStatuses (E : Finset (Fin m × Fin m)) : Finset (Finset (Fin m ⊕ Fin m)) :=
  univ.filter fun S => independentStatus E S.toLeft S.toRight

def leftIndependentStatuses (E : Finset (Fin m × Fin m)) : Finset (Finset (Fin m ⊕ Fin m)) :=
  (allIndependentStatuses E).filter fun S => blockPhase S.toLeft

def rightIndependentStatuses (E : Finset (Fin m × Fin m)) : Finset (Finset (Fin m ⊕ Fin m)) :=
  (allIndependentStatuses E).filter fun S => blockPhase S.toRight

theorem leftIndependentStatuses_uniform (E : Finset (Fin m × Fin m)) (a b : ℝ) :
    statusFamilyWeight (leftIndependentStatuses E) (Sum.elim (fun _ => a) (fun _ => b)) =
      leftPhaseWeight E a b := by
  unfold statusFamilyWeight leftIndependentStatuses allIndependentStatuses leftPhaseWeight
  rw [filter_filter, sum_filter]
  apply sum_congr rfl
  intro S _
  split
  · rw [prod_sum_eq_prod_toLeft_mul_prod_toRight]
    simp [prod_const]
  · rfl

theorem rightIndependentStatuses_uniform (E : Finset (Fin m × Fin m)) (a b : ℝ) :
    statusFamilyWeight (rightIndependentStatuses E) (Sum.elim (fun _ => a) (fun _ => b)) =
      rightPhaseWeight E a b := by
  unfold statusFamilyWeight rightIndependentStatuses allIndependentStatuses rightPhaseWeight
  rw [filter_filter, sum_filter]
  apply sum_congr rfl
  intro S _
  split
  · rw [prod_sum_eq_prod_toLeft_mul_prod_toRight]
    simp [prod_const]
  · rfl

/-- Once the rounded block weights have a single-block path between the
two ordered endpoints, both phases contain at least two fifths of the
independent-status weight at some point on that path. -/
theorem exists_hardPhaseMass (E : Finset (Fin m × Fin m)) (mBig : 80 ≤ m)
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ E)
    (w : ℕ → Fin m ⊕ Fin m → ℝ) (steps : ℕ) {δ : ℝ} (δ0 : 0 ≤ δ) (δSmall : δ ≤ 1/20)
    (w0 : ∀ k ≤ steps, ∀ v, 0 ≤ w k v)
    (upper : ∀ k ≤ steps, ∀ v, w k v ≤ Real.exp 710)
    (lowerLeft : ∀ k ≤ steps, ∀ i, Real.exp 709 ≤ w k (Sum.inl i))
    (start : statusFamilyWeight (rightIndependentStatuses E) (w 0) ≤
      statusFamilyWeight (leftIndependentStatuses E) (w 0))
    (stop : statusFamilyWeight (leftIndependentStatuses E) (w steps) ≤
      statusFamilyWeight (rightIndependentStatuses E) (w steps))
    (changes : ∀ k < steps, ∃ j b, w (k+1) = Function.update (w k) j b ∧
      w k j ≤ b ∧ b ≤ (1+δ) * w k j) :
    ∃ k ≤ steps, let Z := statusFamilyWeight (allIndependentStatuses E) (w k)
      (2/5)*Z ≤ statusFamilyWeight (leftIndependentStatuses E) (w k) ∧
        (2/5)*Z ≤ statusFamilyWeight (rightIndependentStatuses E) (w k) := by
  classical
  let all := allIndependentStatuses E
  let L := leftIndependentStatuses E
  let R := rightIndependentStatuses E
  let rest := (univ : Finset (Finset (Fin m ⊕ Fin m))).filter
    (fun s => independentStatus E s.toLeft s.toRight ∧
      ¬ blockPhase s.toLeft ∧ ¬ blockPhase s.toRight)
  have disjointLR : Disjoint L R := by
    refine disjoint_left.mpr fun S hL hR => ?_
    have ind := (mem_filter.mp (mem_filter.mp hL).1).2
    have includesL := (mem_filter.mp hL).2
    have includesR := (mem_filter.mp hR).2
    have small := independentStatus_of_left_phase expands ind includesL
    unfold blockPhase at includesR
    omega
  have disjointRest : Disjoint (L ∪ R) rest := by
    apply disjoint_left.mpr
    intro S hs hr
    obtain h | h := mem_union.mp hs
    · exact (mem_filter.mp hr).2.2.1 (mem_filter.mp h).2
    · exact (mem_filter.mp hr).2.2.2 (mem_filter.mp h).2
  have cover : L ∪ R ∪ rest = all := by
    ext S
    simp [L, R, rest, all, leftIndependentStatuses, rightIndependentStatuses, allIndependentStatuses]
    tauto
  obtain ⟨k, hk, difference, small⟩ :=
    exists_balanced_status_weights L R all w steps δ0 w0 (filter_subset _ _) start stop changes
  refine ⟨k, hk, ?_⟩
  let Z := statusFamilyWeight all (w k)
  have Z0 : 0 ≤ Z := sum_nonneg fun _ _ => prod_nonneg fun v _ => w0 k hk v
  let pure := (univ : Finset (Fin m)).map (Function.Embedding.inl : Fin m ↪ Fin m ⊕ Fin m)
  have pureMem : pure ∈ all := by
    simp [pure, all, allIndependentStatuses, independentStatus]
  have pureLe : (∏ i, w k (Sum.inl i)) ≤ Z := by
    have bound := single_le_sum (s := all) (f := fun S => ∏ v ∈ S, w k v)
      (fun S _ => prod_nonneg fun v _ => w0 k hk v) pureMem
    simpa [pure, Z, statusFamilyWeight] using bound
  have expSmall : Real.exp (-(m:ℝ)/4) ≤ 1/20 := by
    have mReal : (80:ℝ) ≤ m := by exact_mod_cast mBig
    rw [show -(m:ℝ)/4 = -((m:ℝ)/4) by ring, Real.exp_neg, ← one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith only [mReal, Real.add_one_le_exp ((m:ℝ)/4)]
  have residual : statusFamilyWeight rest (w k) ≤ (1/20)*Z := calc
    _ ≤ Real.exp (-(m:ℝ)/4) * ∏ i, w k (Sum.inl i) :=
      residualIndependentWeight_exponential E expands (w k) (w0 k hk) (upper k hk) (lowerLeft k hk)
    _ ≤ Real.exp (-(m:ℝ)/4) * Z := mul_le_mul_of_nonneg_left pureLe (Real.exp_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right expSmall Z0
  have exactSum : Z = statusFamilyWeight L (w k) + statusFamilyWeight R (w k) +
      statusFamilyWeight rest (w k) := by
    unfold Z statusFamilyWeight
    rw [← cover, sum_union disjointRest, sum_union disjointLR]
  have near : statusFamilyWeight R (w k) - statusFamilyWeight L (w k) ≤ (1/20)*Z :=
    small.trans (mul_le_mul_of_nonneg_right δSmall Z0)
  have bounds := balanced_family_mass
    (L := statusFamilyWeight L (w k)) (R := statusFamilyWeight R (w k))
    (Z := Z) (ε := 1/20) (δ := 1/20) (by linarith only [exactSum, residual]) difference near
  constructor <;> linarith only [Z0, bounds.1, bounds.2]

end DominationUnimodality
