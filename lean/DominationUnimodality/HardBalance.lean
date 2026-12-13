module

public import DominationUnimodality.PhaseWeights
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Balance the two independent-status phases by increasing block weights. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [DecidableEq I]

/-- The total weight of a family of bad-block statuses. -/
noncomputable def statusFamilyWeight (F : Finset (Finset I)) (w : I → ℝ) : ℝ :=
  ∑ S ∈ F, ∏ v ∈ S, w v

/-- Increasing one weight by a factor at most 1+δ increases every family
weight by at most δ times its previous value. -/
theorem statusFamilyWeight_update (F : Finset (Finset I)) (w : I → ℝ)
    (w0 : ∀ v, 0 ≤ w v) (j : I) {δ b : ℝ} (δ0 : 0 ≤ δ)
    (lo : w j ≤ b) (hi : b ≤ (1+δ) * w j) :
    statusFamilyWeight F w ≤ statusFamilyWeight F (Function.update w j b) ∧
      statusFamilyWeight F (Function.update w j b) ≤ (1+δ)*statusFamilyWeight F w := by
  let u := Function.update w j b
  have effect (S : Finset I) :
      (∏ v ∈ S, w v) ≤ (∏ v ∈ S, u v) ∧ (∏ v ∈ S, u v) ≤ (1+δ)*(∏ v ∈ S, w v) := by
    by_cases present : j ∈ S
    · have others : ∏ v ∈ S.erase j, u v = ∏ v ∈ S.erase j, w v := by
        apply prod_congr rfl
        intro v hv
        exact Function.update_of_ne (mem_erase.mp hv).1 _ _
      rw [← mul_prod_erase S u present, ← mul_prod_erase S w present, others]
      have rest0 : 0 ≤ ∏ v ∈ S.erase j, w v := prod_nonneg fun v _ => w0 v
      dsimp only [u]
      rw [Function.update_self]
      exact ⟨mul_le_mul_of_nonneg_right lo rest0,
        (mul_le_mul_of_nonneg_right hi rest0).trans_eq (mul_assoc _ _ _)⟩
    · have same : ∏ v ∈ S, u v = ∏ v ∈ S, w v := by
        apply prod_congr rfl
        intro v hv
        have different : v ≠ j := by
          rintro rfl
          exact present hv
        exact Function.update_of_ne different _ _
      rw [same]
      refine ⟨le_rfl, ?_⟩
      have prod0 : 0 ≤ ∏ v ∈ S, w v := prod_nonneg fun v _ => w0 v
      nlinarith only [mul_nonneg δ0 prod0]
  unfold statusFamilyWeight
  rw [mul_sum]
  exact ⟨sum_le_sum (fun S _ => (effect S).1), sum_le_sum (fun S _ => (effect S).2)⟩

/-- A sequence of single-weight increases that reverses the ordering of the
two phases contains a nearly balanced choice. -/
theorem exists_balanced_status_weights (left right allowed : Finset (Finset I))
    (weights : ℕ → I → ℝ) (steps : ℕ) {δ : ℝ} (δ0 : 0 ≤ δ)
    (w0 : ∀ k ≤ steps, ∀ v, 0 ≤ weights k v) (rightSub : right ⊆ allowed)
    (start : statusFamilyWeight right (weights 0) ≤ statusFamilyWeight left (weights 0))
    (stop : statusFamilyWeight left (weights steps) ≤ statusFamilyWeight right (weights steps))
    (changes : ∀ k < steps, ∃ j b, weights (k+1) = Function.update (weights k) j b ∧
      weights k j ≤ b ∧ b ≤ (1+δ) * weights k j) :
    ∃ k ≤ steps, 0 ≤ statusFamilyWeight right (weights k) - statusFamilyWeight left (weights k) ∧
      statusFamilyWeight right (weights k) - statusFamilyWeight left (weights k) ≤
        δ * statusFamilyWeight allowed (weights k) := by
  apply exists_balanced_crossing (fun k => statusFamilyWeight left (weights k))
    (fun k => statusFamilyWeight right (weights k))
    (fun k => statusFamilyWeight allowed (weights k)) steps δ0
  · intro k hk
    exact sum_nonneg fun S _ => prod_nonneg fun v _ => w0 k hk v
  · exact start
  · exact stop
  · intro k hk
    obtain ⟨j, b, eq, lo, hi⟩ := changes k hk
    rw [eq]
    exact (statusFamilyWeight_update left (weights k) (w0 k hk.le) j δ0 lo hi).1
  · intro k hk
    obtain ⟨j, b, eq, lo, hi⟩ := changes k hk
    rw [eq]
    exact (statusFamilyWeight_update allowed (weights k) (w0 k hk.le) j δ0 lo hi).1
  · intro k hk
    have subset : statusFamilyWeight right (weights k) ≤ statusFamilyWeight allowed (weights k) :=
      sum_le_sum_of_subset_of_nonneg rightSub (fun S _ _ => prod_nonneg fun v _ => w0 k hk.le v)
    obtain ⟨j, b, eq, lo, hi⟩ := changes k hk
    rw [eq]
    have update := (statusFamilyWeight_update right (weights k) (w0 k hk.le) j δ0 lo hi).2
    nlinarith only [update, mul_le_mul_of_nonneg_left subset δ0]

end DominationUnimodality
