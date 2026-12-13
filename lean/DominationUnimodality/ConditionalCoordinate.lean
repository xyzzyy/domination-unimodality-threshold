module

public import DominationUnimodality.ProductMoments
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Integrate a bound on one conditional coordinate over all other coordinates. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

/-- A one-coordinate conditional bound may be multiplied by a
nonnegative observable of the remaining coordinates before summing. -/
theorem weighted_coordinate_conditional_bound (w g : (∀ i, A i) → ℝ)
    (j : I) [Nonempty (A j)] (f : A j → ℝ) (cap : ℝ)
    (g0 : ∀ x, 0 ≤ g x)
    (invariant : ∀ x (a : A j), g (Function.update x j a) = g x)
    (bound : ∀ x, (∑ a : A j, w (Function.update x j a) * f a) ≤
      cap * ∑ a : A j, w (Function.update x j a)) :
    (∑ x : (∀ i, A i), g x * (w x * f (x j))) ≤ cap * ∑ x : (∀ i, A i), g x * w x := by
  classical
  let e := Equiv.piSplitAt j A
  let base : A j := Classical.choice ‹Nonempty (A j)›
  have update (a : A j) (z : ∀ i : {i // i ≠ j}, A i) :
      e.symm (a,z) = Function.update (e.symm (base,z)) j a := by
    funext i
    by_cases eq : i = j
    · subst i; simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, eq]
  have output (a : A j) (z : ∀ i : {i // i ≠ j}, A i) : (e.symm (a,z)) j = a := by
    simp [e, Equiv.piSplitAt]
  have left := Fintype.sum_equiv e (fun x => g x * (w x * f (x j)))
    (fun az => g (e.symm (base,az.2)) * (w (e.symm az) * f az.1)) (by
    intro x
    rw [← output (e x).1 (e x).2, e.symm_apply_apply]
    have equal : g (e.symm (base,(e x).2)) = g x := by
      have i := invariant (e.symm (base,(e x).2)) (e x).1
      rw [← update, e.symm_apply_apply] at i
      exact i.symm
    rw [equal])
  have right := Fintype.sum_equiv e (fun x => g x * w x)
    (fun az => g (e.symm (base,az.2)) * w (e.symm az)) (by
    intro x
    have equal := invariant (e.symm (base,(e x).2)) (e x).1
    rw [← update, e.symm_apply_apply] at equal
    rw [← equal, e.symm_apply_apply])
  rw [left, right, Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_comm (s := (univ : Finset (A j))), sum_comm (s := (univ : Finset (A j))), mul_sum]
  apply sum_le_sum
  intro z _
  dsimp only
  rw [← mul_sum, ← mul_sum, mul_left_comm cap]
  apply mul_le_mul_of_nonneg_left _ (g0 _)
  simpa only [← update] using bound (e.symm (base,z))

end DominationUnimodality
