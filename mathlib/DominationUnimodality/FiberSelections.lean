module

public import DominationUnimodality.GraphOperations
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Selections on disjoint fibers factor into independent selections in each fiber. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {F : I → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- The selected elements of one fiber of a finite disjoint union. -/
def selectionFiber (s : Finset (Sigma F)) (i : I) : Finset (F i) :=
  univ.filter fun x => ⟨i, x⟩ ∈ s

omit [Fintype I] in
@[simp] theorem mem_selectionFiber (s : Finset (Sigma F)) (i : I) (x : F i) :
    x ∈ selectionFiber s i ↔ (⟨i, x⟩ : Sigma F) ∈ s := by simp [selectionFiber]

/-- A selected set is equivalent to one selected subset in each fiber. -/
def selectionEquiv : Finset (Sigma F) ≃ (∀ i, Finset (F i)) where
  toFun := selectionFiber
  invFun := fun f => univ.sigma f
  left_inv := by
    intro s
    ext ⟨i, x⟩
    simp
  right_inv := by
    intro f
    funext i
    ext x
    simp

theorem selectionFiber_card (s : Finset (Sigma F)) :
    s.card = ∑ i, (selectionFiber s i).card := by
  have partition := congrArg Finset.card (selectionEquiv.left_inv s)
  simpa only [selectionEquiv, card_sigma] using partition.symm

/-- Independent constraints on fibers give a product of rank polynomials. -/
theorem rankPolynomial_fiber_product (good : ∀ i, Finset (F i) → Prop)
    [∀ i, DecidablePred (good i)] :
    rankPolynomial (fun s : Finset (Sigma F) => ∀ i, good i (selectionFiber s i)) =
      ∏ i, rankPolynomial (good i) := by
  classical
  let w (i : I) (s : Finset (F i)) : ℕ[X] := if good i s then X^s.card else 0
  have rearrange := Fintype.sum_equiv selectionEquiv
    (fun s : Finset (Sigma F) =>
      if ∀ i, good i (selectionFiber s i) then (X : ℕ[X])^s.card else 0)
    (fun s : ∀ i, Finset (F i) => ∏ i, w i (s i)) (by
      intro s
      change (if ∀ i, good i (selectionFiber s i) then (X : ℕ[X])^s.card else 0) =
        ∏ i, w i (selectionFiber s i)
      by_cases h : ∀ i, good i (selectionFiber s i)
      · simp only [ite_eq_left h, w, ite_eq_left (h _), prod_pow_eq_pow_sum]
        rw [selectionFiber_card s]
      · obtain ⟨i, hi⟩ := not_forall.mp h
        rw [ite_eq_right h]
        exact (prod_eq_zero (mem_univ i) (by simp [w, hi])).symm)
  rw [rankPolynomial, sum_filter, rearrange, ← Fintype.prod_sum]
  apply prod_congr rfl
  intro i _
  exact (sum_filter (good i) (fun s => (X : ℕ[X]) ^ s.card)).symm

/-- The set of fibers in which at least one element has been selected. -/
def occupiedFibers (s : Finset (Sigma F)) : Finset I :=
  univ.filter fun i => (selectionFiber s i).Nonempty

@[simp] theorem mem_occupiedFibers (s : Finset (Sigma F)) (i : I) :
    i ∈ occupiedFibers s ↔ (selectionFiber s i).Nonempty := by simp [occupiedFibers]

/-- The rank polynomial for selections with a specified set of occupied
fibers is the product of the nonempty-subset polynomials on those fibers. -/
theorem rankPolynomial_occupied_eq (T : Finset I) :
    rankPolynomial (fun s : Finset (Sigma F) => occupiedFibers s = T) =
      ∏ i ∈ T, rankPolynomial (fun u : Finset (F i) => u.Nonempty) := by
  classical
  let good (i : I) (u : Finset (F i)) := if i ∈ T then u.Nonempty else u = ∅
  have goodIff (s : Finset (Sigma F)) :
      occupiedFibers s = T ↔ ∀ i, good i (selectionFiber s i) := by
    have extensional : occupiedFibers s = T ↔ ∀ i, (selectionFiber s i).Nonempty ↔ i ∈ T := by
      simp only [Finset.ext_iff, mem_occupiedFibers]
    rw [extensional]
    constructor
    · intro h i
      by_cases hi : i ∈ T
      · exact (ite_eq_left hi).mpr ((h i).mpr hi)
      · exact (ite_eq_right hi).mpr (not_nonempty_iff_eq_empty.mp (fun h' => hi ((h i).mp h')))
    · intro h i
      by_cases hi : i ∈ T
      · simp [hi]
        simpa only [good, ite_eq_left hi] using h i
      · have hi' := h i
        simp only [good, ite_eq_right hi] at hi'
        simp [hi, hi']
  rw [rankPolynomial_congr _ _ goodIff, rankPolynomial_fiber_product good]
  have each (i : I) :
      rankPolynomial (good i) =
        if i ∈ T then rankPolynomial (fun u : Finset (F i) => u.Nonempty) else 1 := by
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi]
      exact rankPolynomial_congr _ _ (fun _ => by simp only [good, ite_eq_left hi])
    · rw [ite_eq_right hi]
      have poly := rankPolynomial_congr (good i) (fun u : Finset (F i) => u = ∅)
        (fun _ => by simp only [good, ite_eq_right hi])
      rw [poly]
      have ht : (univ : Finset (Finset (F i))).filter (fun u => u = ∅) = {∅} := by ext u; simp
      rw [rankPolynomial, ht]
      simp
  simp_rw [each]
  rw [prod_ite]
  simp

/-- Group a selection polynomial by which fibers it meets. -/
theorem rankPolynomial_project (good : Finset I → Prop) [DecidablePred good] :
    rankPolynomial (fun s : Finset (Sigma F) => good (occupiedFibers s)) =
      ∑ T ∈ univ with good T, ∏ i ∈ T, rankPolynomial (fun u : Finset (F i) => u.Nonempty) := by
  classical
  unfold rankPolynomial at *
  have regroup := (sum_fiberwise_of_maps_to
    (s := (univ : Finset (Finset (Sigma F))).filter fun s => good (occupiedFibers s))
    (t := (univ : Finset (Finset I)).filter good) (g := occupiedFibers)
    (fun s hs => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩)
    (fun s => (X : ℕ[X])^s.card)).symm
  rw [regroup]
  apply sum_congr rfl
  intro T hT
  have fiber : ((univ : Finset (Finset (Sigma F))).filter fun s => good (occupiedFibers s)).filter
      (fun s => occupiedFibers s = T) = univ.filter fun s => occupiedFibers s = T := by
    ext s
    have valid := (mem_filter.mp hT).2
    simp only [mem_filter, mem_univ, true_and]
    aesop
  rw [fiber]
  exact rankPolynomial_occupied_eq T

end DominationUnimodality
