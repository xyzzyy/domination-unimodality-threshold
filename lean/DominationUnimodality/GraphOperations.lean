module

public import DominationUnimodality.GraphPolynomials
public import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact polynomial identities for graph operations and graph families. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
/-- Equivalent conditions on each selected set give identical polynomials. -/
theorem rankPolynomial_congr (A B : Finset α → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ s, A s ↔ B s) : rankPolynomial A = rankPolynomial B := by
  unfold rankPolynomial
  congr 1
  ext s
  simp [h]

omit [DecidableEq α] [DecidableEq β] in
/-- Independent predicates on the two components of a sum type give a product
of their rank polynomials. -/
theorem rankPolynomial_sum_product (A : Finset α → Prop) (B : Finset β → Prop)
    [DecidablePred A] [DecidablePred B] :
    rankPolynomial (fun s : Finset (α ⊕ β) => A s.toLeft ∧ B s.toRight) =
      rankPolynomial A * rankPolynomial B := by
  let w (s : Finset α) : ℕ[X] := if A s then X ^ s.card else 0
  let z (s : Finset β) : ℕ[X] := if B s then X ^ s.card else 0
  have rearrange := Fintype.sum_equiv Finset.sumEquiv.toEquiv
    (fun s : Finset (α ⊕ β) => if A s.toLeft ∧ B s.toRight then (X : ℕ[X]) ^ s.card else 0)
    (fun s : Finset α × Finset β => w s.1 * z s.2) (by
      intro s
      by_cases ha : A s.toLeft <;> by_cases hb : B s.toRight <;>
        simp [w, z, ha, hb, ← pow_add, card_toLeft_add_card_toRight])
  rw [rankPolynomial, rankPolynomial, rankPolynomial, sum_filter, sum_filter, sum_filter]
  rw [rearrange, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro s _
  exact (mul_sum (univ : Finset (Finset β)) z (w s)).symm

/-- All subsets of a finite set have the binomial rank polynomial. -/
theorem rankPolynomial_all : rankPolynomial (fun _ : Finset α => True) =
    (1 + X : ℕ[X]) ^ Fintype.card α := by
  have sum := (Fintype.prod_add (fun _ : α => (X : ℕ[X])) (fun _ : α => 1)).symm
  simpa [rankPolynomial, add_comm] using sum

/-- Adding the empty subset to the nonempty-subset polynomial gives the
binomial polynomial. This is the subtraction-free form of Y_t = (1+x)^t - 1. -/
theorem rankPolynomial_nonempty_add_one :
    rankPolynomial (fun s : Finset α => s.Nonempty) + 1 = (1 + X : ℕ[X]) ^ Fintype.card α := by
  have decomp := sum_filter_add_sum_filter_not (s := (univ : Finset (Finset α)))
    Finset.Nonempty (fun s => (X : ℕ[X]) ^ s.card)
  have empty : (univ : Finset (Finset α)).filter (fun s => ¬ s.Nonempty) = {∅} := by
    ext s
    simp [not_nonempty_iff_eq_empty]
  rw [empty, sum_singleton, card_empty, pow_zero] at decomp
  rw [← rankPolynomial_all]
  simpa [rankPolynomial] using decomp

instance : DecidableRel (completeBipartiteGraph α β).Adj := fun x y =>
  inferInstanceAs (Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft))

/-- A total dominating set of a complete bipartite graph with two nonempty
parts must select at least one vertex in each part. -/
theorem hits_completeBipartite_iff [Nonempty α] [Nonempty β] (s : Finset (α ⊕ β)) :
    hits (neighborhoodFamily (completeBipartiteGraph α β) false) s ↔
      s.toLeft.Nonempty ∧ s.toRight.Nonempty := by
  rw [hits_neighborhoodFamily_iff]
  simp only [Bool.false_eq_true, false_and, or_false]
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty α›
    obtain ⟨b⟩ := ‹Nonempty β›
    constructor
    · obtain ⟨v, hv, adj⟩ := h (Sum.inr b)
      cases v with
      | inl v => exact ⟨v, mem_toLeft.mpr hv⟩
      | inr v => simp [completeBipartiteGraph] at adj
    · obtain ⟨v, hv, adj⟩ := h (Sum.inl a)
      cases v with
      | inl v => simp [completeBipartiteGraph] at adj
      | inr v => exact ⟨v, mem_toRight.mpr hv⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ (v | v)
    · exact ⟨Sum.inr b, mem_toRight.mp hb, by simp [completeBipartiteGraph]⟩
    · exact ⟨Sum.inl a, mem_toLeft.mp ha, by simp [completeBipartiteGraph]⟩

/-- The total domination polynomial of a complete bipartite graph is the
product of the nonempty-subset polynomials of its parts. -/
theorem totalDominationPolynomial_completeBipartite [Nonempty α] [Nonempty β] :
    dominationPolynomial (completeBipartiteGraph α β) false =
      rankPolynomial (fun s : Finset α => s.Nonempty) *
        rankPolynomial (fun s : Finset β => s.Nonempty) := by
  classical
  unfold dominationPolynomial
  rw [← rankPolynomial_sum_product]
  exact rankPolynomial_congr _ _ hits_completeBipartite_iff

/-- Relabeling a graph preserves both domination polynomials. -/
theorem dominationPolynomial_equiv (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : α ≃ β)
    (adj : ∀ v w, G.Adj v w ↔ H.Adj (e v) (e w)) (closed : Bool) :
    dominationPolynomial G closed = dominationPolynomial H closed := by
  classical
  have valid (s : Finset α) : hits (neighborhoodFamily G closed) s ↔
      hits (neighborhoodFamily H closed) (e.finsetCongr s) := by
    rw [hits_neighborhoodFamily_iff, hits_neighborhoodFamily_iff]
    constructor
    · intro h v
      obtain ⟨u, hu, edge | self⟩ := h (e.symm v)
      · exact ⟨e u, mem_map.mpr ⟨u, hu, rfl⟩,
          Or.inl (by simpa only [Equiv.apply_symm_apply] using (adj _ _).mp edge)⟩
      · exact ⟨e u, mem_map.mpr ⟨u, hu, rfl⟩, Or.inr ⟨self.1, by simp [self.2]⟩⟩
    · intro h v
      obtain ⟨w, hw, access⟩ := h (e v)
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hw
      exact ⟨u, hu, access.imp (adj _ _).mpr (fun h => ⟨h.1, e.injective h.2⟩)⟩
  unfold dominationPolynomial rankPolynomial
  rw [sum_filter, sum_filter]
  apply Fintype.sum_equiv e.finsetCongr
  intro s
  by_cases h : hits (neighborhoodFamily G closed) s
  · rw [ite_eq_left h, ite_eq_left ((valid s).mp h), Equiv.finsetCongr_apply, card_map]
  · rw [ite_eq_right h, ite_eq_right (fun hs => h ((valid s).mpr hs))]

end DominationUnimodality
