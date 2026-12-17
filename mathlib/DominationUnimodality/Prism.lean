module

public import DominationUnimodality.ClauseGeometry
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-! The total domination polynomial of a bipartite prism is a square. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two-layer prism over a graph. -/
def prismGraph (G : SimpleGraph V) : SimpleGraph (Bool × V) :=
  (⊤ : SimpleGraph Bool).boxProd G

instance (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (prismGraph G).Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 ≠ y.1 ∧ x.2 = y.2 ∨ G.Adj x.2 y.2 ∧ x.1 = y.1))

/-- Re-index a bipartite prism by the two parts of its induced bipartition. -/
def prismPartEquiv (color : V → Bool) : Bool × V ≃ V ⊕ V where
  toFun p := if p.1 = color p.2 then .inl p.2 else .inr p.2
  invFun
    | .inl v => (color v, v)
    | .inr v => (!color v, v)
  left_inv := by rintro ⟨b, v⟩; cases b <;> cases h : color v <;> simp [h]
  right_inv := by rintro (v | v) <;> cases h : color v <;> simp [h]

omit [Fintype V] [DecidableEq V] in
/-- Projection from the opposite part of the prism gives the closed
neighborhood in the base graph. -/
theorem prismPartEquiv_adj (G : SimpleGraph V) (color : V → Bool)
    (proper : ∀ v w, G.Adj v w → color v ≠ color w) (x y : Bool × V) :
    (prismGraph G).Adj x y ↔
      (incidenceGraph (fun v w => v = w ∨ G.Adj v w)).Adj
        (prismPartEquiv color x) (prismPartEquiv color y) := by
  rcases x with ⟨b, v⟩
  rcases y with ⟨c, w⟩
  have distinct : G.Adj v w → color v ≠ color w := proper v w
  have same : v = w → color v = color w := congrArg color
  rw [prismGraph, SimpleGraph.boxProd_adj]
  cases b <;> cases c <;> cases h : color v <;> cases h' : color w <;>
    simp_all [prismPartEquiv, incidenceGraph, G.adj_comm v w, eq_comm (a := v) (b := w)]
  all_goals
    intro sameVertex
    subst w
    simp_all

private theorem ordinary_iff_closed_hits (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    hits (neighborhoodFamily G true) s ↔ ∀ v, ∃ w ∈ s, v = w ∨ G.Adj v w := by
  rw [hits_neighborhoodFamily_iff]
  simp [eq_comm, or_comm]

private theorem total_closed_incidence_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset (V ⊕ V)) :
    hits (neighborhoodFamily (incidenceGraph (fun v w => v = w ∨ G.Adj v w)) false) s ↔
      hits (neighborhoodFamily G true) s.toLeft ∧ hits (neighborhoodFamily G true) s.toRight := by
  rw [hits_neighborhoodFamily_iff, ordinary_iff_closed_hits, ordinary_iff_closed_hits]
  simp only [Bool.false_eq_true, false_and, or_false]
  constructor
  · intro h
    constructor
    · intro v
      obtain ⟨w, hw, adj⟩ := h (Sum.inr v)
      cases w with
      | inl w =>
        exact ⟨w, mem_toLeft.mpr hw, adj.imp Eq.symm SimpleGraph.Adj.symm⟩
      | inr w => exact False.elim adj
    · intro v
      obtain ⟨w, hw, adj⟩ := h (Sum.inl v)
      cases w with
      | inl w => exact False.elim adj
      | inr w => exact ⟨w, mem_toRight.mpr hw, adj⟩
  · rintro ⟨left, right⟩ (v | v)
    · obtain ⟨w, hw, adj⟩ := right v
      exact ⟨Sum.inr w, mem_toRight.mp hw, adj⟩
    · obtain ⟨w, hw, adj⟩ := left v
      exact ⟨Sum.inl w, mem_toLeft.mp hw, adj.imp Eq.symm SimpleGraph.Adj.symm⟩

/-- The total domination polynomial of the prism over a bipartite graph
is the square of the ordinary domination polynomial of the base graph. -/
theorem totalDominationPolynomial_prism (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → Bool) (proper : ∀ v w, G.Adj v w → color v ≠ color w) :
    dominationPolynomial (prismGraph G) false = (dominationPolynomial G true)^2 := by
  rw [dominationPolynomial_equiv (prismGraph G)
    (incidenceGraph (fun v w => v = w ∨ G.Adj v w)) (prismPartEquiv color)
    (prismPartEquiv_adj G color proper) false]
  unfold dominationPolynomial
  rw [pow_two, ← rankPolynomial_sum_product]
  exact rankPolynomial_congr _ _ (total_closed_incidence_iff G)

/-- A vertex in the prism has all its base neighbors and one matching neighbor. -/
theorem degreeCount_prism (G : SimpleGraph V) [DecidableRel G.Adj] (p : Bool × V) :
    degreeCount (prismGraph G) p = degreeCount G p.2 + 1 := by
  rcases p with ⟨layer, v⟩
  let embed : V ↪ Bool × V := ⟨fun u => (layer, u), fun _ _ h => congrArg Prod.snd h⟩
  have adj : univ.filter ((prismGraph G).Adj (layer, v)) =
      insert (!layer, v) ((univ.filter (G.Adj v)).map embed) := by
    apply Finset.ext
    rintro ⟨other, u⟩
    rw [mem_filter, mem_insert, mem_map]
    simp only [mem_filter, mem_univ, true_and]
    change (layer ≠ other ∧ v = u ∨ G.Adj v u ∧ layer = other) ↔
      (other, u) = (!layer, v) ∨ ∃ w, G.Adj v w ∧ (layer, w) = (other, u)
    cases layer <;> cases other <;> simp [eq_comm (a := u) (b := v)]
  have distinct : (!layer, v) ∉ (univ.filter (G.Adj v)).map embed := by
    intro h
    obtain ⟨u, _, eq⟩ := mem_map.mp h
    change (layer, u) = (!layer, v) at eq
    cases layer <;> simp at eq
  unfold degreeCount
  rw [adj, card_insert_of_notMem distinct, card_map]

/-- Taking the prism increases the minimum degree by one. -/
theorem prism_minDegree (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (base : HasMinimumDegree G d) : HasMinimumDegree (prismGraph G) (d + 1) := by
  constructor
  · intro p
    rw [degreeCount_prism]
    exact Nat.succ_le_succ (base.1 p.2)
  · obtain ⟨v, hv⟩ := base.2
    exact ⟨(false, v), by rw [degreeCount_prism, hv]⟩

/-- Non-unimodality of the squared polynomial transfers to the prism. -/
theorem prism_nonunimodal_of_square_nonunimodal (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → Bool) (proper : ∀ v w, G.Adj v w → color v ≠ color w)
    (h : ¬ UnimodalThrough ((dominationPolynomial G true)^2).coeff (Fintype.card (Bool × V))) :
    ¬ UnimodalThrough (dominationPolynomial (prismGraph G) false).coeff
      (Fintype.card (Bool × V)) := by
  rw [totalDominationPolynomial_prism G color proper]
  exact h

end DominationUnimodality
