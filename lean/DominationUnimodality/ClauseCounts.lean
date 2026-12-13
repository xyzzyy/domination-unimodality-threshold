module

public import DominationUnimodality.ClauseGraphs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Counts for forced clauses and for selections without an anchor. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

/-- The generating polynomial of the subsets that contain a fixed required set. -/
theorem rankPolynomial_supersets (required : Finset C) :
    rankPolynomial (fun s => required ⊆ s) =
      (X : ℕ[X])^required.card * (1 + X)^(Fintype.card C - required.card) := by
  let available := univ \ required
  have reindex : ∑ s ∈ (univ : Finset (Finset C)).filter (fun s => required ⊆ s),
      (X : ℕ[X])^s.card = ∑ s ∈ available.powerset, (X : ℕ[X])^(required.card + s.card) := by
    refine sum_nbij' (· \ required) (required ∪ ·) ?_ ?_ ?_ ?_ ?_
    · intro s _
      exact mem_powerset.mpr (fun _ h => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩)
    · intro s _
      exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
    · intro s hs
      exact union_sdiff_of_subset (mem_filter.mp hs).2
    · intro s hs
      have inside : s ⊆ available := mem_powerset.mp hs
      have disjoint : Disjoint s required := disjoint_left.mpr
        (fun _ h hreq => (mem_sdiff.mp (inside h)).2 hreq)
      rw [union_comm, union_sdiff_cancel_right disjoint]
    · intro s hs
      rw [add_comm, card_sdiff_add_card_eq_card (mem_filter.mp hs).2]
  have powers : ∑ t ∈ available.powerset, (X : ℕ[X])^t.card = (1 + X)^available.card := by
    simpa [add_comm] using (Finset.prod_add (fun _ : C => (X : ℕ[X])) (fun _ : C => 1) available).symm
  have cardAvailable : available.card = Fintype.card C - required.card := by
    simp [available, card_sdiff_of_subset (subset_univ required)]
  unfold rankPolynomial
  rw [reindex, ← cardAvailable, ← powers, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [pow_add]

/-- Exactly the unhit clause vertices are forced by the selected variables. -/
def forcedClauses (neighborhood : C → Finset V) (s : Finset V) : Finset C :=
  univ.filter fun c => Disjoint s (neighborhood c)

theorem ordinary_splitClause_iff_superset (neighborhood : C → Finset V)
    (covered : ∀ v, ∃ c, v ∈ neighborhood c) (s : Finset (V ⊕ C)) :
    hits (neighborhoodFamily (splitClauseGraph neighborhood) true) s ↔
      forcedClauses neighborhood s.toLeft ⊆ s.toRight := by
  rw [ordinary_splitClause_iff neighborhood covered]
  constructor
  · intro hs c hc
    have miss := (mem_filter.mp hc).2
    exact (hs c).resolve_right (fun ⟨v, hv, hvc⟩ => disjoint_left.mp miss hv hvc)
  · intro hs c
    by_cases disjoint : Disjoint s.toLeft (neighborhood c)
    · exact Or.inl (hs (mem_filter.mpr ⟨mem_univ _, disjoint⟩))
    · exact Or.inr (not_disjoint_iff.mp disjoint)

/-- For each variable selection, forced clauses contribute x and all other
clauses contribute 1+x. -/
theorem ordinaryDominationPolynomial_splitClauseGraph (neighborhood : C → Finset V)
    (covered : ∀ v, ∃ c, v ∈ neighborhood c) :
    dominationPolynomial (splitClauseGraph neighborhood) true =
      ∑ s : Finset V, (X : ℕ[X])^(s.card + (forcedClauses neighborhood s).card) *
        (1 + X)^(Fintype.card C - (forcedClauses neighborhood s).card) := by
  classical
  unfold dominationPolynomial
  rw [rankPolynomial_congr _ _ (ordinary_splitClause_iff_superset neighborhood covered)]
  unfold rankPolynomial
  rw [sum_filter]
  have reindex := Fintype.sum_equiv Finset.sumEquiv.toEquiv
    (fun s : Finset (V ⊕ C) =>
      if forcedClauses neighborhood s.toLeft ⊆ s.toRight then (X : ℕ[X])^s.card else 0)
    (fun p : Finset V × Finset C =>
      if forcedClauses neighborhood p.1 ⊆ p.2 then (X : ℕ[X])^(p.1.card + p.2.card) else 0)
    (fun s => by
      change _ = if forcedClauses neighborhood s.toLeft ⊆ s.toRight then
        (X : ℕ[X])^(s.toLeft.card + s.toRight.card) else 0
      rw [card_toLeft_add_card_toRight])
  rw [reindex, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  have factor : ∑ t : Finset C,
      (if forcedClauses neighborhood s ⊆ t then (X : ℕ[X])^(s.card + t.card) else 0) =
      (X : ℕ[X])^s.card * rankPolynomial (fun t => forcedClauses neighborhood s ⊆ t) := by
    rw [rankPolynomial, sum_filter, mul_sum]
    apply sum_congr rfl
    intro t _
    simp only [pow_add, mul_ite, mul_zero]
  rw [factor, rankPolynomial_supersets, pow_add, mul_assoc]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Adding a nonempty anchor subset to an anchor-free valid selection
is injective in the selection and the anchor subset. Consequently at
most a fraction 2^(-d) of all valid selections avoid d anchor vertices. -/
theorem card_anchorFree_le (anchors : Finset α) (Valid : Finset α → Prop)
    [DecidablePred Valid] (upward : Monotone Valid) :
    2^anchors.card * ((univ : Finset (Finset α)).filter fun s => Valid s ∧ Disjoint s anchors).card ≤
      ((univ : Finset (Finset α)).filter Valid).card := by
  let all := (univ : Finset (Finset α)).filter Valid
  let none := all.filter (fun s => Disjoint s anchors)
  let some := all.filter (fun s => ¬ Disjoint s anchors)
  let add := anchors.powerset.erase ∅
  have injective : Set.InjOn (fun p : Finset α × Finset α => p.1 ∪ p.2) (↑(none ×ˢ add)) := by
    intro a ha b hb eq
    have recover (p : Finset α × Finset α) (h : p ∈ none ×ˢ add) :
        (p.1 ∪ p.2) \ anchors = p.1 ∧ (p.1 ∪ p.2) ∩ anchors = p.2 := by
      obtain ⟨no, chosen⟩ := mem_product.mp h
      have disj : Disjoint p.1 anchors := (mem_filter.mp no).2
      have sub : p.2 ⊆ anchors := mem_powerset.mp (mem_erase.mp chosen).2
      constructor
      · ext x
        constructor
        · intro hx
          obtain ⟨hleft | hright, outside⟩ := (mem_sdiff.mp hx).imp_left mem_union.mp
          · exact hleft
          · exact False.elim (outside (sub hright))
        · intro hx
          exact mem_sdiff.mpr ⟨mem_union_left _ hx, fun hh => disjoint_left.mp disj hx hh⟩
      · ext x
        constructor
        · intro hx
          obtain ⟨hleft | hright, inside⟩ := (mem_inter.mp hx).imp_left mem_union.mp
          · exact False.elim (disjoint_left.mp disj hleft inside)
          · exact hright
        · intro hx
          exact mem_inter.mpr ⟨mem_union_right _ hx, sub hx⟩
    have aBack := recover a ha
    have bBack := recover b hb
    exact Prod.ext (aBack.1.symm.trans ((congrArg (· \ anchors) eq).trans bBack.1))
      (aBack.2.symm.trans ((congrArg (· ∩ anchors) eq).trans bBack.2))
  have contained : ((none ×ˢ add).image fun p => p.1 ∪ p.2) ⊆ some := by
    rintro s hs
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
    obtain ⟨no, chosen⟩ := mem_product.mp hp
    have valid := (mem_filter.mp (mem_filter.mp no).1).2
    have sub := mem_powerset.mp (mem_erase.mp chosen).2
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp chosen).1
    exact mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, upward subset_union_left valid⟩,
        fun disjoint => disjoint_left.mp disjoint (mem_union_right _ ha) (sub ha)⟩
  have scale : none.card * (2^anchors.card - 1) ≤ some.card := by
    have estimate := card_le_card contained
    rw [card_image_of_injOn injective, card_product] at estimate
    simpa [add, card_erase_of_mem (empty_mem_powerset _), card_powerset] using estimate
  have partition : none.card + some.card = all.card :=
    card_filter_add_card_filter_not (s := all) (fun s => Disjoint s anchors)
  have same : (univ.filter fun s => Valid s ∧ Disjoint s anchors) = none := by ext; simp [none, all]
  rw [same]
  change 2^anchors.card * none.card ≤ all.card
  have powpos : 0 < 2^anchors.card := by positivity
  rw [← partition, mul_comm]
  calc
    _ = none.card * ((2^anchors.card - 1) + 1) := by rw [Nat.sub_add_cancel powpos]
    _ = none.card * (2^anchors.card - 1) + none.card := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ _ := by omega

end DominationUnimodality
