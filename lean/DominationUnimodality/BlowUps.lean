module

public import DominationUnimodality.FiberSelections
public import DominationUnimodality.ClauseGeometry
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Total domination in independent and clique blow-ups. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Replace each vertex by a fiber of size t and each edge by all cross edges
between its two fibers. The boolean selects clique or independent fibers. -/
def graphBlowUp (G : SimpleGraph V) (t : ℕ) (clique : Bool) :
    SimpleGraph (Sigma fun _ : V => Fin t) where
  Adj a b := G.Adj a.1 b.1 ∨ (clique = true ∧ a.1 = b.1 ∧ a ≠ b)
  symm.symm := by
    intro a b h
    exact h.imp SimpleGraph.Adj.symm (fun h => ⟨h.1, h.2.1.symm, Ne.symm h.2.2⟩)
  loopless.irrefl := by
    intro a
    simp

instance (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (clique : Bool) :
    DecidableRel (graphBlowUp G t clique).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a.1 b.1 ∨ (clique = true ∧ a.1 = b.1 ∧ a ≠ b)))

/-- A vertex is occupied exactly when some selected element projects to it. -/
theorem mem_occupiedFibers_iff_exists {t : ℕ}
    (s : Finset (Sigma fun _ : V => Fin t)) (v : V) :
    v ∈ occupiedFibers s ↔ ∃ x ∈ s, x.1 = v := by
  rw [mem_occupiedFibers]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨v, a⟩, (mem_selectionFiber _ _ _).mp ha, rfl⟩
  · rintro ⟨⟨u, a⟩, ha, rfl⟩
    exact ⟨a, (mem_selectionFiber _ _ _).mpr ha⟩

/-- Total domination in an independent blow-up is exactly total domination
of the projection onto the base graph. -/
theorem total_independentBlowUp_iff (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (positive : 0 < t) (s : Finset (Sigma fun _ : V => Fin t)) :
    hits (neighborhoodFamily (graphBlowUp G t false) false) s ↔
      hits (neighborhoodFamily G false) (occupiedFibers s) := by
  rw [hits_neighborhoodFamily_iff, hits_neighborhoodFamily_iff]
  simp only [Bool.false_eq_true, false_and, or_false]
  constructor
  · intro h v
    obtain ⟨x, hx, hxAdj⟩ := h ⟨v, ⟨0, positive⟩⟩
    exact ⟨x.1, (mem_occupiedFibers_iff_exists s x.1).mpr ⟨x, hx, rfl⟩,
      by simpa [graphBlowUp] using hxAdj⟩
  · intro h a
    obtain ⟨v, hv, adj⟩ := h a.1
    obtain ⟨x, hx, hxv⟩ := (mem_occupiedFibers_iff_exists s v).mp hv
    exact ⟨x, hx, Or.inl (hxv.symm ▸ adj)⟩

/-- Independent blow-up substitutes the nonempty-subset polynomial
Y_t = (1+x)^t - 1 into the base total domination polynomial. -/
theorem totalDominationPolynomial_independentBlowUp (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (positive : 0 < t) :
    dominationPolynomial (graphBlowUp G t false) false =
      (dominationPolynomial G false).comp
        (rankPolynomial (fun S : Finset (Fin t) => S.Nonempty)) := by
  unfold dominationPolynomial
  rw [rankPolynomial_congr _ _ (total_independentBlowUp_iff G positive), rankPolynomial_project]
  unfold rankPolynomial
  simp only [Polynomial.sum_comp, pow_comp, X_comp, prod_const]

/-- In a clique blow-up, a fiber with no selected neighbor in another fiber
needs at least two selections of its own. -/
theorem total_cliqueBlowUp_iff (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (positive : 0 < t) (s : Finset (Sigma fun _ : V => Fin t)) :
    hits (neighborhoodFamily (graphBlowUp G t true) false) s ↔
      ∀ v, (∃ u ∈ occupiedFibers s, G.Adj v u) ∨ 2 ≤ (selectionFiber s v).card := by
  rw [hits_neighborhoodFamily_iff]
  simp only [Bool.false_eq_true, false_and, or_false]
  constructor
  · intro h v
    by_cases near : ∃ u ∈ occupiedFibers s, G.Adj v u
    · exact Or.inl near
    · have other (a : Fin t) : ∃ w ∈ selectionFiber s v, a ≠ w := by
        obtain ⟨⟨u, w⟩, chosen, edge⟩ := h ⟨v, a⟩
        change G.Adj v u ∨ (true = true ∧ v = u ∧ (⟨v, a⟩ : Sigma fun _ : V => Fin t) ≠ ⟨u, w⟩) at edge
        obtain adj | ⟨_, equ, distinct⟩ := edge
        · exact False.elim (near ⟨u, (mem_occupiedFibers_iff_exists s u).mpr ⟨⟨u, w⟩, chosen, rfl⟩, adj⟩)
        · subst u
          exact ⟨w, (mem_selectionFiber _ _ _).mpr chosen, fun eq => distinct (by rw [eq])⟩
      obtain ⟨a, ha, _⟩ := other ⟨0, positive⟩
      obtain ⟨b, hb, hab⟩ := other a
      exact Or.inr (one_lt_card.mpr ⟨a, ha, b, hb, hab⟩)
  · intro h target
    obtain ⟨u, hu, adj⟩ | count := h target.1
    · obtain ⟨x, hx, hxU⟩ := (mem_occupiedFibers_iff_exists s u).mp hu
      exact ⟨x, hx, Or.inl (hxU.symm ▸ adj)⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp count
      have other (c : Fin t) (hc : c ∈ selectionFiber s target.1) (distinct : target.2 ≠ c) :
          ∃ x ∈ s, (graphBlowUp G t true).Adj target x := by
        refine ⟨⟨target.1, c⟩, (mem_selectionFiber _ _ _).mp hc, Or.inr ⟨rfl, rfl, ?_⟩⟩
        intro eq
        exact distinct (congrArg Sigma.snd eq)
      by_cases ha' : target.2 = a
      · exact other b hb (ha'.trans_ne hab)
      · exact other a ha ha'

/-- The vertices of the projection that are isolated in its induced graph. -/
def isolatedIn (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Finset V :=
  T.filter fun v => ∀ u ∈ T, ¬ G.Adj v u

private theorem total_cliqueBlowUp_projection (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (positive : 0 < t) (s : Finset (Sigma fun _ : V => Fin t)) :
    hits (neighborhoodFamily (graphBlowUp G t true) false) s ↔
      hits (neighborhoodFamily G true) (occupiedFibers s) ∧
        ∀ v ∈ isolatedIn G (occupiedFibers s), 2 ≤ (selectionFiber s v).card := by
  rw [total_cliqueBlowUp_iff G positive, hits_neighborhoodFamily_iff]
  constructor
  · intro h
    constructor
    · intro v
      obtain ⟨u, hu, edge⟩ | count := h v
      · exact ⟨u, hu, Or.inl edge⟩
      · have hv := (mem_occupiedFibers s v).mpr (card_pos.mp (by omega))
        exact ⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩
    · intro v hv
      obtain ⟨u, hu, edge⟩ | count := h v
      · exact ((mem_filter.mp hv).2 u hu edge).elim
      · exact count
  · rintro ⟨dom, all⟩ v
    by_cases neighbor : ∃ u ∈ occupiedFibers s, G.Adj v u
    · exact Or.inl neighbor
    · obtain ⟨u, hu, edge | ⟨_, same⟩⟩ := dom v
      · exact (neighbor ⟨u, hu, edge⟩).elim
      · subst u
        exact Or.inr (all v (mem_filter.mpr ⟨hu, fun w hw h => neighbor ⟨w, hw, h⟩⟩))

private theorem rankPolynomial_cliqueBlowUp_fiber (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (T : Finset V) :
    rankPolynomial
        (fun s : Finset (Sigma fun _ : V => Fin t) =>
          occupiedFibers s = T ∧ ∀ v ∈ isolatedIn G T, 2 ≤ (selectionFiber s v).card) =
      (rankPolynomial (fun s : Finset (Fin t) => s.Nonempty)) ^ (T.card - (isolatedIn G T).card) *
        (rankPolynomial (fun s : Finset (Fin t) => 2 ≤ s.card)) ^ (isolatedIn G T).card := by
  let I := isolatedIn G T
  let good (v : V) (u : Finset (Fin t)) :=
    (u.Nonempty ↔ v ∈ T) ∧ (v ∈ I → 2 ≤ u.card)
  have fiber_iff (s : Finset (Sigma fun _ : V => Fin t)) :
      (occupiedFibers s = T ∧ ∀ v ∈ I, 2 ≤ (selectionFiber s v).card) ↔
        ∀ v, good v (selectionFiber s v) := by
    simp only [good, Finset.ext_iff, mem_occupiedFibers]
    exact forall_and.symm
  rw [rankPolynomial_congr _ _ fiber_iff, rankPolynomial_fiber_product good]
  have sub : I ⊆ T := filter_subset _ _
  let weight (v : V) :=
    if v ∈ I then rankPolynomial (fun s : Finset (Fin t) => 2 ≤ s.card)
    else rankPolynomial (fun s : Finset (Fin t) => s.Nonempty)
  have each (v : V) : rankPolynomial (good v) = if v ∈ T then weight v else 1 := by
    by_cases hv : v ∈ T
    · rw [ite_eq_left hv]
      by_cases hi : v ∈ I
      · rw [show weight v = _ from ite_eq_left hi]
        exact rankPolynomial_congr _ _ (fun s => by
          simp only [good, hv, hi, iff_true, true_implies]
          exact and_iff_right_of_imp fun h => card_pos.mp (by omega))
      · rw [show weight v = _ from ite_eq_right hi]
        exact rankPolynomial_congr _ _ (fun s => by simp [good, hv, hi])
    · rw [ite_eq_right hv]
      have eq := rankPolynomial_congr (good v) (fun s => s = ∅) (fun s => by
        simp [good, hv, show v ∉ I from fun hi => hv (sub hi), not_nonempty_iff_eq_empty])
      rw [eq, rankPolynomial]
      have empty : (univ : Finset (Finset (Fin t))).filter (fun s => s = ∅) = {∅} := by
        ext s
        simp
      simp [empty]
  simp_rw [each]
  rw [prod_ite]
  simp only [filter_mem_eq_inter, univ_inter, prod_const_one, mul_one]
  change ∏ v ∈ T, weight v = _
  rw [← prod_sdiff sub]
  have other : (∏ v ∈ T \ I, weight v) =
      (rankPolynomial (fun s : Finset (Fin t) => s.Nonempty)) ^ (T.card - I.card) := by
    rw [← card_sdiff_of_subset sub, ← prod_const]
    exact prod_congr rfl (fun v hv => ite_eq_right (mem_sdiff.mp hv).2)
  have inside : (∏ v ∈ I, weight v) = (rankPolynomial (fun s : Finset (Fin t) => 2 ≤ s.card)) ^ I.card := by
    rw [← prod_const]
    exact prod_congr rfl (fun v hv => ite_eq_left hv)
  rw [other, inside]

/-- In a clique blow-up, each ordinarily dominating projection contributes a
nonempty factor for its non-isolated vertices and a two-or-more factor for
its isolated vertices. -/
theorem totalDominationPolynomial_cliqueBlowUp (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (positive : 0 < t) :
    dominationPolynomial (graphBlowUp G t true) false =
      ∑ T ∈ univ with hits (neighborhoodFamily G true) T,
        (rankPolynomial (fun s : Finset (Fin t) => s.Nonempty)) ^ (T.card - (isolatedIn G T).card) *
          (rankPolynomial (fun s : Finset (Fin t) => 2 ≤ s.card)) ^ (isolatedIn G T).card := by
  unfold dominationPolynomial
  conv_lhs => unfold rankPolynomial
  have project := total_cliqueBlowUp_projection G positive
  rw [← sum_fiberwise_of_maps_to (g := occupiedFibers)
    (t := univ.filter fun T => hits (neighborhoodFamily G true) T)
    (fun s hs => mem_filter.mpr ⟨mem_univ _, ((project s).mp (mem_filter.mp hs).2).1⟩)]
  apply sum_congr rfl
  intro T hT
  have hdom := (mem_filter.mp hT).2
  have fiber : ((univ : Finset (Finset (Sigma fun _ : V => Fin t))).filter
        (hits (neighborhoodFamily (graphBlowUp G t true) false))).filter
        (fun s => occupiedFibers s = T) =
      univ.filter (fun s => occupiedFibers s = T ∧
        ∀ v ∈ isolatedIn G T, 2 ≤ (selectionFiber s v).card) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, project s]
    constructor
    · rintro ⟨⟨_, all⟩, hs⟩
      exact ⟨hs, hs ▸ all⟩
    · rintro ⟨hs, all⟩
      exact ⟨hs.symm ▸ (show hits (neighborhoodFamily G true) T ∧
        (∀ v ∈ isolatedIn G T, 2 ≤ (selectionFiber s v).card) from ⟨hdom, all⟩), hs⟩
  rw [fiber]
  exact rankPolynomial_cliqueBlowUp_fiber G t T

/-- The isolate factor in the clique formula is the nonempty-subset
polynomial with the singleton terms removed. -/
theorem rankPolynomial_two_add_singletons (t : ℕ) :
    rankPolynomial (fun s : Finset (Fin t) => 2 ≤ s.card) + (t : ℕ[X]) * X =
      rankPolynomial (fun s : Finset (Fin t) => s.Nonempty) := by
  let selections := (univ : Finset (Finset (Fin t))).filter Finset.Nonempty
  have split := sum_filter_add_sum_filter_not (s := selections)
    (fun s => 2 ≤ s.card) (fun s => (X : ℕ[X])^s.card)
  have larger : selections.filter (fun s => 2 ≤ s.card) =
      univ.filter (fun s : Finset (Fin t) => 2 ≤ s.card) := by
    ext s
    simp only [selections, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun h => card_pos.mp (by omega)
  have singletons : selections.filter (fun s => ¬ 2 ≤ s.card) =
      (univ : Finset (Fin t)).powersetCard 1 := by
    ext s
    simp only [selections, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ,
      ← card_pos]
    omega
  rw [larger, singletons] at split
  have singletonSum :
      ∑ s ∈ (univ : Finset (Fin t)).powersetCard 1, (X : ℕ[X])^s.card =
        (t : ℕ[X]) * X := by
    calc
      _ = ∑ _s ∈ (univ : Finset (Fin t)).powersetCard 1, (X : ℕ[X]) := by
        exact sum_congr rfl (fun s hs => by simp [(mem_powersetCard.mp hs).2])
      _ = _ := by simp [sum_const, card_powersetCard, nsmul_eq_mul]
  rwa [singletonSum] at split

/-- An independent blow-up multiplies every vertex degree by the fiber size. -/
theorem card_independentBlowUp_neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (x : Sigma fun _ : V => Fin t) :
    (univ.filter ((graphBlowUp G t false).Adj x)).card =
      (univ.filter (G.Adj x.1)).card * t := by
  have eq : (univ.filter ((graphBlowUp G t false).Adj x)) =
      (univ.filter (G.Adj x.1)).sigma (fun _ => univ) := by
    ext ⟨v, a⟩
    simp [graphBlowUp]
  rw [eq, card_sigma]
  simp

theorem independentBlowUp_minDegree (G : SimpleGraph V) [DecidableRel G.Adj] {t d : ℕ}
    (positive : 0 < t) (h : HasMinimumDegree G d) :
    HasMinimumDegree (graphBlowUp G t false) (d * t) := by
  constructor
  · intro x
    unfold degreeCount
    rw [card_independentBlowUp_neighbors]
    exact Nat.mul_le_mul_right t (h.1 x.1)
  · obtain ⟨v, hv⟩ := h.2
    refine ⟨⟨v, 0, positive⟩, ?_⟩
    change (univ.filter ((graphBlowUp G t false).Adj ⟨v, 0, positive⟩)).card = _
    rw [card_independentBlowUp_neighbors]
    exact congrArg (· * t) hv

/-- The extra neighbors in a clique blow-up are exactly the other members
of the same fiber. -/
theorem card_cliqueBlowUp_neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (x : Sigma fun _ : V => Fin t) :
    degreeCount (graphBlowUp G t true) x = degreeCount G x.1 * t + (t - 1) := by
  let embed : Fin t ↪ Sigma fun _ : V => Fin t :=
    ⟨fun a => ⟨x.1, a⟩, fun _ _ h => congrArg Sigma.snd h⟩
  let across := univ.filter ((graphBlowUp G t false).Adj x)
  let within := (univ.erase x.2).map embed
  have disj : Disjoint across within := by
    apply disjoint_left.mpr
    intro w hw hz
    obtain ⟨a, _, rfl⟩ := mem_map.mp hz
    exact G.irrefl ((mem_filter.mp hw).2.elim id (by simp))
  have eq : (univ.filter ((graphBlowUp G t true).Adj x)) = across ∪ within := by
    rcases x with ⟨v, a⟩
    ext ⟨w, b⟩
    simp only [across, within, embed, mem_filter, mem_univ, true_and, mem_union, mem_map, mem_erase]
    change (G.Adj v w ∨ (true = true ∧ v = w ∧ (⟨v, a⟩ : Sigma fun _ : V => Fin t) ≠ ⟨w, b⟩)) ↔
      (G.Adj v w ∨ (false = true ∧ v = w ∧ (⟨v, a⟩ : Sigma fun _ : V => Fin t) ≠ ⟨w, b⟩)) ∨
        ∃ i, (i ≠ a ∧ True) ∧ (⟨v, i⟩ : Sigma fun _ : V => Fin t) = ⟨w, b⟩
    by_cases h : v = w
    · subst w
      simp [ne_comm]
    · simp [h, show ∀ i, (⟨v, i⟩ : Sigma fun _ : V => Fin t) ≠ ⟨w, b⟩ from
        fun i e => h (congrArg Sigma.fst e)]
  unfold degreeCount
  rw [eq, card_union_of_disjoint disj, card_independentBlowUp_neighbors G t]
  simp [within]

/-- The minimum degree of the clique blow-up is attained in a fiber over
a vertex of minimum degree. -/
theorem cliqueBlowUp_minDegree (G : SimpleGraph V) [DecidableRel G.Adj] {t d : ℕ}
    (positive : 0 < t) (h : HasMinimumDegree G d) :
    HasMinimumDegree (graphBlowUp G t true) (d * t + (t - 1)) := by
  constructor
  · intro x
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right t (h.1 x.1)) _).trans_eq
      (card_cliqueBlowUp_neighbors G t x).symm
  · obtain ⟨v, hv⟩ := h.2
    refine ⟨⟨v, 0, positive⟩, ?_⟩
    rw [card_cliqueBlowUp_neighbors, hv]

end DominationUnimodality
