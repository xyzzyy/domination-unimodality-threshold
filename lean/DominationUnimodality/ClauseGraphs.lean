module

public import DominationUnimodality.GraphOperations

/-! Realize constraints on a set of variables as domination conditions in a
split graph or in a bipartite graph with anchors. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {V C A P : Type*}

/-- The left part is a clique. A clause vertex is adjacent to its variables. -/
def splitClauseGraph (neighborhood : C → Finset V) : SimpleGraph (V ⊕ C) where
  Adj
    | .inl v, .inl w => v ≠ w
    | .inl v, .inr c => v ∈ neighborhood c
    | .inr c, .inl v => v ∈ neighborhood c
    | .inr _, .inr _ => False
  symm.symm := by rintro (v | c) (w | d) h <;> first | exact Ne.symm h | exact h
  loopless.irrefl := by rintro (v | c) <;> simp

instance [DecidableEq V] (neighborhood : C → Finset V) :
    DecidableRel (splitClauseGraph neighborhood).Adj := by
  rintro (v | c) (w | d) <;> unfold splitClauseGraph <;> infer_instance

/-- A bipartite graph with arbitrary edges between the two parts. -/
def incidenceGraph {L R : Type*} (edge : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl l, .inr r => edge l r
    | .inr r, .inl l => edge l r
    | _, _ => False
  symm.symm := by rintro (l | r) (l' | r') h <;> exact h
  loopless.irrefl := by rintro (l | r) <;> simp

instance {L R : Type*} (edge : L → R → Prop) [∀ l r, Decidable (edge l r)] :
    DecidableRel (incidenceGraph edge).Adj := by
  rintro (l | r) (l' | r') <;> unfold incidenceGraph <;> infer_instance

/-- On either part of an incidence graph, each vertex must be selected or
have a selected neighbor in the opposite part. -/
theorem ordinary_incidence_iff {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (edge : L → R → Prop) [∀ l r, Decidable (edge l r)]
    (s : Finset (L ⊕ R)) :
    hits (neighborhoodFamily (incidenceGraph edge) true) s ↔
      (∀ l, l ∈ s.toLeft ∨ ∃ r ∈ s.toRight, edge l r) ∧
      (∀ r, r ∈ s.toRight ∨ ∃ l ∈ s.toLeft, edge l r) := by
  rw [hits_neighborhoodFamily_iff]
  simp only [true_and]
  constructor
  · intro h
    constructor
    · intro l
      obtain ⟨w, hw, hwAdj⟩ := h (Sum.inl l)
      cases w with
      | inl l' =>
        have eq : l' = l := by simpa [incidenceGraph] using hwAdj
        exact Or.inl (mem_toLeft.mpr (eq ▸ hw))
      | inr r => exact Or.inr ⟨r, mem_toRight.mpr hw, hwAdj.resolve_right (by simp)⟩
    · intro r
      obtain ⟨w, hw, hwAdj⟩ := h (Sum.inr r)
      cases w with
      | inl l => exact Or.inr ⟨l, mem_toLeft.mpr hw, hwAdj.resolve_right (by simp)⟩
      | inr r' =>
        have eq : r' = r := by simpa [incidenceGraph] using hwAdj
        exact Or.inl (mem_toRight.mpr (eq ▸ hw))
  · rintro ⟨hl, hr⟩ (l | r)
    · obtain selected | ⟨r, hr, e⟩ := hl l
      · exact ⟨Sum.inl l, mem_toLeft.mp selected, Or.inr rfl⟩
      · exact ⟨Sum.inr r, mem_toRight.mp hr, Or.inl e⟩
    · obtain selected | ⟨l, hl, e⟩ := hr r
      · exact ⟨Sum.inr r, mem_toRight.mp selected, Or.inr rfl⟩
      · exact ⟨Sum.inl l, mem_toLeft.mp hl, Or.inl e⟩

/-- Clause vertices see only their variables. Anchor vertices see the whole
opposite part, including dummy vertices. -/
def anchoredEdge (neighborhood : C → Finset V) : (V ⊕ P) → (C ⊕ A) → Prop
  | .inl v, .inl c => v ∈ neighborhood c
  | .inr _, .inl _ => False
  | _, .inr _ => True

instance [DecidableEq V] (neighborhood : C → Finset V) (l : V ⊕ P) (r : C ⊕ A) :
    Decidable (anchoredEdge neighborhood l r) := by
  cases l <;> cases r <;> unfold anchoredEdge <;> infer_instance

/-- The bipartite realization of the clause constraints. -/
def anchoredClauseGraph (neighborhood : C → Finset V) : SimpleGraph ((V ⊕ P) ⊕ (C ⊕ A)) :=
  incidenceGraph (anchoredEdge neighborhood)

instance [DecidableEq V] (neighborhood : C → Finset V) :
    DecidableRel (anchoredClauseGraph (P := P) (A := A) neighborhood).Adj :=
  inferInstanceAs (DecidableRel (incidenceGraph (anchoredEdge neighborhood)).Adj)

/-- Every clause has a selected variable. -/
def satisfiesClauses (neighborhood : C → Finset V) (s : Finset V) : Prop :=
  ∀ c, ∃ v ∈ s, v ∈ neighborhood c

instance [Fintype C] [DecidableEq V] (neighborhood : C → Finset V) :
    DecidablePred (satisfiesClauses neighborhood) :=
  fun s => inferInstanceAs (Decidable (∀ c, ∃ v ∈ s, v ∈ neighborhood c))

variable [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

/-- Two disjoint clauses force any satisfying variable choice to dominate the
clique totally. The selected clauses themselves are free choices. -/
theorem total_splitClause_iff (neighborhood : C → Finset V)
    (disjointClauses : ∃ c d, Disjoint (neighborhood c) (neighborhood d)) (s : Finset (V ⊕ C)) :
    hits (neighborhoodFamily (splitClauseGraph neighborhood) false) s ↔
      satisfiesClauses neighborhood s.toLeft := by
  rw [hits_neighborhoodFamily_iff]
  simp only [Bool.false_eq_true, false_and, or_false]
  constructor
  · intro h c
    obtain ⟨w, chosen, edge⟩ := h (Sum.inr c)
    cases w with
    | inl w => exact ⟨w, mem_toLeft.mpr chosen, edge⟩
    | inr w => exact False.elim edge
  · intro h vertex
    cases vertex with
    | inr c =>
      obtain ⟨w, hw, hwc⟩ := h c
      exact ⟨Sum.inl w, mem_toLeft.mp hw, hwc⟩
    | inl v =>
      obtain ⟨c, d, hd⟩ := disjointClauses
      obtain ⟨w, hw, hwc⟩ := h c
      obtain ⟨u, hu, hud⟩ := h d
      by_cases hv : v = w
      · have diff : v ≠ u := fun eq => disjoint_left.mp hd ((hv.symm.trans eq) ▸ hwc) hud
        exact ⟨Sum.inl u, mem_toLeft.mp hu, diff⟩
      · exact ⟨Sum.inl w, mem_toLeft.mp hw, hv⟩

/-- When every variable belongs to some clause, ordinary domination in the
split graph requires precisely that each clause be hit or selected. -/
theorem ordinary_splitClause_iff (neighborhood : C → Finset V)
    (covered : ∀ v, ∃ c, v ∈ neighborhood c) (s : Finset (V ⊕ C)) :
    hits (neighborhoodFamily (splitClauseGraph neighborhood) true) s ↔
      ∀ c, c ∈ s.toRight ∨ ∃ v ∈ s.toLeft, v ∈ neighborhood c := by
  rw [hits_neighborhoodFamily_iff]
  simp only [true_and]
  constructor
  · intro h c
    obtain ⟨w, chosen, edge⟩ := h (Sum.inr c)
    cases w with
    | inl w => exact Or.inr ⟨w, mem_toLeft.mpr chosen, edge.resolve_right (by simp)⟩
    | inr w =>
      have eq : w = c := by simpa [splitClauseGraph] using edge
      exact Or.inl (mem_toRight.mpr (eq ▸ chosen))
  · intro h vertex
    cases vertex with
    | inr c =>
      obtain here | ⟨v, hv, hv'⟩ := h c
      · exact ⟨Sum.inr c, mem_toRight.mp here, Or.inr rfl⟩
      · exact ⟨Sum.inl v, mem_toLeft.mp hv, Or.inl hv'⟩
    | inl v =>
      by_cases sel : s.toLeft.Nonempty
      · obtain ⟨w, hw⟩ := sel
        by_cases hvw : v = w
        · exact ⟨Sum.inl w, mem_toLeft.mp hw, Or.inr (congrArg Sum.inl hvw.symm)⟩
        · exact ⟨Sum.inl w, mem_toLeft.mp hw, Or.inl hvw⟩
      · obtain ⟨c, hc⟩ := covered v
        have selected : c ∈ s.toRight := (h c).resolve_right (fun ⟨w, hw, _⟩ => sel ⟨w, hw⟩)
        exact ⟨Sum.inr c, mem_toRight.mp selected, Or.inl hc⟩

/-- In the split realization, clause choices contribute a free binomial factor. -/
theorem totalDominationPolynomial_splitClauseGraph (neighborhood : C → Finset V)
    (disjointClauses : ∃ c d, Disjoint (neighborhood c) (neighborhood d)) :
    dominationPolynomial (splitClauseGraph neighborhood) false =
      rankPolynomial (satisfiesClauses neighborhood) * (1 + X) ^ Fintype.card C := by
  unfold dominationPolynomial
  rw [← rankPolynomial_all (α := C), ← rankPolynomial_sum_product]
  exact rankPolynomial_congr _ _ (fun s => (total_splitClause_iff neighborhood disjointClauses s).trans
    (by simp))

variable [Fintype A] [Fintype P] [DecidableEq A] [DecidableEq P]

/-- A total dominating set in the bipartite realization must hit the clauses
with variables and select an anchor. The dummy and clause choices are free. -/
theorem total_anchoredClause_iff [Nonempty C] [Nonempty P] (neighborhood : C → Finset V)
    (s : Finset ((V ⊕ P) ⊕ (C ⊕ A))) :
    hits (neighborhoodFamily (anchoredClauseGraph neighborhood) false) s ↔
      satisfiesClauses neighborhood s.toLeft.toLeft ∧ s.toRight.toRight.Nonempty := by
  rw [hits_neighborhoodFamily_iff]
  simp only [Bool.false_eq_true, false_and, or_false]
  constructor
  · intro h
    constructor
    · intro c
      obtain ⟨w, chosen, edge⟩ := h (Sum.inr (Sum.inl c))
      rcases w with (⟨v | p⟩ | r)
      · exact ⟨v, mem_toLeft.mpr (mem_toLeft.mpr chosen), edge⟩
      · exact False.elim edge
      · exact False.elim edge
    · obtain ⟨p⟩ := ‹Nonempty P›
      obtain ⟨w, chosen, edge⟩ := h (Sum.inl (Sum.inr p))
      rcases w with (l | ⟨c | a⟩)
      · exact False.elim edge
      · exact False.elim edge
      · exact ⟨a, mem_toRight.mpr (mem_toRight.mpr chosen)⟩
  · rintro ⟨clauseHits, anchor, ha⟩ (left | right)
    · exact ⟨Sum.inr (Sum.inr anchor), mem_toRight.mp (mem_toRight.mp ha), by
        cases left <;> trivial⟩
    · cases right with
      | inl c =>
        obtain ⟨v, hv, hvc⟩ := clauseHits c
        exact ⟨Sum.inl (Sum.inl v), mem_toLeft.mp (mem_toLeft.mp hv), hvc⟩
      | inr a =>
        obtain ⟨c⟩ := ‹Nonempty C›
        obtain ⟨v, hv, _⟩ := clauseHits c
        exact ⟨Sum.inl (Sum.inl v), mem_toLeft.mp (mem_toLeft.mp hv), trivial⟩

/-- The bipartite realization factors into the clause constraint polynomial,
the free clause and dummy factors, and a nonempty anchor factor. -/
theorem totalDominationPolynomial_anchoredClauseGraph [Nonempty C] [Nonempty P]
    (neighborhood : C → Finset V) :
    dominationPolynomial (anchoredClauseGraph (P := P) (A := A) neighborhood) false =
      (rankPolynomial (satisfiesClauses neighborhood) * (1 + X)^Fintype.card P) *
        ((1 + X)^Fintype.card C * rankPolynomial (fun S : Finset A => S.Nonempty)) := by
  unfold dominationPolynomial
  rw [← rankPolynomial_all (α := P), ← rankPolynomial_all (α := C)]
  rw [← rankPolynomial_sum_product, ← rankPolynomial_sum_product, ← rankPolynomial_sum_product]
  exact rankPolynomial_congr _ _ (fun s => (total_anchoredClause_iff neighborhood s).trans (by simp))

/-- When a dummy exists, ordinary domination in the bipartite realization
has exactly the two anchor cases. Unhit clauses must be selected in both cases. -/
theorem ordinary_anchoredClause_iff [Nonempty P] (neighborhood : C → Finset V)
    (s : Finset ((V ⊕ P) ⊕ (C ⊕ A))) :
    hits (neighborhoodFamily (anchoredClauseGraph neighborhood) true) s ↔
      (∀ c, c ∈ s.toRight.toLeft ∨ ∃ v ∈ s.toLeft.toLeft, v ∈ neighborhood c) ∧
      ((s.toRight.toRight.Nonempty ∧ (s.toRight.toRight = univ ∨ s.toLeft.Nonempty)) ∨
        (s.toRight.toRight = ∅ ∧ s.toLeft.toRight = univ ∧
          ∀ v, v ∈ s.toLeft.toLeft ∨ ∃ c ∈ s.toRight.toLeft, v ∈ neighborhood c)) := by
  classical
  change hits (neighborhoodFamily (incidenceGraph (anchoredEdge neighborhood)) true) s ↔ _
  rw [ordinary_incidence_iff]
  constructor
  · rintro ⟨left, right⟩
    constructor
    · intro c
      obtain h | ⟨l, chosen, adj⟩ := right (Sum.inl c)
      · exact Or.inl (mem_toLeft.mpr h)
      · cases l with
        | inl v => exact Or.inr ⟨v, mem_toLeft.mpr chosen, adj⟩
        | inr p => exact False.elim adj
    · by_cases anchor : s.toRight.toRight.Nonempty
      · refine Or.inl ⟨anchor, ?_⟩
        by_cases leftNonempty : s.toLeft.Nonempty
        · exact Or.inr leftNonempty
        · apply Or.inl
          apply eq_univ_of_forall
          intro a
          obtain selected | ⟨l, hl, _⟩ := right (Sum.inr a)
          · exact mem_toRight.mpr selected
          · exact False.elim (leftNonempty ⟨l, hl⟩)
      · have empty := not_nonempty_iff_eq_empty.mp anchor
        have noAnchors (a : A) (selected : Sum.inr a ∈ s.toRight) : False :=
          anchor ⟨a, mem_toRight.mpr selected⟩
        refine Or.inr ⟨empty, ?_, ?_⟩
        · apply eq_univ_of_forall
          intro p
          obtain selected | ⟨r, hr, adj⟩ := left (Sum.inr p)
          · exact mem_toRight.mpr selected
          · cases r with
            | inl c => exact False.elim adj
            | inr a => exact False.elim (noAnchors a hr)
        · intro v
          obtain selected | ⟨r, hr, adj⟩ := left (Sum.inl v)
          · exact Or.inl (mem_toLeft.mpr selected)
          · cases r with
            | inl c => exact Or.inr ⟨c, mem_toLeft.mpr hr, adj⟩
            | inr a => exact False.elim (noAnchors a hr)
  · rintro ⟨clause, anchorCase⟩
    constructor
    · intro l
      obtain ⟨⟨a, ha⟩, _⟩ | ⟨_, dummy, varCovered⟩ := anchorCase
      · exact Or.inr ⟨Sum.inr a, mem_toRight.mp ha, by cases l <;> trivial⟩
      · cases l with
        | inl v =>
          obtain selected | ⟨c, hc, adj⟩ := varCovered v
          · exact Or.inl (mem_toLeft.mp selected)
          · exact Or.inr ⟨Sum.inl c, mem_toLeft.mp hc, adj⟩
        | inr p => exact Or.inl (mem_toRight.mp (by rw [dummy]; exact mem_univ _))
    · intro r
      cases r with
      | inl c =>
        obtain selected | ⟨v, hv, adj⟩ := clause c
        · exact Or.inl (mem_toLeft.mp selected)
        · exact Or.inr ⟨Sum.inl v, mem_toLeft.mp hv, adj⟩
      | inr a =>
        obtain ⟨_, all | ⟨l, hl⟩⟩ | ⟨_, dummy, _⟩ := anchorCase
        · exact Or.inl (mem_toRight.mp (by rw [all]; exact mem_univ _))
        · exact Or.inr ⟨l, hl, by cases l <;> trivial⟩
        · obtain ⟨p⟩ := ‹Nonempty P›
          exact Or.inr ⟨Sum.inr p, mem_toRight.mp (by rw [dummy]; exact mem_univ _), trivial⟩

end DominationUnimodality
