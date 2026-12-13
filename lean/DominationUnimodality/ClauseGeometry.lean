module

public import DominationUnimodality.ClauseGraphs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The degree and connectivity guarantees of the two graph realizations. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {V C A P : Type*}
variable [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

/-- The degree of a vertex in a finite graph, counted by its open neighborhood. -/
def degreeCount {T : Type*} [Fintype T] (G : SimpleGraph T) [DecidableRel G.Adj] (v : T) : ℕ :=
  (univ.filter (G.Adj v)).card

/-- A degree lower bound achieved by at least one vertex. -/
def HasMinimumDegree {T : Type*} [Fintype T] (G : SimpleGraph T) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  (∀ v, d ≤ degreeCount G v) ∧ ∃ v, degreeCount G v = d

omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] in
theorem splitClauseGraph_connected (neighborhood : C → Finset V)
    (present : Nonempty V) (notEmpty : ∀ c, (neighborhood c).Nonempty) :
    (splitClauseGraph neighborhood).Connected := by
  classical
  obtain ⟨hub⟩ := present
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl hub, ?_⟩
  have clique (v : V) : (splitClauseGraph neighborhood).Reachable (Sum.inl hub) (Sum.inl v) := by
    by_cases eq : hub = v
    · rw [eq]
    · exact (show (splitClauseGraph neighborhood).Adj (Sum.inl hub) (Sum.inl v) from eq).reachable
  rintro (v | c)
  · exact clique v
  · obtain ⟨v, hv⟩ := notEmpty c
    exact (clique v).trans
      (show (splitClauseGraph neighborhood).Adj (Sum.inl v) (Sum.inr c) from hv).reachable

omit [DecidableEq C] in
theorem splitClauseGraph_clause_degree (neighborhood : C → Finset V) (c : C) :
    degreeCount (splitClauseGraph neighborhood) (Sum.inr c) = (neighborhood c).card := by
  unfold degreeCount
  have eq : (univ.filter ((splitClauseGraph neighborhood).Adj (Sum.inr c))) =
      (neighborhood c).map Function.Embedding.inl := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    cases x <;> simp [splitClauseGraph]
  rw [eq, card_map]

theorem splitClauseGraph_variable_degree_ge (neighborhood : C → Finset V) (v : V) :
    Fintype.card V - 1 ≤ degreeCount (splitClauseGraph neighborhood) (Sum.inl v) := by
  unfold degreeCount
  have sub : (univ.erase v).map (Function.Embedding.inl : V ↪ V ⊕ C) ⊆
      univ.filter ((splitClauseGraph neighborhood).Adj (Sum.inl v)) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hw
    exact mem_filter.mpr ⟨mem_univ _, Ne.symm (mem_erase.mp hu).1⟩
  simpa [card_map, card_erase_of_mem (mem_univ v)] using card_le_card sub

/-- Each clause has degree d and the variable clique supplies the lower
bound on every other vertex degree. -/
theorem splitClauseGraph_minDegree [Nonempty C] (neighborhood : C → Finset V) (d : ℕ)
    (arity : ∀ c, (neighborhood c).card = d) (clique : d + 1 ≤ Fintype.card V) :
    HasMinimumDegree (splitClauseGraph neighborhood) d := by
  constructor
  · rintro (v | c)
    · exact (show d ≤ Fintype.card V - 1 by omega).trans
        (splitClauseGraph_variable_degree_ge neighborhood v)
    · rw [splitClauseGraph_clause_degree, arity]
  · obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨Sum.inr c, (splitClauseGraph_clause_degree neighborhood c).trans (arity c)⟩

variable [Fintype A] [Fintype P] [DecidableEq A] [DecidableEq P]

omit [Fintype V] [Fintype C] [Fintype A] [Fintype P]
  [DecidableEq V] [DecidableEq C] [DecidableEq A] [DecidableEq P] in
theorem anchoredClauseGraph_connected (neighborhood : C → Finset V)
    (anchor : Nonempty A) (dummy : Nonempty P) (notEmpty : ∀ c, (neighborhood c).Nonempty) :
    (anchoredClauseGraph (P := P) (A := A) neighborhood).Connected := by
  classical
  obtain ⟨a⟩ := anchor
  obtain ⟨p⟩ := dummy
  let G := anchoredClauseGraph (P := P) (A := A) neighborhood
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inr (Sum.inr a), ?_⟩
  have left (l : V ⊕ P) : G.Reachable (Sum.inr (Sum.inr a)) (Sum.inl l) :=
    (show G.Adj (Sum.inr (Sum.inr a)) (Sum.inl l) from by cases l <;> trivial).reachable
  intro x
  rcases x with (l | ⟨c | a'⟩)
  · exact left l
  · obtain ⟨v, hv⟩ := notEmpty c
    exact (left (Sum.inl v)).trans
      (show G.Adj (Sum.inl (Sum.inl v)) (Sum.inr (Sum.inl c)) from hv).reachable
  · exact (left (Sum.inr p)).trans
      (show G.Adj (Sum.inl (Sum.inr p)) (Sum.inr (Sum.inr a')) from trivial).reachable

omit [DecidableEq C] [DecidableEq A] [DecidableEq P] in
theorem anchoredClauseGraph_clause_degree (neighborhood : C → Finset V) (c : C) :
    degreeCount (anchoredClauseGraph (P := P) (A := A) neighborhood) (Sum.inr (Sum.inl c)) =
      (neighborhood c).card := by
  unfold degreeCount
  let e : V ↪ (V ⊕ P) ⊕ (C ⊕ A) :=
    Function.Embedding.inl.trans Function.Embedding.inl
  have eq : (univ.filter
      ((anchoredClauseGraph (P := P) (A := A) neighborhood).Adj (Sum.inr (Sum.inl c)))) =
      (neighborhood c).map e := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    rcases x with (⟨v | p⟩ | ⟨d | a⟩) <;>
      simp [e, incidenceGraph, anchoredClauseGraph, anchoredEdge, mem_map]
  rw [eq, card_map]

omit [DecidableEq C] [DecidableEq A] [DecidableEq P] in
/-- Anchors give every vertex of the left part at least d neighbors, and every
anchor sees the full left part. Each clause has exactly d neighbors. -/
theorem anchoredClauseGraph_minDegree [Nonempty C] (neighborhood : C → Finset V) (d : ℕ)
    (arity : ∀ c, (neighborhood c).card = d) (anchors : Fintype.card A = d)
    (partSize : d ≤ Fintype.card (V ⊕ P)) :
    HasMinimumDegree (anchoredClauseGraph (P := P) (A := A) neighborhood) d := by
  let G := anchoredClauseGraph (P := P) (A := A) neighborhood
  constructor
  · intro x
    rcases x with (l | ⟨c | a⟩)
    · let e : A ↪ (V ⊕ P) ⊕ (C ⊕ A) := Function.Embedding.inr.trans Function.Embedding.inr
      have sub : (univ.map e) ⊆ univ.filter (G.Adj (Sum.inl l)) := by
        intro w hw
        obtain ⟨a, _, rfl⟩ := mem_map.mp hw
        exact mem_filter.mpr ⟨mem_univ _, by cases l <;> trivial⟩
      simpa [degreeCount, anchors] using card_le_card sub
    · rw [anchoredClauseGraph_clause_degree, arity]
    · have sub : (univ.map Function.Embedding.inl) ⊆ univ.filter (G.Adj (Sum.inr (Sum.inr a))) := by
        intro w hw
        obtain ⟨l, _, rfl⟩ := mem_map.mp hw
        exact mem_filter.mpr ⟨mem_univ _, by cases l <;> trivial⟩
      exact partSize.trans (by simpa [degreeCount] using card_le_card sub)
  · obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨Sum.inr (Sum.inl c), (anchoredClauseGraph_clause_degree neighborhood c).trans (arity c)⟩

end DominationUnimodality
