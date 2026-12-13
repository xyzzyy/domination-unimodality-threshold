module

public import DominationUnimodality.DegreeThreshold
public import DominationUnimodality.CyclicWitness
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Graph classes for the cyclic and expander constructions. -/

@[expose] public section

namespace DominationUnimodality

set_option synthInstance.maxSize 1024

/-- A split graph has a clique whose complement is independent. -/
def IsSplitGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, G.IsClique S ∧ G.IsIndepSet Sᶜ

theorem splitClauseGraph_isSplit {V C : Type*} (f : C → Finset V) :
    IsSplitGraph (splitClauseGraph f) := by
  refine ⟨Set.range Sum.inl, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ h
    exact fun eq => h (congrArg Sum.inl eq)
  · rintro (v | c) hx (w | d) hy _
    · exact (hx ⟨v, rfl⟩).elim
    · exact (hx ⟨v, rfl⟩).elim
    · exact (hy ⟨w, rfl⟩).elim
    · exact fun h => h

theorem incidenceGraph_isBipartite {L R : Type*} (edge : L → R → Prop) :
    (incidenceGraph edge).IsBipartite := by
  refine ⟨Sum.elim (fun _ => 0) (fun _ => 1), ?_⟩
  rintro (l | r) (l' | r') h
  · exact False.elim h
  · exact zero_ne_one
  · exact one_ne_zero
  · exact False.elim h

theorem cyclicSplitGraph_isSplit (m p q b : ℕ) :
    IsSplitGraph (cyclicSplitGraph m p q b) :=
  splitClauseGraph_isSplit _

theorem cyclicBipartiteGraph_isBipartite (m p q b : ℕ) :
    (cyclicBipartiteGraph m p q b).IsBipartite :=
  incidenceGraph_isBipartite _

variable {m a b q t : ℕ} {E : Finset (Fin m × Fin m)} {r : Fin m → ℕ}

theorem paddedExpanderSplit_isSplit (x : ℕ) :
    IsSplitGraph (paddedExpanderSplit (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (t:=t) x) :=
  splitClauseGraph_isSplit _

theorem paddedExpanderBipartite_isBipartite (y : ℕ) :
    (paddedExpanderBipartite (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (t:=t) y).IsBipartite :=
  incidenceGraph_isBipartite _

/-- A counterexample in a specified graph class, at the exact order and degree. -/
def ClassWitness (closed bipartite : Bool) (n d : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
    (if bipartite then G.IsBipartite else IsSplitGraph G) ∧
    (if closed then OrdinaryCounterexample G n d else TotalCounterexample G n d)

/-- At each sufficiently large order there are connected split and bipartite
counterexamples of the same degree for the chosen polynomial. -/
theorem exists_class_witnesses (closed : Bool) :
    ∃ c : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ d : ℕ,
      1/2 * Real.logb 2 n + Real.logb 2 (Real.logb 2 n) - c < (d : ℝ) ∧
      ClassWitness closed false n d ∧ ClassWitness closed true n d := by
  cases closed
  · obtain ⟨c, N, h⟩ := exists_totalDomination_lower_witnesses
    refine ⟨c, N, fun n hn => ?_⟩
    obtain ⟨d, m, q, r, E, x, y, cut, hs, hb⟩ := h n hn
    exact ⟨d, cut, ⟨_, _, _, _, _, paddedExpanderSplit_isSplit x, hs⟩,
      ⟨_, _, _, _, _, paddedExpanderBipartite_isBipartite y, hb⟩⟩
  · obtain ⟨c, N, h⟩ := exists_ordinaryDomination_lower_witnesses
    refine ⟨c, N, fun n hn => ?_⟩
    obtain ⟨d, m, q, r, E, x, y, cut, hs, hb⟩ := h n hn
    exact ⟨d, cut, ⟨_, _, _, _, _, paddedExpanderSplit_isSplit x, hs⟩,
      ⟨_, _, _, _, _, paddedExpanderBipartite_isBipartite y, hb⟩⟩

end DominationUnimodality
