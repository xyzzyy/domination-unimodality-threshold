module

public import DominationUnimodality.GridCheck
public import DominationUnimodality.GraphClasses

/-! A complete finite certificate includes the graph geometry as well as
the strict coefficient inequalities at the three published ranks. -/

@[expose] public section

namespace DominationUnimodality.GridBall.Family

set_option synthInstance.maxSize 1024

def order (f : Family) : ℕ :=
  2*f.m*f.p*f.q + f.m*(f.p+f.b*f.q) + if f.bipartite then f.b+2 else 0

def Geometry (f : Family) (n d : ℕ) : Prop :=
  if f.bipartite then
    let G := cyclicBipartiteGraph f.m f.p f.q f.b
    G.IsBipartite ∧ G.Connected ∧ HasMinimumDegree G d ∧
      Fintype.card ((CyclicVariable f.m f.p f.q f.b ⊕ Fin 1) ⊕
        (CyclicClause f.m f.p f.q ⊕ Fin (f.b+1))) = n
  else
    let G := cyclicSplitGraph f.m f.p f.q f.b
    IsSplitGraph G ∧ G.Connected ∧ HasMinimumDegree G d ∧
      Fintype.card (CyclicVariable f.m f.p f.q f.b ⊕ CyclicClause f.m f.p f.q) = n

structure Certificate (f : Family) (n d i j k : ℕ) : Prop where
  geometry : f.Geometry n d
  ranks : i < j ∧ j < k ∧ k ≤ n
  valley : f.target.coeff j < min (f.target.coeff i) (f.target.coeff k)
  nonunimodal : ¬ UnimodalThrough f.target.coeff n

theorem geometry (f : Family) (hm : 2 ≤ f.m) (hp : 0 < f.p) (hq : 0 < f.q) :
    f.Geometry f.order (f.b+1) := by
  unfold Geometry order
  split <;> rename_i hb <;> simp only [hb, ite_true]
  · exact ⟨cyclicBipartiteGraph_isBipartite _ _ _ _, cyclicBipartite_connected _ _ _ _,
      cyclicBipartite_minDegree hm hp hq, (cyclicBipartite_order _ _ _ _).trans (by omega)⟩
  · exact ⟨cyclicSplitGraph_isSplit _ _ _ _, cyclicSplit_connected (by omega) hp,
      cyclicSplit_minDegree hm hp hq, cyclicSplit_order _ _ _ _⟩

theorem certify (f : Family) (r : Request) (n d : ℕ)
    (sizes : 2 ≤ f.m ∧ 0 < f.p ∧ 0 < f.q ∧ f.order = n ∧ f.b+1 = d)
    (ranks : r.i < r.j ∧ r.j < r.k ∧ r.k ≤ n)
    (grid : 2*(r.t+1) ≤ r.N ∧ 0 < r.T) (positive : 0 < f.margin r) :
    f.Certificate n d r.i r.j r.k := by
  obtain ⟨hm, hp, hq, rfl, rfl⟩ := sizes
  have h := f.strictValley r hm hp hq grid.1 grid.2 positive
  exact ⟨f.geometry hm hp hq, ranks, h,
    not_unimodalThrough_of_strictValley ranks.1 ranks.2.1 ranks.2.2 h⟩

end DominationUnimodality.GridBall.Family
