module

public import DominationUnimodality.ClauseGeometry
public import DominationUnimodality.BlockPhases
public import Mathlib.Data.Sigma.Basic

/-! The concrete padded graphs for the asymptotic lower bounds. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {m a b q t : ℕ}

abbrev ExpanderVariables (m a b q : ℕ) (r : Fin m → ℕ) :=
  (Fin m × Fin q × Fin a) ⊕ (Σ j : Fin m, Fin (r j) × Fin b)

abbrev ExpanderClauses (E : Finset (Fin m × Fin m)) (q : ℕ) (r : Fin m → ℕ) (t : ℕ) :=
  Σ e : E, Fin q × Fin (r e.1.2) × Fin t

def leftBundleVertex (r : Fin m → ℕ) (i : Fin m) (u : Fin q) :
    Fin a ↪ ExpanderVariables m a b q r where
  toFun x := .inl (i, u, x)
  inj' _ _ h := congrArg (fun v : Fin m × Fin q × Fin a => v.2.2) (Sum.inl.inj h)

def rightExpanderBundleVertex (r : Fin m → ℕ) (j : Fin m) (u : Fin (r j)) :
    Fin b ↪ ExpanderVariables m a b q r where
  toFun x := .inr ⟨j, (u, x)⟩
  inj' _ _ h := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)

/-- The two fibers are disjoint and every copy of this clause uses both. -/
def expanderNeighborhood {E : Finset (Fin m × Fin m)} {r : Fin m → ℕ}
    (c : ExpanderClauses E q r t) : Finset (ExpanderVariables m a b q r) :=
  (univ.map (leftBundleVertex r c.1.1.1 c.2.1)).disjUnion
    (univ.map (rightExpanderBundleVertex r c.1.1.2 c.2.2.1)) (by
      apply disjoint_left.mpr
      intro v hl hr
      obtain ⟨x, _, hx⟩ := mem_map.mp hl
      obtain ⟨y, _, hy⟩ := mem_map.mp hr
      have h := hx.trans hy.symm
      change Sum.inl (c.1.1.1, c.2.1, x) =
        Sum.inr (⟨c.1.1.2, (c.2.2.1, y)⟩ : Σ j : Fin m, Fin (r j) × Fin b) at h
      cases h)

theorem expanderNeighborhood_card {E : Finset (Fin m × Fin m)} {r : Fin m → ℕ}
    (c : ExpanderClauses E q r t) :
    (expanderNeighborhood (a := a) (b := b) c).card = a + b := by
  rw [expanderNeighborhood, card_disjUnion, card_map, card_map]
  simp

/-- The exact number of clause vertices, with t identical copies per bundle pair. -/
theorem expanderClauses_card (E : Finset (Fin m × Fin m)) (r : Fin m → ℕ) :
    Fintype.card (ExpanderClauses E q r t) = ∑ e ∈ E, q * r e.2 * t := by
  change Fintype.card (Σ e : E, Fin q × Fin (r e.1.2) × Fin t) = _
  rw [Fintype.card_sigma, ← sum_attach E]
  simp [Fintype.card_prod, Nat.mul_assoc]

/-- The exact number of variable vertices in the two block families. -/
theorem expanderVariables_card (r : Fin m → ℕ) :
    Fintype.card (ExpanderVariables m a b q r) = m * q * a + ∑ j, r j * b := by
  simp [ExpanderVariables, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Nat.mul_assoc]

section Status

variable {r : Fin m → ℕ}

/-- A left block is bad when some bundle contains no selected vertex. -/
def leftBadBlocks (s : Finset (ExpanderVariables m a b q r)) : Finset (Fin m) :=
  univ.filter fun i => ∃ u : Fin q, ∀ x : Fin a, leftBundleVertex r i u x ∉ s

/-- A right block is bad when some bundle contains no selected vertex. -/
def rightBadBlocks (s : Finset (ExpanderVariables m a b q r)) : Finset (Fin m) :=
  univ.filter fun j => ∃ u : Fin (r j), ∀ x : Fin b, rightExpanderBundleVertex r j u x ∉ s

theorem hits_expanderNeighborhood_iff {E : Finset (Fin m × Fin m)}
    (s : Finset (ExpanderVariables m a b q r)) (c : ExpanderClauses E q r t) :
    (∃ v ∈ s, v ∈ expanderNeighborhood c) ↔
      (∃ x, leftBundleVertex r c.1.1.1 c.2.1 x ∈ s) ∨
      (∃ y, rightExpanderBundleVertex r c.1.1.2 c.2.2.1 y ∈ s) := by
  simp only [expanderNeighborhood, mem_disjUnion, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩
    · exact Or.inl ⟨x, hv⟩
    · exact Or.inr ⟨y, hv⟩
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · exact ⟨_, hx, Or.inl ⟨x, rfl⟩⟩
    · exact ⟨_, hy, Or.inr ⟨y, rfl⟩⟩

/-- The valid choices in the concrete expander construction are exactly
the choices whose bad blocks are independent. -/
theorem satisfies_expanderClauses_iff {E : Finset (Fin m × Fin m)} (copies : 0 < t)
    (s : Finset (ExpanderVariables m a b q r)) :
    satisfiesClauses (expanderNeighborhood (E := E) (t := t)) s ↔
      independentStatus E (leftBadBlocks s) (rightBadBlocks s) := by
  constructor
  · intro hit i hi j hj edge
    obtain ⟨u, hu⟩ := (mem_filter.mp hi).2
    obtain ⟨v, hv⟩ := (mem_filter.mp hj).2
    let c : ExpanderClauses E q r t := ⟨⟨(i,j), edge⟩, (u, v, ⟨0, copies⟩)⟩
    obtain ⟨x, hx⟩ | ⟨y, hy⟩ := (hits_expanderNeighborhood_iff s c).mp (hit c)
    · exact hu x hx
    · exact hv y hy
  · intro independent c
    apply (hits_expanderNeighborhood_iff s c).mpr
    by_contra! missed
    apply independent c.1.1.1 (mem_filter.mpr ⟨mem_univ _, ⟨c.2.1, missed.1⟩⟩)
      c.1.1.2 (mem_filter.mpr ⟨mem_univ _, ⟨c.2.2.1, missed.2⟩⟩) c.1.2

/-- Two edges of the diagonal matching give disjoint clause neighborhoods. -/
theorem expanderClauses_two_disjoint {E : Finset (Fin m × Fin m)} (blocks : 2 ≤ m)
    (leftBundles : 0 < q) (rightBundles : ∀ j, 0 < r j) (copies : 0 < t)
    (diagonal : ∀ i : Fin m, (i,i) ∈ E) :
    ∃ c d : ExpanderClauses E q r t,
      Disjoint (expanderNeighborhood (a := a) (b := b) c) (expanderNeighborhood d) := by
  let one (i : Fin m) : ExpanderClauses E q r t :=
    ⟨⟨(i,i), diagonal i⟩, (⟨0, leftBundles⟩, ⟨0, rightBundles i⟩, ⟨0, copies⟩)⟩
  let index : ExpanderVariables m a b q r → Fin m
    | .inl v => v.1
    | .inr v => v.1
  have label (i : Fin m) (v) (h : v ∈ expanderNeighborhood (one i)) : index v = i := by
    obtain hl | hr := mem_disjUnion.mp h
    · obtain ⟨_, _, rfl⟩ := mem_map.mp hl
      rfl
    · obtain ⟨_, _, rfl⟩ := mem_map.mp hr
      rfl
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  refine ⟨one i, one j, disjoint_left.mpr (fun v hi hj => ?_)⟩
  have eq := congrArg Fin.val ((label i v hi).symm.trans (label j v hj))
  simp [i, j] at eq

end Status

def paddedExpanderNeighborhood {E : Finset (Fin m × Fin m)} {r : Fin m → ℕ} (extra : ℕ)
    (c : ExpanderClauses E q r t) : Finset (ExpanderVariables m a b q r ⊕ Fin extra) :=
  (expanderNeighborhood c).map Function.Embedding.inl

/-- The split realization puts padding into the clique, with no clause edges. -/
def paddedExpanderSplit {E : Finset (Fin m × Fin m)} {r : Fin m → ℕ} (extra : ℕ) :
    SimpleGraph ((ExpanderVariables m a b q r ⊕ Fin extra) ⊕ ExpanderClauses E q r t) :=
  splitClauseGraph (paddedExpanderNeighborhood extra)

/-- The bipartite realization uses a+b anchors and a nonempty part of dummy vertices. -/
def paddedExpanderBipartite {E : Finset (Fin m × Fin m)} {r : Fin m → ℕ} (extra : ℕ) :
    SimpleGraph ((ExpanderVariables m a b q r ⊕ Fin (extra+1)) ⊕
      (ExpanderClauses E q r t ⊕ Fin (a+b))) :=
  anchoredClauseGraph expanderNeighborhood

instance {E : Finset (Fin m × Fin m)} {r : Fin m → ℕ} (extra : ℕ) :
    DecidableRel (paddedExpanderSplit (a:=a) (b:=b) (q:=q) (t:=t) (E:=E) (r:=r) extra).Adj :=
  @instDecidableRelSumAdjSplitClauseGraphOfDecidableEq
    (ExpanderVariables m a b q r ⊕ Fin extra) (ExpanderClauses E q r t) inferInstance
      (paddedExpanderNeighborhood extra)

instance {E : Finset (Fin m × Fin m)} {r : Fin m → ℕ} (extra : ℕ) :
    DecidableRel (paddedExpanderBipartite (a:=a) (b:=b) (q:=q) (t:=t) (E:=E) (r:=r) extra).Adj :=
  inferInstanceAs (DecidableRel (anchoredClauseGraph (P := Fin (extra+1)) (A := Fin (a+b))
    (expanderNeighborhood (a:=a) (b:=b) (E:=E) (r:=r) (q:=q) (t:=t))).Adj)

section Geometry

variable {E : Finset (Fin m × Fin m)} {r : Fin m → ℕ}

theorem paddedExpanderSplit_geometry [Nonempty (ExpanderClauses E q r t)]
    (extra : ℕ) (degreePositive : 0 < a+b)
    (enough : a+b+1 ≤ Fintype.card (ExpanderVariables m a b q r) + extra) :
    let G := paddedExpanderSplit (a:=a) (b:=b) (q:=q) (t:=t) (E:=E) (r:=r) extra
    G.Connected ∧ HasMinimumDegree G (a+b) := by
  let neighborhood := paddedExpanderNeighborhood (a:=a) (b:=b) (q:=q) (t:=t) (E:=E) (r:=r) extra
  have card (c) : (neighborhood c).card = a+b := by
    simp [neighborhood, paddedExpanderNeighborhood, expanderNeighborhood_card]
  have part : a+b+1 ≤ Fintype.card (ExpanderVariables m a b q r ⊕ Fin extra) := by simpa using enough
  have verts : Nonempty (ExpanderVariables m a b q r ⊕ Fin extra) :=
    Fintype.card_pos_iff.mp (by omega)
  exact ⟨splitClauseGraph_connected neighborhood verts
    (fun c => card_pos.mp (card c ▸ degreePositive)),
    splitClauseGraph_minDegree neighborhood _ card part⟩

theorem paddedExpanderBipartite_geometry [Nonempty (ExpanderClauses E q r t)]
    (extra : ℕ) (degreePositive : 0 < a+b)
    (enough : a+b ≤ Fintype.card (ExpanderVariables m a b q r) + (extra+1)) :
    let G := paddedExpanderBipartite (a:=a) (b:=b) (q:=q) (t:=t) (E:=E) (r:=r) extra
    G.Connected ∧ HasMinimumDegree G (a+b) := by
  have anchor : Nonempty (Fin (a+b)) := ⟨⟨0, degreePositive⟩⟩
  have dummy : Nonempty (Fin (extra+1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  have card (c : ExpanderClauses E q r t) :
      (expanderNeighborhood (a := a) (b := b) c).card = a+b := expanderNeighborhood_card c
  exact ⟨anchoredClauseGraph_connected expanderNeighborhood anchor dummy
    (fun c => card_pos.mp (card c ▸ degreePositive)),
    anchoredClauseGraph_minDegree expanderNeighborhood _ card (Fintype.card_fin _) (by simpa using enough)⟩

end Geometry

section TotalPolynomials

variable {E : Finset (Fin m × Fin m)} {r : Fin m → ℕ}
set_option synthInstance.maxSize 512

theorem satisfies_paddedExpanderClauses_iff (extra : ℕ)
    (s : Finset (ExpanderVariables m a b q r ⊕ Fin extra)) :
    satisfiesClauses (paddedExpanderNeighborhood (E:=E) (t:=t) extra) s ↔
      satisfiesClauses (expanderNeighborhood (E:=E) (t:=t)) s.toLeft := by
  unfold satisfiesClauses
  apply forall_congr'
  intro c
  constructor
  · rintro ⟨v, hs, hv⟩
    obtain ⟨v, hc, rfl⟩ := mem_map.mp hv
    exact ⟨v, mem_toLeft.mpr hs, hc⟩
  · rintro ⟨v, hs, hc⟩
    exact ⟨Sum.inl v, mem_toLeft.mp hs, mem_map.mpr ⟨v, hc, rfl⟩⟩

/-- The free clique padding and the free clause choices supply one
binomial factor in the total-domination polynomial. -/
theorem totalDominationPolynomial_paddedExpanderSplit (extra : ℕ)
    (disjointClauses : ∃ c d : ExpanderClauses E q r t,
      Disjoint (expanderNeighborhood (a:=a) (b:=b) c) (expanderNeighborhood d)) :
    dominationPolynomial (paddedExpanderSplit (a:=a) (b:=b) (q:=q) (t:=t) (E:=E) (r:=r) extra) false =
      rankPolynomial (satisfiesClauses (expanderNeighborhood (t:=t) (E:=E) (a:=a) (b:=b) (q:=q) (r:=r))) *
        (1+X)^(extra + Fintype.card (ExpanderClauses E q r t)) := by
  obtain ⟨c, d, h⟩ := disjointClauses
  let H := paddedExpanderNeighborhood (a:=a) (b:=b) (q:=q) (t:=t) (E:=E) (r:=r) extra
  have padded : ∃ c d, Disjoint (H c) (H d) := ⟨c, d, (disjoint_map _).mpr h⟩
  change dominationPolynomial (splitClauseGraph H) false = _
  rw [totalDominationPolynomial_splitClauseGraph _ padded, pow_add, ← mul_assoc]
  congr 1
  have free := rankPolynomial_all (α := Fin extra)
  rw [Fintype.card_fin] at free
  rw [← free, ← rankPolynomial_sum_product]
  exact rankPolynomial_congr _ _ (fun s =>
    (satisfies_paddedExpanderClauses_iff (E:=E) (t:=t) extra s).trans (by simp))

/-- The bipartite realization gives the same variable count with free
dummies and clauses and a nonempty anchor selection. -/
theorem totalDominationPolynomial_paddedExpanderBipartite [Nonempty (ExpanderClauses E q r t)]
    (extra : ℕ) :
    dominationPolynomial (paddedExpanderBipartite (a:=a) (b:=b) (q:=q) (t:=t) (E:=E) (r:=r) extra) false =
      (rankPolynomial (satisfiesClauses (expanderNeighborhood (t:=t) (E:=E) (a:=a) (b:=b) (q:=q) (r:=r))) *
        (1+X)^(extra+1)) *
        ((1+X)^Fintype.card (ExpanderClauses E q r t) *
          rankPolynomial (fun s : Finset (Fin (a+b)) => s.Nonempty)) := by
  change dominationPolynomial (anchoredClauseGraph (P:=Fin (extra+1)) (A:=Fin (a+b))
    (expanderNeighborhood (a:=a) (b:=b) (q:=q) (t:=t) (E:=E) (r:=r))) false = _
  rw [totalDominationPolynomial_anchoredClauseGraph, Fintype.card_fin]

end TotalPolynomials

end DominationUnimodality
