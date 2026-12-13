module

public import DominationUnimodality.TotalLowerBound
public import DominationUnimodality.BlowUps
public import Mathlib.Logic.Equiv.Fin.Basic

/-! A simultaneous enlargement of bundles, clauses, anchors and dummies
is an independent blow-up of a degree-three bipartite graph. -/

@[expose] public section

namespace DominationUnimodality.ExpanderBlowUp

open Finset
set_option synthInstance.maxSize 2048

variable {m q t : ℕ} {r : Fin m → ℕ} {E : Finset (Fin m × Fin m)}

abbrev Left (q : ℕ) (r : Fin m → ℕ) (t : ℕ) :=
  ExpanderVariables m t (2*t) q r ⊕ Fin t

abbrev Right (E : Finset (Fin m × Fin m)) (q : ℕ) (r : Fin m → ℕ) (t : ℕ) :=
  ExpanderClauses E q r t ⊕ Fin (t+2*t)

abbrev Vertices (E : Finset (Fin m × Fin m)) (q : ℕ) (r : Fin m → ℕ) (t : ℕ) :=
  Left q r t ⊕ Right E q r t

abbrev graph (E : Finset (Fin m × Fin m)) (q : ℕ) (r : Fin m → ℕ) (t : ℕ) :
    SimpleGraph (Vertices E q r t) :=
  anchoredClauseGraph (P:=Fin t) (A:=Fin (t+2*t)) expanderNeighborhood

def leftEquiv : Left q r 1 × Fin t ≃ Left q r t where
  toFun
    | (.inl (.inl (i,u,_)), k) => .inl (.inl (i,u,k))
    | (.inl (.inr ⟨j,v,x⟩), k) => .inl (.inr ⟨j,v,finProdFinEquiv (x,k)⟩)
    | (.inr _, k) => .inr k
  invFun
    | .inl (.inl (i,u,k)) => (.inl (.inl (i,u,0)), k)
    | .inl (.inr ⟨j,v,x⟩) =>
      (.inl (.inr ⟨j,v,(finProdFinEquiv.symm x).1⟩), (finProdFinEquiv.symm x).2)
    | .inr k => (.inr 0,k)
  left_inv := by
    rintro ⟨(⟨⟨i,u,x⟩ | ⟨j,v,y⟩⟩ | z),k⟩ <;> simp [Fin.eq_zero]
  right_inv := by
    rintro (⟨⟨i,u,k⟩ | ⟨j,v,y⟩⟩ | z)
    · rfl
    · simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    · rfl

def anchorEquiv (t : ℕ) : Fin 3 × Fin t ≃ Fin (t+2*t) :=
  finProdFinEquiv.trans (finCongr (by omega))

def rightEquiv : Right E q r 1 × Fin t ≃ Right E q r t where
  toFun
    | (.inl ⟨e,u,v,_⟩, k) => .inl ⟨e,u,v,k⟩
    | (.inr a, k) => .inr (anchorEquiv t (a,k))
  invFun
    | .inl ⟨e,u,v,k⟩ => (.inl ⟨e,u,v,0⟩,k)
    | .inr a => (.inr ((anchorEquiv t).symm a).1, ((anchorEquiv t).symm a).2)
  left_inv := by rintro ⟨(⟨e,u,v,x⟩ | a), k⟩ <;> simp [Fin.eq_zero]
  right_inv := by rintro (⟨e,u,v,k⟩ | a) <;> simp

def vertexEquiv : (Σ _ : Vertices E q r 1, Fin t) ≃ Vertices E q r t where
  toFun
    | ⟨.inl l,k⟩ => .inl (leftEquiv (l,k))
    | ⟨.inr h,k⟩ => .inr (rightEquiv (h,k))
  invFun
    | .inl l => ⟨.inl (leftEquiv.symm l).1, (leftEquiv.symm l).2⟩
    | .inr h => ⟨.inr (rightEquiv.symm h).1, (rightEquiv.symm h).2⟩
  left_inv := by rintro ⟨(l | h),k⟩ <;> simp
  right_inv := by rintro (l | h) <;> simp

private theorem right_mem {a b copies : ℕ} (j : Fin m) (v : Fin (r j)) (y : Fin b)
    (c : ExpanderClauses E q r copies) :
    Sum.inr (⟨j,v,y⟩ : Σ j, Fin (r j) × Fin b) ∈ expanderNeighborhood (a:=a) c ↔
    (⟨j,v⟩ : Σ j, Fin (r j)) = ⟨c.1.1.2,c.2.2.1⟩ := by
  simp only [expanderNeighborhood, mem_disjUnion, mem_map, mem_univ, true_and,
    leftBundleVertex, rightExpanderBundleVertex, reduceCtorEq, exists_false, false_or]
  constructor
  · rintro ⟨x,h⟩
    exact congrArg (fun z : Σ j, Fin (r j) × Fin b => (⟨z.1,z.2.1⟩ : Σ j, Fin (r j))) (Sum.inr.inj h.symm)
  · intro h
    exact ⟨y, congrArg Sum.inr (congrArg (fun z : Σ j, Fin (r j) => (⟨z.1,z.2,y⟩ : Σ j, Fin (r j) × Fin b)) h.symm)⟩

theorem edge (l : Left q r 1) (h : Right E q r 1) (k j : Fin t) :
    anchoredEdge expanderNeighborhood l h ↔
    anchoredEdge expanderNeighborhood (leftEquiv (l,k)) (rightEquiv (h,j)) := by
  rcases h with ⟨e,u,v,x⟩ | a
  · rcases l with (⟨⟨i,w,z⟩ | ⟨i,w,z⟩⟩ | d)
    · simp only [leftEquiv, rightEquiv, Equiv.coe_fn_mk, anchoredEdge, expanderNeighborhood,
        mem_disjUnion, mem_map, mem_univ, true_and, leftBundleVertex,
        rightExpanderBundleVertex, reduceCtorEq, exists_false, or_false]
      constructor
      · rintro ⟨a, h⟩
        have h' : (e.val.1,u,a) = (i,w,z) := Sum.inl.inj h
        obtain ⟨rfl,h''⟩ := Prod.mk.inj h'
        obtain ⟨rfl,_⟩ := Prod.mk.inj h''
        exact ⟨k,rfl⟩
      · rintro ⟨a, h⟩
        have h' : (e.val.1,u,a) = (i,w,k) := Sum.inl.inj h
        obtain ⟨rfl,h''⟩ := Prod.mk.inj h'
        obtain ⟨rfl,_⟩ := Prod.mk.inj h''
        exact ⟨z,rfl⟩
    · simp only [leftEquiv, rightEquiv, Equiv.coe_fn_mk, anchoredEdge, right_mem]
    · rfl
  · cases l <;> simp [anchoredEdge, leftEquiv, rightEquiv]

theorem adjacency (x y : Σ _ : Vertices E q r 1, Fin t) :
    (graphBlowUp (graph E q r 1) t false).Adj x y ↔
      (graph E q r t).Adj (vertexEquiv x) (vertexEquiv y) := by
  rcases x with ⟨l | h,k⟩
  all_goals rcases y with ⟨l' | h',j⟩
  all_goals simp only [graphBlowUp, Bool.false_eq_true, false_and, or_false]
  · rfl
  · exact edge l h' k j
  · exact edge l' h j k
  · rfl

theorem polynomial (E : Finset (Fin m × Fin m)) (q : ℕ) (r : Fin m → ℕ) (t : ℕ) :
    dominationPolynomial (graphBlowUp (graph E q r 1) t false) false =
      dominationPolynomial (graph E q r t) false :=
  dominationPolynomial_equiv _ _ vertexEquiv adjacency false

end DominationUnimodality.ExpanderBlowUp
