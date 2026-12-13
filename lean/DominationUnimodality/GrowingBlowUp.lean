module

public import DominationUnimodality.UnpaddedWitness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Unpadded witnesses of order Θ(4^d/d²) and independent blow-ups
with multiplicity t, order Θ(4^(3t)) and minimum degree 3t. -/

@[expose] public section

namespace DominationUnimodality
open Unpadded
set_option synthInstance.maxSize 2048

theorem exists_unpadded_total {d : ℕ} (hd : 42 ≤ d) :
    ∀ bip : Bool, ∃ n, K * 4^d ≤ n*d^2 ∧ n*d^2 ≤ 2*K^2 * 4^d ∧
      ClassWitness false bip n d := by
  obtain ⟨q,r,E,a,b,ns,nb,_,_,_,_,_,hs,hb,s,bp⟩ :=
    exists_witnesses hd (show 0 < 1 by decide)
  rintro (_ | _)
  · simp only [SizeBounds, one_pow, mul_one] at hs
    exact ⟨ns,hs.1,hs.2,_,_,_,_,_,splitClauseGraph_isSplit _,s⟩
  · simp only [SizeBounds, one_pow, mul_one] at hb
    exact ⟨nb,hb.1,hb.2,_,_,_,_,_,incidenceGraph_isBipartite _,bp⟩

namespace ExpanderBlowUp

theorem exists_growing {t : ℕ} (ht : 14 ≤ t) :
    let m := blocks (3*t) t
    ∃ (q : ℕ) (r : Fin m → ℕ) (E : Finset (Fin m × Fin m)) (n : ℕ),
      (graph E q r 1).IsBipartite ∧ (graph E q r 1).Connected ∧
      HasMinimumDegree (graph E q r 1) 3 ∧
      K * 4^(3*t) ≤ 9*n ∧ 9*n ≤ 2*K^2*4^(3*t) ∧
      (graphBlowUp (graph E q r 1) t false).IsBipartite ∧
      TotalCounterexample (graphBlowUp (graph E q r 1) t false) n (3*t) := by
  obtain ⟨q,r,E,a,b,_,n,hq,hr,diag,ha,hb,_,bounds,_,large⟩ :=
    exists_witnesses (d:=3*t) (t:=t) (by omega) (by omega)
  have ea : a = t := by omega
  have eb : b = 2*t := by omega
  clear ha hb
  subst a b
  change TotalCounterexample (graph E q r t) n (3*t) at large
  have hm : 2 ≤ blocks (3*t) t := le_trans (by decide) (blocks_large _ _)
  have size := expanderVariables_large (a:=1) (b:=2) hm hq hr (by decide)
  let cls := expanderClauses_nonempty E (by omega) hq hr (t:=1) (by decide) diag
  have base : (graph E q r 1).Connected ∧ HasMinimumDegree (graph E q r 1) 3 :=
    paddedExpanderBipartite_geometry (a:=1) (b:=2) (q:=q) (E:=E) (r:=r) (t:=1)
      0 (by decide) (by omega)
  let iso : SimpleGraph.Iso (graphBlowUp (graph E q r 1) t false) (graph E q r t) :=
    ⟨vertexEquiv, fun {x y} => (adjacency x y).symm⟩
  have pos : 0 < t := by omega
  refine ⟨q,r,E,n,incidenceGraph_isBipartite _,base.1,base.2,?_,?_,
    SimpleGraph.Colorable.of_hom iso.toHom (incidenceGraph_isBipartite _),
    (Fintype.card_congr vertexEquiv).trans large.order,
    independentBlowUp_minDegree _ pos base.2, iso.connected_iff.mpr large.connected, ?_⟩
  · apply Nat.le_of_mul_le_mul_right (c:=t^2) _ (by positivity)
    convert bounds.1 using 1 <;> ring
  · apply Nat.le_of_mul_le_mul_right (c:=t^2) _ (by positivity)
    convert bounds.2 using 1 <;> ring
  · rw [polynomial]
    exact large.nonunimodal

end ExpanderBlowUp
end DominationUnimodality
