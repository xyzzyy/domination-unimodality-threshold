module

public import DominationUnimodality.GraphClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Two strict valleys at the sharp minimum-degree scale for all sufficiently
large even orders. The ordinary witnesses provide the base of each prism. -/

@[expose] public section

namespace DominationUnimodality
set_option synthInstance.maxSize 2048

theorem prism_isBipartite_of_coloring {V : Type*} (G : SimpleGraph V)
    (color : V → Bool) (proper : ∀ v w, G.Adj v w → color v ≠ color w) :
    (prismGraph G).IsBipartite := by
  let iso : SimpleGraph.Iso (prismGraph G) (incidenceGraph (fun v w => v = w ∨ G.Adj v w)) :=
    ⟨prismPartEquiv color, fun {x y} => (prismPartEquiv_adj G color proper x y).symm⟩
  exact SimpleGraph.Colorable.of_hom iso.toHom (incidenceGraph_isBipartite _)

private theorem log_double (n : ℕ) (hn : 2 ≤ n) :
    1/2 * Real.logb 2 (↑(2*n : ℕ)) + Real.logb 2 (Real.logb 2 (↑(2*n : ℕ))) ≤
      1/2 * Real.logb 2 n + Real.logb 2 (Real.logb 2 n) + 3/2 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num) h
  rw [Real.logb_self_eq_one (by norm_num)] at h₁
  have h₂ := Real.logb_le_logb_of_le (b:=2) (by norm_num)
    (by linarith : 0 < 1 + Real.logb 2 n)
    (by linarith : 1 + Real.logb 2 n ≤ 2 * Real.logb 2 n)
  rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at h₂
  push_cast
  rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  linarith

/-- The base has order n and degree d. Its connected bipartite prism has
order 2n, degree d+1 and two strict valleys in its total domination polynomial. -/
theorem exists_prism_twoValleys :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (d : ℕ),
      G.IsBipartite ∧ OrdinaryCounterexample G n d ∧
      (prismGraph G).IsBipartite ∧ TotalCounterexample (prismGraph G) (2*n) (d+1) ∧
      TwoValleysThrough (dominationPolynomial (prismGraph G) false).coeff (2*n) ∧
      1/2 * Real.logb 2 (↑(2*n : ℕ)) + Real.logb 2 (Real.logb 2 (↑(2*n : ℕ))) - C <
        (↑(d+1 : ℕ) : ℝ) ∧ d+1 < logarithmicCutoff (2*n) := by
  obtain ⟨C,N,build⟩ := exists_ordinary_and_prism_witnesses
  refine ⟨C+1,max N (2^65536),fun n hn => ?_⟩
  obtain ⟨d,m,q,r,E,x,y,lower,_,base,valleys⟩ := build n ((le_max_left _ _).trans hn)
  have big : 2^65536 ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := (show 2 ≤ (2:ℕ)^65536 by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 65536))).trans big
  have upper : minimumDegreeThreshold false (2*n) ≤ logarithmicCutoff (2*n) := by
    simpa using minimumDegreeThreshold_upper false (2*n) (big.trans (Nat.le_mul_of_pos_left _ (by decide)))
  let G := paddedExpanderBipartite (a:=d/3) (b:=d-d/3) (q:=q) (r:=r) (t:=48) (E:=E) y
  have total : TotalCounterexample (prismGraph G) (2*n) (d+1) := by
    refine ⟨?_,prism_minDegree G base.degree,SimpleGraph.connected_top.boxProd base.connected,
      valleys.nonunimodal⟩
    rw [Fintype.card_prod, Fintype.card_bool,base.order]
  refine ⟨_,_,_,G,_,d,paddedExpanderBipartite_isBipartite _,base,
    prism_isBipartite_of_coloring G (Sum.elim (fun _ => false) (fun _ => true)) ?_,
    total,valleys,?_,total.threshold_lt.trans_le upper⟩
  · rintro (u|u) (v|v) h <;> first | exact False.elim h | simp
  · push_cast
    have dl := log_double n hn2
    push_cast at dl
    linarith only [dl, lower]

end DominationUnimodality
