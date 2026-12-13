module

public import DominationUnimodality.UnpaddedOrder
public import DominationUnimodality.ExpanderBlowUp
public import DominationUnimodality.GraphClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Connected witnesses without padding, with one or more copies per clause.
The bipartite graph has as many dummies as copies. -/

@[expose] public section

namespace DominationUnimodality.Unpadded

open Finset Polynomial
set_option synthInstance.maxSize 2048

def SizeBounds (n d t : ℕ) : Prop :=
  K*t^2*4^d ≤ n*d^2 ∧ n*d^2 ≤ 2*K^2*t^2*4^d

abbrev split {m : ℕ} (E : Finset (Fin m × Fin m)) (a b q : ℕ) (r : Fin m → ℕ) (t : ℕ) :=
  splitClauseGraph (expanderNeighborhood (E:=E) (a:=a) (b:=b) (q:=q) (r:=r) (t:=t))

abbrev bipartite {m : ℕ} (E : Finset (Fin m × Fin m)) (a b q : ℕ) (r : Fin m → ℕ) (t : ℕ) :=
  anchoredClauseGraph (P:=Fin t) (A:=Fin (a+b))
    (expanderNeighborhood (E:=E) (a:=a) (b:=b) (q:=q) (r:=r) (t:=t))

theorem exists_witnesses {d t : ℕ} (hd : 42 ≤ d) (ht : 0 < t) :
    let m := blocks d t
    ∃ (q : ℕ) (r : Fin m → ℕ) (E : Finset (Fin m × Fin m)) (a b ns nb : ℕ),
      0 < q ∧ (∀ j, 0 < r j) ∧ (∀ i, (i,i) ∈ E) ∧ a = d/3 ∧ b = d-d/3 ∧
      SizeBounds ns d t ∧ SizeBounds nb d t ∧
      TotalCounterexample (split E a b q r t) ns d ∧
      TotalCounterexample (bipartite E a b q r t) nb d := by
  let m := blocks d t
  let a := d/3
  let b := d-a
  have hm : 80 ≤ m := blocks_large _ _
  have ha : 14 ≤ a := by unfold a; omega
  have hb : 14 ≤ b := by unfold b a; omega
  have widths : a+b = d := by unfold b a; omega
  obtain ⟨E, edgeBound, diagonal, symmetric, expands⟩ :=
    exists_sparse_symmetric_blockGraph (m:=m) (by omega)
  obtain ⟨q,r,qc,rc,phases⟩ := exists_expanderPhaseCounts E hm ha hb ht symmetric expands
  have hp := qc.positive
  have hr := fun j => (rc j).positive
  let V := ExpanderVariables m a b q r
  let C := ExpanderClauses E q r t
  let ns := Fintype.card V + Fintype.card C
  let nb := ns + (d+t)
  have lo : m*t*2^d ≤ ns := by
    have h := clause_min E diagonal (by omega : 0 < a) (by omega : 0 < b) qc rc t
    rw [widths] at h
    exact h.trans (Nat.le_add_left _ _)
  have hi : nb ≤ m*K*(t*2^d) :=
    order_upper E (by omega) (by omega : 12 ≤ d) ht qc rc edgeBound
  have le : ns ≤ nb := Nat.le_add_right _ _
  have small : 4 ≤ d := by omega
  have card := expanderVariables_large (a:=a) (b:=b) (by omega) hp hr (by omega)
  have cls : Nonempty C := expanderClauses_nonempty E (by omega) hp hr ht diagonal
  let := cls
  let : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  let : Nonempty (Fin (a+b)) := ⟨⟨0,by omega⟩⟩
  let N : C → Finset V := expanderNeighborhood
  have arity (c : C) : (N c).card = d := (expanderNeighborhood_card c).trans widths
  have valid (c : C) : (N c).Nonempty := card_pos.mp ((arity c).symm ▸ (by omega : 0 < d))
  have sep : ∃ c e : C, Disjoint (N c) (N e) :=
    expanderClauses_two_disjoint (by omega) hp hr ht diagonal
  refine ⟨q,r,E,a,b,ns,nb,hp,hr,diagonal,rfl,rfl,order_bounds small ht lo (le.trans hi),
    order_bounds small ht (lo.trans le) hi, ?_, ?_⟩
  · have hcard : Fintype.card V = Fintype.card (ExpanderVariables m a b q r) := rfl
    have present : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine ⟨Fintype.card_sum, splitClauseGraph_minDegree N d arity (by omega),
      splitClauseGraph_connected N present valid, ?_⟩
    have variance : countSecondMoment (univ.filter (fun _ : Finset C => True))
        (fun s => (s.card : ℝ))
        (countMean (univ.filter (fun _ : Finset C => True)) (fun s => (s.card : ℝ))) ≤
        (Fintype.card C:ℝ)/2 := by
      simp only [filter_true, countVariance_univ_subsets]
      linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card C)]
    have h := expanderHard_strictValley (q:=q) (r:=r) hd hm E ht expands qc rc
      (fun _ : Finset C => True) (by simp) variance (amplitude small ht (le.trans hi)) phases
    rw [rankPolynomial_all] at h
    rw [totalDominationPolynomial_splitClauseGraph _ sep]
    exact h
  · let U := Fin t ⊕ C
    let F := U ⊕ Fin (a+b)
    let Q (s : Finset F) := s.toRight.Nonempty
    have right : Fintype.card F = t + Fintype.card C + (a+b) := by
      simp [F, U, Fintype.card_sum]
    have exactOrder : Fintype.card V + Fintype.card F = nb := by
      rw [right]
      unfold nb ns
      omega
    have order : Fintype.card ((V ⊕ Fin t) ⊕ (C ⊕ Fin (a+b))) = nb := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      unfold nb ns
      omega
    refine ⟨order, anchoredClauseGraph_minDegree N d arity ((Fintype.card_fin _).trans widths)
      (by rw [Fintype.card_sum]; change d ≤ Fintype.card (ExpanderVariables m a b q r) + _; omega),
      anchoredClauseGraph_connected N inferInstance inferInstance valid, ?_⟩
    have present : (univ.filter Q).Nonempty := by
      let z : Fin (a+b) := ⟨0, by omega⟩
      exact ⟨{Sum.inr z}, mem_filter.mpr ⟨mem_univ _, ⟨z, mem_toRight.mpr (mem_singleton_self _)⟩⟩⟩
    have variance : countSecondMoment (univ.filter Q) (fun s => (s.card : ℝ))
        (countMean (univ.filter Q) (fun s => (s.card : ℝ))) ≤ (Fintype.card F:ℝ)/2 := by
      apply (countVariance_nonempty_right_extension (V:=U) (by omega : 0 < a+b)).trans
      have eq : Fintype.card F = Fintype.card U + (a+b) := by
        rw [right]; simp [U, Fintype.card_sum]
      simp only [eq, Nat.cast_add]
      linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card U), Nat.cast_nonneg (α:=ℝ) a,
        Nat.cast_nonneg (α:=ℝ) b]
    have h := expanderHard_strictValley (q:=q) (r:=r) hd hm E ht expands qc rc Q
      present variance (by rw [exactOrder]; exact amplitude small ht hi) phases
    have extra : rankPolynomial Q = ((1+X : ℕ[X])^t * (1+X)^Fintype.card C) *
        rankPolynomial (fun s : Finset (Fin (a+b)) => s.Nonempty) := by
      rw [rankPolynomial_congr _ (fun s : Finset F => True ∧ s.toRight.Nonempty) (by simp [Q]),
        rankPolynomial_sum_product (fun _ : Finset U => True) Finset.Nonempty,
        rankPolynomial_all, show Fintype.card U = t+Fintype.card C by simp [U], pow_add]
    dsimp only at h
    rw [extra, exactOrder] at h
    rw [totalDominationPolynomial_anchoredClauseGraph, Fintype.card_fin]
    simpa only [mul_assoc] using h

end DominationUnimodality.Unpadded
