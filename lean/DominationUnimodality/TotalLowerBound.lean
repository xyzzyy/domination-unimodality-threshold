module

public import DominationUnimodality.ExpanderHardValley
public import DominationUnimodality.ExtraChoices
public import DominationUnimodality.LowerPadding
public import DominationUnimodality.LogarithmicUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matching total-domination witnesses at every sufficiently large order. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

set_option synthInstance.maxSize 1024

/-- A connected graph of the prescribed order and minimum degree whose
total domination polynomial fails unimodality. -/
structure TotalCounterexample {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n d : ℕ) : Prop where
  order : Fintype.card V = n
  degree : HasMinimumDegree G d
  connected : G.Connected
  nonunimodal : ¬ UnimodalThrough (dominationPolynomial G false).coeff n

/-- At every sufficiently large target order, both padded realizations
have a strict valley at the lower logarithmic degree cutoff. -/
theorem exists_totalDomination_lower_witnesses :
    ∃ offset : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ (d m q : ℕ) (r : Fin m → ℕ)
      (E : Finset (Fin m × Fin m)) (x y : ℕ),
      (1/2 * Real.logb 2 n + Real.logb 2 (Real.logb 2 n) - offset < (d:ℝ)) ∧
      TotalCounterexample (paddedExpanderSplit
        (a:=d/3) (b:=d-d/3) (q:=q) (r:=r) (t:=1) (E:=E) x) n d ∧
      TotalCounterexample (paddedExpanderBipartite
        (a:=d/3) (b:=d-d/3) (q:=q) (r:=r) (t:=1) (E:=E) y) n d := by
  classical
  let K := 2*262144+1
  let C₀ := 2*710+K*710^2+1
  have pos : 0 < (C₀:ℝ) := by dsimp [C₀]; positivity
  obtain ⟨offset, _, N, scale⟩ := exists_lowerScaling_with_phase_gap pos
    (gapFactor:=100) (by norm_num) 80 100 (by norm_num)
  refine ⟨offset+1, N, fun n hn => ?_⟩
  let d := lowerDegree offset n
  let m := lowerBlockCount (C₀:ℝ) offset n
  let a := d/3
  let b := d-a
  obtain ⟨dLarge, mLarge, cap, cutoff, amp⟩ := scale n hn
  change 80 ≤ d at dLarge
  change 80 ≤ m at mLarge
  have aBig : 14 ≤ a := by dsimp [a]; omega
  have bBig : 14 ≤ b := by dsimp [b,a]; omega
  have widths : a+b=d := by dsimp [a,b]; omega
  have small := lowerScaling_bundleWidths (show 12 ≤ d by omega)
  obtain ⟨E, edgeBound, diagonal, symmetric, expands⟩ := exists_sparse_symmetric_blockGraph
    (m:=m) (by omega)
  obtain ⟨q,r,qCost,rCost,phaseCounts⟩ := exists_expanderPhaseCounts E mLarge aBig bBig
    (t:=1) (by omega) symmetric expands
  let V := ExpanderVariables m a b q r
  let C := ExpanderClauses E q r 1
  have core : Fintype.card V + Fintype.card C + (d+1) ≤ m*C₀*2^d := by
    simpa only [one_mul, C₀] using expanderCore_order_bound (t:=1) (Q:=710) E (by omega)
      widths small.2.1 small.2.2 (qCost.upper_count (by omega)) (fun j => (rCost j).upper_count (by omega))
      edgeBound
  have capNat : m*C₀*2^d ≤ n := by
    exact_mod_cast (show (m:ℝ)*(C₀:ℝ)*2^d ≤ n from cap)
  obtain ⟨x,y,xCard,yCard,xConn,xDegree,yConn,yDegree⟩ :=
    expander_pad_both (a:=a) (b:=b) (q:=q) (r:=r) (t:=1) E n
      (by omega) (by omega) qCost.positive (fun j => (rCost j).positive) (by omega) diagonal
      (by rw [widths]; exact core.trans capNat)
  have ampNat : 8192*(n:ℝ) ≤ (100*(m:ℝ)*d)^2 := by
    have hl := amp (100*(m:ℝ)*d) le_rfl
    linarith only [hl, Nat.cast_nonneg (α := ℝ) n]
  have clauses : Nonempty C := expanderClauses_nonempty E (by omega) qCost.positive
    (fun j => (rCost j).positive) (by omega) diagonal
  let _ := clauses
  have sep : ∃ c e : C, Disjoint (expanderNeighborhood (a:=a) (b:=b) c) (expanderNeighborhood e) :=
    expanderClauses_two_disjoint (by omega) qCost.positive (fun j => (rCost j).positive) (by omega) diagonal
  refine ⟨d,m,q,r,E,x,y,cutoff,⟨xCard, ?_, xConn, ?_⟩, ⟨yCard, ?_, yConn, ?_⟩⟩
  · exact Eq.mp (congrArg (HasMinimumDegree (paddedExpanderSplit
      (a:=a) (b:=b) (q:=q) (r:=r) (t:=1) (E:=E) x)) widths) xDegree
  · let F := Fin x ⊕ C
    have exactOrder : Fintype.card V + Fintype.card F = n := by
      have c₁ : Fintype.card (V ⊕ Fin x) = Fintype.card V + x := by
        rw [Fintype.card_sum, Fintype.card_fin]
      have c₂ : Fintype.card F = x + Fintype.card C := by
        dsimp [F]; rw [Fintype.card_sum, Fintype.card_fin]
      change Fintype.card ((V ⊕ Fin x) ⊕ C) = n at xCard
      rw [Fintype.card_sum, c₁] at xCard
      rw [c₂, ← Nat.add_assoc, xCard]
    have freeVariance :
        countSecondMoment (univ.filter (fun _ : Finset F => True)) (fun x => (x.card : ℝ))
            (countMean (univ.filter (fun _ : Finset F => True)) (fun x => (x.card : ℝ))) ≤ (Fintype.card F:ℝ)/2 := by
      simp only [filter_true, countVariance_univ_subsets]
      linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card F)]
    have valley := expanderHard_strictValley (q:=q) (r:=r) (t:=1)
      (by omega : 42 ≤ d) mLarge E (by omega) expands qCost rCost (fun _ : Finset F => True)
      (by simp) freeVariance
      (by rw [exactOrder]; exact ampNat) phaseCounts
    rw [totalDominationPolynomial_paddedExpanderSplit x sep]
    rw [exactOrder, rankPolynomial_all] at valley
    have fCard : Fintype.card F = x+Fintype.card C := by
      dsimp [F]; rw [Fintype.card_sum, Fintype.card_fin]
    rw [fCard] at valley
    exact valley
  · exact Eq.mp (congrArg (HasMinimumDegree (paddedExpanderBipartite
      (a:=a) (b:=b) (q:=q) (r:=r) (t:=1) (E:=E) y)) widths) yDegree
  · let U := Fin (y+1) ⊕ C
    let F := U ⊕ Fin (a+b)
    let Q (s : Finset F) := s.toRight.Nonempty
    have uCard : Fintype.card U = y+1+Fintype.card C := by
      dsimp [U]; rw [Fintype.card_sum, Fintype.card_fin]
    have fCard : Fintype.card F = Fintype.card U + (a+b) := by
      dsimp [F]; rw [Fintype.card_sum, Fintype.card_fin]
    have exactOrder : Fintype.card V + Fintype.card F = n := by
      have c₁ : Fintype.card (V ⊕ Fin (y+1)) = Fintype.card V + (y+1) := by
        rw [Fintype.card_sum, Fintype.card_fin]
      have c₂ : Fintype.card (C ⊕ Fin (a+b)) = Fintype.card C + (a+b) := by
        rw [Fintype.card_sum, Fintype.card_fin]
      change Fintype.card ((V ⊕ Fin (y+1)) ⊕ (C ⊕ Fin (a+b))) = n at yCard
      rw [Fintype.card_sum, c₁, c₂] at yCard
      rw [fCard, uCard]
      omega
    have hd : 0 < a+b := by omega
    have extraPresent : (univ.filter Q).Nonempty := by
      let z : Fin (a+b) := ⟨0, hd⟩
      exact ⟨{Sum.inr z}, mem_filter.mpr ⟨mem_univ _, ⟨z, mem_toRight.mpr (mem_singleton_self _)⟩⟩⟩
    have extraVariance :
        countSecondMoment (univ.filter Q) (fun x => (x.card : ℝ))
            (countMean (univ.filter Q) (fun x => (x.card : ℝ))) ≤ (Fintype.card F:ℝ)/2 := by
      have variance := countVariance_nonempty_right_extension (V:=U) hd
      apply variance.trans
      simp only [fCard, Nat.cast_add]
      linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card U), Nat.cast_nonneg (α := ℝ) a,
        Nat.cast_nonneg (α := ℝ) b]
    have valley := expanderHard_strictValley (q:=q) (r:=r) (t:=1)
      (by omega : 42 ≤ d) mLarge E (by omega) expands qCost rCost Q
      extraPresent extraVariance (by rw [exactOrder]; exact ampNat) phaseCounts
    have poly : rankPolynomial Q = ((1+X : ℕ[X])^(y+1) * (1+X)^Fintype.card C) *
        rankPolynomial (fun s : Finset (Fin (a+b)) => s.Nonempty) := by
      rw [rankPolynomial_congr _ (fun s : Finset F => True ∧ s.toRight.Nonempty) (by simp [Q]),
        rankPolynomial_sum_product (fun _ : Finset U => True) Finset.Nonempty, rankPolynomial_all, uCard, pow_add]
    dsimp only at valley
    rw [poly, exactOrder] at valley
    rw [totalDominationPolynomial_paddedExpanderBipartite y]
    simpa only [mul_assoc] using valley

end DominationUnimodality
