module

public import DominationUnimodality.OrdinaryTransfer
public import DominationUnimodality.ExpanderSoftWeights
public import DominationUnimodality.ExpanderStatusLaws
public import DominationUnimodality.LowerGraphs
public import DominationUnimodality.LowerPadding
public import DominationUnimodality.ExtraChoices
public import DominationUnimodality.OrdinaryWindowCorrections
public import DominationUnimodality.BlockPhases
public import DominationUnimodality.SoftPhaseMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matching ordinary-domination witnesses at every sufficiently large order. -/

@[expose] public section

set_option synthInstance.maxSize 1024

namespace DominationUnimodality

set_option synthInstance.maxSize 1024

/-- An ordinary counterexample: a connected graph of the prescribed order
and minimum degree whose ordinary domination polynomial fails unimodality. -/
structure OrdinaryCounterexample {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n d : ℕ) : Prop where
  order : Fintype.card V = n
  degree : HasMinimumDegree G d
  connected : G.Connected
  nonunimodal : ¬ UnimodalThrough (dominationPolynomial G true).coeff n

/-- At every sufficiently large target order, both padded realizations
have a strict valley at the lower logarithmic degree cutoff. -/
theorem exists_ordinary_and_prism_witnesses :
    ∃ offset : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ (d m q : ℕ) (r : Fin m → ℕ)
      (E : Finset (Fin m × Fin m)) (x y : ℕ),
      (1/2 * Real.logb 2 n + Real.logb 2 (Real.logb 2 n) - offset < (d:ℝ)) ∧
      OrdinaryCounterexample (paddedExpanderSplit
        (a:=d/3) (b:=d-d/3) (q:=q) (r:=r) (t:=48) (E:=E) x) n d ∧
      OrdinaryCounterexample (paddedExpanderBipartite
        (a:=d/3) (b:=d-d/3) (q:=q) (r:=r) (t:=48) (E:=E) y) n d ∧
      TwoValleysThrough (dominationPolynomial (prismGraph (paddedExpanderBipartite
        (a:=d/3) (b:=d-d/3) (q:=q) (r:=r) (t:=48) (E:=E) y)) false).coeff (2*n) := by
  classical
  let K := 2*262144+1
  let C₀ := 2*710+48*K*710^2+1
  have pos : 0 < (C₀:ℝ) := by
    show (0:ℝ) < ((2*710 + 48*(2*262144+1)*710^2 + 1 : ℕ) : ℝ)
    norm_num
  obtain ⟨offset, _, N, scale⟩ := exists_lowerScaling_with_phase_gap pos
    (gapFactor:=100) (by norm_num) (98304*(2*262144+1)) 640 (by norm_num)
  refine ⟨offset+1, N, fun n hn => ?_⟩
  let d := lowerDegree offset n
  let m := lowerBlockCount (C₀:ℝ) offset n
  let a := d/3
  let b := d-a
  obtain ⟨dLarge, mLarge, cap, cutoff, amp⟩ := scale n hn
  have aBig : 14 ≤ a := by dsimp [a]; omega
  have bBig : 14 ≤ b := by dsimp [a, b]; omega
  have widths : a+b=d := by dsimp [a,b]; omega
  have hd42 : 42 ≤ d := by omega
  have hmpos : 0 < m := by omega
  have small := lowerScaling_bundleWidths (show 12 ≤ d by omega)
  obtain ⟨E, edgeBound, diagonal, symmetric, expands⟩ := exists_sparse_symmetric_blockGraph
    (m:=m) (by omega)
  obtain ⟨q, r, qCost, rCost, hmassL0, hmassR0⟩ :=
    exists_expanderSoftPhaseWeights (m:=m) (a:=a) (b:=b) (by omega) aBig bBig E
      symmetric expands
  let V := ExpanderVariables m a b q r
  let C := ExpanderClauses E q r 48
  have core : Fintype.card V + Fintype.card C + (d+1) ≤ m*C₀*2^d := by
    have h := expanderCore_order_bound (a:=a) (b:=b) (q:=q) (r:=r) (t:=48) (Q:=710) (K:=K)
      E (by omega) widths small.2.1 small.2.2 (qCost.upper_count (by omega))
      (fun j => (rCost j).upper_count (by omega)) edgeBound
    have hC : (2*710 + 48*K*710^2 + 1) = C₀ := rfl
    rw [hC] at h
    exact h
  have capNat : m*C₀*2^d ≤ n := by
    exact_mod_cast (show (m:ℝ)*(C₀:ℝ)*2^d ≤ n from cap)
  obtain ⟨x, y, xCard, yCard, xConn, xDegree, yConn, yDegree⟩ :=
    expander_pad_both (a:=a) (b:=b) (q:=q) (r:=r) (t:=48) E n
      (by omega) (by omega) qCost.positive (fun j => (rCost j).positive) (by omega) diagonal
      (by rw [widths]; exact core.trans capNat)
  have hwidth14 : ∀ v, 14 ≤ expanderWidths m a b v := by
    intro v
    cases v with
    | inl i => exact aBig
    | inr j => exact bBig
  have hnum_le : ∀ v, expanderBundleNumbers q r v ≤ 710 * 2^(expanderWidths m a b v) := by
    intro v
    cases v with
    | inl i =>
      show q ≤ 710 * 2^a
      exact qCost.upper_count (by omega)
    | inr j =>
      show r j ≤ 710 * 2^b
      exact (rCost j).upper_count (by omega)
  have hqpos : ∀ v, 0 < expanderBundleNumbers q r v := by
    intro v
    cases v with
    | inl i => exact qCost.positive
    | inr j => exact (rCost j).positive
  have hwidth_d : ∀ v, expanderWidths m a b v ≤ d := by
    intro v
    cases v with
    | inl i =>
      show a ≤ d
      omega
    | inr j =>
      show b ≤ d
      omega
  have hedgeBudget : 2 * 48 * (E.card : ℝ) ≤ (d:ℝ) * (m:ℝ) / 1024 := by
    have hE : (E.card : ℝ) ≤ ((2*262144+1 : ℕ):ℝ) * (m:ℝ) := by
      exact_mod_cast edgeBound
    have hd' : ((98304*(2*262144+1) : ℕ):ℝ) ≤ (d:ℝ) := by exact_mod_cast dLarge
    have hdm : ((98304*(2*262144+1) : ℕ):ℝ) * (m:ℝ) ≤ (d:ℝ) * (m:ℝ) :=
      mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg _)
    push_cast at hdm hE ⊢
    linarith only [hE, hdm]
  have hpow : ∀ k : ℕ, 6 ≤ k → 2*k+4 ≤ 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h2 : 2^(n+1) = 2*2^n := by rw [pow_succ, mul_comm]
      omega
  have hdsq : ∀ k : ℕ, 4 ≤ k → k^2 ≤ 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h4 : 4 * n ≤ n * n := mul_le_mul hn le_rfl (Nat.zero_le _) (Nat.zero_le _)
      have h3 : (n+1)^2 ≤ 2*(n^2) := by nlinarith [h4]
      have h2 : 2^(n+1) = 2*2^n := by rw [pow_succ, mul_comm]
      linarith only [h3, ih, h2]
  have hC₀2840 : ((2840 : ℕ):ℝ) ≤ (C₀:ℝ) := by
    show ((2840 : ℕ):ℝ) ≤ ((2*710 + 48*(2*262144+1)*710^2 + 1 : ℕ) : ℝ)
    norm_num
  have hC₀T2 : ((2*711^2 : ℕ):ℝ) ≤ (C₀:ℝ) := by
    show ((2*711^2 : ℕ):ℝ) ≤ ((2*710 + 48*(2*262144+1)*710^2 + 1 : ℕ) : ℝ)
    norm_num
  have hC₀T3 : ((12*(2*262144+1)*710^2 : ℕ):ℝ) ≤ (C₀:ℝ) := by
    show ((12*(2*262144+1)*710^2 : ℕ):ℝ) ≤
      ((2*710 + 48*(2*262144+1)*710^2 + 1 : ℕ) : ℝ)
    norm_num
  have hcap'' : ∀ c : ℕ, ((c : ℕ):ℝ) ≤ (C₀:ℝ) → (c:ℝ) * ((m:ℝ) * 2^d) ≤ (n:ℝ) := by
    intro c hc
    have h1 : (c:ℝ) * ((m:ℝ) * 2^d) ≤ (C₀:ℝ) * ((m:ℝ) * 2^d) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have h2 : (C₀:ℝ) * ((m:ℝ) * 2^d) = (m:ℝ) * (C₀:ℝ) * 2^d := by ring
    linarith only [h1, h2, cap]
  have hT1 : 2 * (∑ v : Fin m ⊕ Fin m, (expanderBundleNumbers q r v : ℝ) *
      ((expanderWidths m a b v : ℝ) + 2)) ≤ (n:ℝ) := by
    have hple : (b:ℝ) + 2 ≤ (2:ℝ)^a := by
      have h1 : b + 2 ≤ 2*a + 4 := by
        show d - d/3 + 2 ≤ 2*(d/3) + 4
        omega
      have h2 : 2*a+4 ≤ 2^a := hpow a (by omega)
      exact_mod_cast h1.trans h2
    have hple2 : (a:ℝ) + 2 ≤ (2:ℝ)^b := by
      have h1 : a + 2 ≤ 2*a + 4 := by omega
      have h2 : 2*a+4 ≤ 2^a := hpow a (by omega)
      have h3 : 2^a ≤ 2^b := pow_le_pow_right₀ (by norm_num) (by
        show d/3 ≤ d - d/3
        omega)
      exact_mod_cast (h1.trans h2).trans h3
    have hl : (∑ i : Fin m, (expanderBundleNumbers q r (Sum.inl i) : ℝ) *
        ((expanderWidths m a b (Sum.inl i) : ℝ) + 2)) ≤ (m:ℝ) * 710 * 2^d := by
      calc (∑ i : Fin m, (expanderBundleNumbers q r (Sum.inl i) : ℝ) *
            ((expanderWidths m a b (Sum.inl i) : ℝ) + 2))
          ≤ ∑ i : Fin m, (710 * (2:ℝ)^a) * (2:ℝ)^b := by
            apply Finset.sum_le_sum
            intro i _
            have hq1 : ((expanderBundleNumbers q r (Sum.inl i) : ℕ):ℝ) ≤ 710 * (2:ℝ)^a := by
              have h := qCost.upper_count (by omega : 0 < a)
              exact_mod_cast h
            have hw1 : ((expanderWidths m a b (Sum.inl i) : ℝ) + 2) ≤ (2:ℝ)^b := hple2
            exact mul_le_mul hq1 hw1 (by positivity) (by positivity)
        _ = (m:ℝ) * 710 * 2^d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hpow2 : (2:ℝ)^a * (2:ℝ)^b = (2:ℝ)^d := by rw [← pow_add, widths]
            calc (m:ℝ) * ((710 * (2:ℝ)^a) * (2:ℝ)^b)
                = (m:ℝ) * 710 * ((2:ℝ)^a * (2:ℝ)^b) := by ring
              _ = (m:ℝ) * 710 * (2:ℝ)^d := by rw [hpow2]
    have hr : (∑ j : Fin m, (expanderBundleNumbers q r (Sum.inr j) : ℝ) *
        ((expanderWidths m a b (Sum.inr j) : ℝ) + 2)) ≤ (m:ℝ) * 710 * 2^d := by
      calc (∑ j : Fin m, (expanderBundleNumbers q r (Sum.inr j) : ℝ) *
            ((expanderWidths m a b (Sum.inr j) : ℝ) + 2))
          ≤ ∑ j : Fin m, (710 * (2:ℝ)^b) * (2:ℝ)^a := by
            apply Finset.sum_le_sum
            intro j _
            have hr1 : ((expanderBundleNumbers q r (Sum.inr j) : ℕ):ℝ) ≤ 710 * (2:ℝ)^b := by
              have h := (rCost j).upper_count (by omega : 0 < b)
              exact_mod_cast h
            have hw1 : ((expanderWidths m a b (Sum.inr j) : ℝ) + 2) ≤ (2:ℝ)^a := hple
            exact mul_le_mul hr1 hw1 (by positivity) (by positivity)
        _ = (m:ℝ) * 710 * 2^d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hpow2 : (2:ℝ)^b * (2:ℝ)^a = (2:ℝ)^d := by
              rw [← pow_add, show b + a = d by omega]
            calc (m:ℝ) * ((710 * (2:ℝ)^b) * (2:ℝ)^a)
                = (m:ℝ) * 710 * ((2:ℝ)^b * (2:ℝ)^a) := by ring
              _ = (m:ℝ) * 710 * (2:ℝ)^d := by rw [hpow2]
    have hcap2840 : ((2840 : ℕ):ℝ) * ((m:ℝ) * 2^d) ≤ (n:ℝ) := hcap'' 2840 hC₀2840
    rw [Fintype.sum_sum_type]
    show 2 * (((∑ i : Fin m, (expanderBundleNumbers q r (Sum.inl i) : ℝ) *
        ((expanderWidths m a b (Sum.inl i) : ℝ) + 2))) +
      ((∑ j : Fin m, (expanderBundleNumbers q r (Sum.inr j) : ℝ) *
        ((expanderWidths m a b (Sum.inr j) : ℝ) + 2)))) ≤ (n:ℝ)
    calc 2 * (((∑ i : Fin m, (expanderBundleNumbers q r (Sum.inl i) : ℝ) *
            ((expanderWidths m a b (Sum.inl i) : ℝ) + 2))) +
          ((∑ j : Fin m, (expanderBundleNumbers q r (Sum.inr j) : ℝ) *
            ((expanderWidths m a b (Sum.inr j) : ℝ) + 2))))
        ≤ 2 * ((m:ℝ) * 710 * 2^d + (m:ℝ) * 710 * 2^d) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact add_le_add hl hr
      _ = ((2840 : ℕ):ℝ) * ((m:ℝ) * 2^d) := by push_cast; ring
      _ ≤ (n:ℝ) := hcap2840
  have hT2 : ∀ X : Finset (Fin m ⊕ Fin m),
      711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
        ((expanderWidths m a b v : ℝ))^2) ≤ (n:ℝ) := by
    intro X
    have hbound : (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
        ((expanderWidths m a b v : ℝ))^2) ≤ 2 * (m:ℝ) * (d:ℝ)^2 := by
      calc (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
            ((expanderWidths m a b v : ℝ))^2)
          ≤ ∑ v ∈ isolatedBadBlocks (softBlockEdges E) X, (d:ℝ)^2 := by
            apply Finset.sum_le_sum
            intro v _
            have hv : (expanderWidths m a b v : ℝ) ≤ (d:ℝ) := by
              exact_mod_cast hwidth_d v
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hv 2
        _ = ((isolatedBadBlocks (softBlockEdges E) X).card : ℝ) * (d:ℝ)^2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (m:ℝ)) * (d:ℝ)^2 := by
            have hcard : (isolatedBadBlocks (softBlockEdges E) X).card ≤ 2*m := by
              calc (isolatedBadBlocks (softBlockEdges E) X).card
                  ≤ Fintype.card (Fin m ⊕ Fin m) := Finset.card_le_univ _
                _ = 2*m := by rw [Fintype.card_sum, Fintype.card_fin]; ring
            have hcard' : ((isolatedBadBlocks (softBlockEdges E) X).card : ℝ) ≤
                2*(m:ℝ) := by exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right hcard' (by positivity)
        _ = 2 * (m:ℝ) * (d:ℝ)^2 := by ring
    have hdsq' : (d:ℝ)^2 ≤ (2:ℝ)^d := by
      have h := hdsq d (by omega)
      exact_mod_cast h
    have hstep : (m:ℝ) * (d:ℝ)^2 ≤ (m:ℝ) * 2^d :=
      mul_le_mul_of_nonneg_left hdsq' (Nat.cast_nonneg _)
    have hcapT2 : ((2*711^2 : ℕ):ℝ) * ((m:ℝ) * 2^d) ≤ (n:ℝ) := hcap'' _ hC₀T2
    have h1 : (711:ℝ)^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
        ((expanderWidths m a b v : ℝ))^2) ≤ (711:ℝ)^2 * (2*(m:ℝ)*(d:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    have h2 : (711:ℝ)^2 * (2*(m:ℝ)*(d:ℝ)^2) =
        ((2*711^2 : ℕ):ℝ) * ((m:ℝ)*(d:ℝ)^2) := by push_cast; ring
    have h3 : ((2*711^2 : ℕ):ℝ) * ((m:ℝ)*(d:ℝ)^2) ≤
        ((2*711^2 : ℕ):ℝ) * ((m:ℝ)*2^d) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    linarith only [h1, h2, h3, hcapT2]
  have hT3 : (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4 ≤ (n:ℝ) := by
    rw [expanderClauses_card]
    push_cast
    have hsumle : (∑ e ∈ E, (q:ℝ) * ((r e.2 : ℕ):ℝ) * 48) ≤
        (E.card:ℝ) * ((710 * (2:ℝ)^a) * (710 * (2:ℝ)^b) * 48) := by
      calc (∑ e ∈ E, (q:ℝ) * ((r e.2:ℕ):ℝ) * 48)
          ≤ ∑ e ∈ E, (710 * (2:ℝ)^a) * (710 * (2:ℝ)^b) * 48 := by
            apply Finset.sum_le_sum
            intro e _
            have hq1 : (q:ℝ) ≤ 710 * (2:ℝ)^a := by
              have h := qCost.upper_count (by omega : 0 < a)
              exact_mod_cast h
            have hr1 : ((r e.2 : ℕ):ℝ) ≤ 710 * (2:ℝ)^b := by
              have h := (rCost e.2).upper_count (by omega : 0 < b)
              exact_mod_cast h
            exact mul_le_mul (mul_le_mul hq1 hr1 (by positivity) (by positivity)) le_rfl
              (by positivity) (by positivity)
        _ = (E.card:ℝ) * ((710 * (2:ℝ)^a) * (710 * (2:ℝ)^b) * 48) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hE' : (E.card:ℝ) ≤ ((2*262144+1 : ℕ):ℝ) * (m:ℝ) := by exact_mod_cast edgeBound
    have hcapT3 : ((12*(2*262144+1)*710^2 : ℕ):ℝ) * ((m:ℝ) * 2^d) ≤ (n:ℝ) :=
      hcap'' _ hC₀T3
    have hpow2 : (2:ℝ)^a * (2:ℝ)^b = (2:ℝ)^d := by rw [← pow_add, widths]
    have hstep1 : (∑ e ∈ E, (q:ℝ) * ((r e.2:ℕ):ℝ) * 48) / 4 ≤
        (E.card:ℝ) * (12 * 710^2 * (2:ℝ)^d) := by
      have h2 : (E.card:ℝ) * ((710 * (2:ℝ)^a) * (710 * (2:ℝ)^b) * 48) / 4 =
          (E.card:ℝ) * (12 * 710^2 * (2:ℝ)^d) := by
        have h3 : (710 * (2:ℝ)^a) * (710 * (2:ℝ)^b) * 48 =
            12 * 710^2 * ((2:ℝ)^a * (2:ℝ)^b) * 4 := by ring
        rw [h3, hpow2]
        ring
      rw [← h2]
      linarith only [hsumle]
    have hstep2 : (E.card:ℝ) * (12 * 710^2 * (2:ℝ)^d) ≤
        ((12*(2*262144+1)*710^2 : ℕ):ℝ) * ((m:ℝ) * 2^d) := by
      calc (E.card:ℝ) * (12 * 710^2 * (2:ℝ)^d)
          ≤ (((2*262144+1 : ℕ):ℝ) * (m:ℝ)) * (12 * 710^2 * (2:ℝ)^d) :=
            mul_le_mul_of_nonneg_right hE' (by positivity)
        _ = ((12*(2*262144+1)*710^2 : ℕ):ℝ) * ((m:ℝ) * 2^d) := by push_cast; ring
    linarith only [hstep1, hstep2, hcapT3]
  set μL := expanderStatusMean (d/3) (d-d/3) q r (Finset.univ.disjSum (∅ : Finset (Fin m)))
    with hμLdef
  set μR := expanderStatusMean (d/3) (d-d/3) q r ((∅ : Finset (Fin m)).disjSum Finset.univ)
    with hμRdef
  obtain ⟨hSum100, -, -⟩ := expanderStatusMean_separation hd42 qCost rCost
    (∅ : Finset (Fin m ⊕ Fin m))
  rw [← hμLdef, ← hμRdef] at hSum100
  have hΔ2 : (409600:ℝ) * (n:ℝ) ≤ (μL - μR)^2 := by
    have h := amp (μL - μR) hSum100
    have h640 : ((640:ℝ)^2) = 409600 := by norm_num
    rwa [h640] at h
  have h64 : (64:ℝ) ≤ 100 * (m:ℝ) * (d:ℝ) := by
    have h1 : (1:ℝ) * 42 ≤ (m:ℝ) * (d:ℝ) :=
      mul_le_mul (by exact_mod_cast hmpos) (by exact_mod_cast hd42)
        (by norm_num) (Nat.cast_nonneg _)
    linarith only [h1]
  have hlight_of_mem : ∀ {ℐ : Finset (Finset (Fin m ⊕ Fin m))} {X : Finset (Fin m ⊕ Fin m)},
      X ∈ lightSoftStatusFamily E ℐ →
      1024 * (defectsInStatus (softBlockEdges E) X).card < m := by
    intro ℐ X hX
    unfold lightSoftStatusFamily at hX
    exact (Finset.mem_filter.mp hX).2
  have hisolated_of_mem : ∀ {ℐ : Finset (Finset (Fin m ⊕ Fin m))} {X : Finset (Fin m ⊕ Fin m)},
      X ∈ lightSoftStatusFamily E ℐ →
      isolatedBadBlocks (softBlockEdges E) X ∈ ℐ := by
    intro ℐ X hX
    unfold lightSoftStatusFamily softStatusFamily at hX
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).2
  have huniv_not_light : ∀ ℐ : Finset (Finset (Fin m ⊕ Fin m)),
      (Finset.univ : Finset (Fin m ⊕ Fin m)) ∉ lightSoftStatusFamily E ℐ := by
    intro ℐ hmem
    have hlt := hlight_of_mem hmem
    have hmatch : ∀ i : Fin m, (Sum.inl i, Sum.inr i) ∈ softBlockEdges E := by
      intro i
      exact Finset.mem_map.mpr ⟨(i, i), diagonal i, rfl⟩
    have h1 := expanderDefectsInStatus_empty (a:=a) (b:=b) (softBlockEdges E) hmatch
      qCost.positive (fun j => (rCost j).positive)
    rw [expanderStatusOf_empty qCost.positive (fun j => (rCost j).positive)] at h1
    rw [h1] at hlt
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hlt
    omega
  have hVar_of_T4 : ∀ {Xtra : Type} [Fintype Xtra] [DecidableEq Xtra]
      (goodExtra : Finset (Finset Xtra))
      (hT4 : countSecondMoment goodExtra (fun e : Finset Xtra => (e.card : ℝ))
        (countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))) ≤ (n:ℝ))
      (X : Finset (Fin m ⊕ Fin m)),
      2 * (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) +
        711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
          ((expanderWidths m a b v : ℝ))^2) +
        (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4 +
        countSecondMoment goodExtra (fun e : Finset Xtra => (e.card : ℝ))
          (countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))) ≤ (μL - μR)^2 / 102400 := by
    intro Xtra _ _ goodExtra hT4 X
    linarith only [hT1, hT2 X, hT3, hT4, hΔ2]
  have hcountMean_nonneg : ∀ (s : Finset (Finset (ExpanderVariables m a b q r)))
      (f : Finset (ExpanderVariables m a b q r) → ℝ),
      (∀ x ∈ s, 0 ≤ f x) → 0 ≤ countMean s f := by
    intro s f hf
    unfold countMean
    exact div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg _)
  have hμRnn : 0 ≤ μR := by
    rw [hμRdef]
    have h := (expanderVariableStatus_variance ((∅ : Finset (Fin m)).disjSum Finset.univ)
      (by omega : (14:ℕ) ≤ d/3) (by omega : (14:ℕ) ≤ d-d/3) qCost rCost).1
    rw [← h]
    exact hcountMean_nonneg _ _ (fun x _ => Nat.cast_nonneg _)
  have hdrift_mean_R : ∀ X ∈ lightSoftStatusFamily E (rightIndependentStatuses E),
      |expanderStatusMean (d/3) (d-d/3) q r (isolatedBadBlocks (softBlockEdges E) X) - μR| ≤
        (μL - μR) / 32 := by
    intro X hX
    have hbad := hisolated_of_mem hX
    unfold rightIndependentStatuses at hbad
    rw [Finset.mem_filter] at hbad
    obtain ⟨hindep, hphase⟩ := hbad
    unfold allIndependentStatuses at hindep
    rw [Finset.mem_filter] at hindep
    have hcard : 256 * (isolatedBadBlocks (softBlockEdges E) X).toLeft.card ≤ m := by
      have hsmall := independentStatus_small_side expands hindep.2
      unfold blockPhase at hphase
      omega
    have hsep := (expanderStatusMean_separation hd42 qCost rCost
      (isolatedBadBlocks (softBlockEdges E) X)).2.2 hphase hcard
    rw [← hμRdef, ← hμLdef] at hsep
    exact hsep
  have hdrift_mean_L : ∀ X ∈ lightSoftStatusFamily E (leftIndependentStatuses E),
      |expanderStatusMean (d/3) (d-d/3) q r (isolatedBadBlocks (softBlockEdges E) X) - μL| ≤
        (μL - μR) / 32 := by
    intro X hX
    have hbad := hisolated_of_mem hX
    unfold leftIndependentStatuses at hbad
    rw [Finset.mem_filter] at hbad
    obtain ⟨hindep, hphase⟩ := hbad
    unfold allIndependentStatuses at hindep
    rw [Finset.mem_filter] at hindep
    have hcard : 256 * (isolatedBadBlocks (softBlockEdges E) X).toRight.card ≤ m := by
      have hsmall := independentStatus_small_side expands hindep.2
      unfold blockPhase at hphase
      omega
    have hsep := (expanderStatusMean_separation hd42 qCost rCost
      (isolatedBadBlocks (softBlockEdges E) X)).2.1 hphase hcard
    rw [← hμRdef, ← hμLdef] at hsep
    exact hsep
  have hx_le : x ≤ n := by
    have h := xCard
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  have hT4split : countSecondMoment (Finset.univ : Finset (Finset (Fin x)))
      (fun e : Finset (Fin x) => (e.card : ℝ))
      (countMean (Finset.univ : Finset (Finset (Fin x)))
        (fun e : Finset (Fin x) => (e.card : ℝ))) ≤ (n:ℝ) := by
    rw [countVariance_univ_subsets, Fintype.card_fin]
    have hxle : (x:ℝ) ≤ (n:ℝ) := by exact_mod_cast hx_le
    linarith only [hxle]
  have hT4anch : countSecondMoment (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b)))
      (fun e : Finset (Fin (y+1) ⊕ Fin (a+b)) => (e.card : ℝ))
      (countMean (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b)))
        (fun e : Finset (Fin (y+1) ⊕ Fin (a+b)) => (e.card : ℝ))) ≤ (n:ℝ) := by
    have h := countVariance_nonempty_right_extension (V := Fin (y+1)) (d := a+b) (by omega)
    have hle : ((y+1 : ℕ):ℝ) + ((a+b : ℕ):ℝ) ≤ (n:ℝ) := by
      have hy := yCard
      simp only [Fintype.card_sum, Fintype.card_fin] at hy
      have hy' : y+1 + (a+b) ≤ n := by omega
      exact_mod_cast hy'
    refine le_trans h ?_
    simp only [Fintype.card_fin]
    push_cast at hle ⊢
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg _
    linarith only [hle, hn0]
  have hdriftLsplit : ∀ X ∈ lightSoftStatusFamily E (rightIndependentStatuses E),
      |softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (Finset.univ : Finset (Finset (Fin x))) X -
        (μR + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
          countMean (Finset.univ : Finset (Finset (Fin x)))
            (fun e : Finset (Fin x) => (e.card:ℝ)))| ≤ (μL - μR) / 32 := by
    intro X hX
    have heq : softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
        (Finset.univ : Finset (Finset (Fin x))) X -
        (μR + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
          countMean (Finset.univ : Finset (Finset (Fin x)))
            (fun e : Finset (Fin x) => (e.card:ℝ))) =
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X) - μR := by
      unfold softYMean
      ring
    rw [heq]
    exact hdrift_mean_R X hX
  have hdriftRsplit : ∀ X ∈ lightSoftStatusFamily E (leftIndependentStatuses E),
      |softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (Finset.univ : Finset (Finset (Fin x))) X -
        (μL + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
          countMean (Finset.univ : Finset (Finset (Fin x)))
            (fun e : Finset (Fin x) => (e.card:ℝ)))| ≤ (μL - μR) / 32 := by
    intro X hX
    have heq : softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
        (Finset.univ : Finset (Finset (Fin x))) X -
        (μL + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
          countMean (Finset.univ : Finset (Finset (Fin x)))
            (fun e : Finset (Fin x) => (e.card:ℝ))) =
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X) - μL := by
      unfold softYMean
      ring
    rw [heq]
    exact hdrift_mean_L X hX
  have hdriftLanchor : ∀ X ∈ lightSoftStatusFamily E (rightIndependentStatuses E),
      |softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
          (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b))) X -
        (μR + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
          countMean (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b)))
            (fun e : Finset (Fin (y+1) ⊕ Fin (a+b)) => (e.card:ℝ)))| ≤ (μL - μR) / 32 := by
    intro X hX
    have heq : softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
        (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b))) X -
        (μR + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
          countMean (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b)))
            (fun e : Finset (Fin (y+1) ⊕ Fin (a+b)) => (e.card:ℝ))) =
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X) - μR := by
      unfold softYMean
      ring
    rw [heq]
    exact hdrift_mean_R X hX
  have hdriftRanchor : ∀ X ∈ lightSoftStatusFamily E (leftIndependentStatuses E),
      |softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
          (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b))) X -
        (μL + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
          countMean (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b)))
            (fun e : Finset (Fin (y+1) ⊕ Fin (a+b)) => (e.card:ℝ)))| ≤ (μL - μR) / 32 := by
    intro X hX
    have heq : softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
        (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b))) X -
        (μL + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
          countMean (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b)))
            (fun e : Finset (Fin (y+1) ⊕ Fin (a+b)) => (e.card:ℝ))) =
        expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X) - μL := by
      unfold softYMean
      ring
    rw [heq]
    exact hdrift_mean_L X hX
  have hμnn_split : 0 ≤ μR + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
      countMean (Finset.univ : Finset (Finset (Fin x)))
        (fun e : Finset (Fin x) => (e.card:ℝ)) := by
    apply add_nonneg (add_nonneg hμRnn (by positivity))
    unfold countMean
    exact div_nonneg (Finset.sum_nonneg fun e _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hμnn_anchor : 0 ≤ μR + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
      countMean (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b)))
        (fun e : Finset (Fin (y+1) ⊕ Fin (a+b)) => (e.card:ℝ)) := by
    apply add_nonneg (add_nonneg hμRnn (by positivity))
    unfold countMean
    exact div_nonneg (Finset.sum_nonneg fun e _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨d, m, q, r, E, x, y, cutoff, ⟨xCard, ?_, xConn, ?_⟩, ?_⟩
  · exact Eq.mp (congrArg (HasMinimumDegree (paddedExpanderSplit (a:=a) (b:=b) (q:=q)
      (r:=r) (t:=48) (E:=E) x)) widths) xDegree
  · have h := ordinarySplit_not_unimodal_of_softWindows (P:=Fin x) (D:=d) (M:=m)
      (μ:=μR + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
        countMean (Finset.univ : Finset (Finset (Fin x))) (fun e : Finset (Fin x) => (e.card:ℝ)))
      (ν:=μL + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
        countMean (Finset.univ : Finset (Finset (Fin x))) (fun e : Finset (Fin x) => (e.card:ℝ)))
      (Δ:=μL - μR)
      hwidth14 hnum_le hqpos hwidth_d
      (lightSoftStatusFamily E (rightIndependentStatuses E))
      (lightSoftStatusFamily E (leftIndependentStatuses E))
      (by omega) hmpos hμnn_split (by linarith only [hSum100, h64]) hSum100
      (by linarith only [hSum100]) (fun X hX => hlight_of_mem hX)
      (fun X hX => hlight_of_mem hX) hedgeBudget hdriftLsplit hdriftRsplit
      (fun X _ => hVar_of_T4 (Finset.univ : Finset (Finset (Fin x))) hT4split X)
      (fun X _ => hVar_of_T4 (Finset.univ : Finset (Finset (Fin x))) hT4split X)
      hmassR0 hmassL0 qCost.positive (fun j => (rCost j).positive)
      (huniv_not_light _) (huniv_not_light _)
    rw [xCard] at h
    exact h
  · have h := ordinaryAnchor_prism_of_softWindows (P:=Fin (y+1)) (A:=Fin (a+b))
      (D:=d) (M:=m)
      (μ:=μR + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
        countMean (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b)))
          (fun e : Finset (Fin (y+1) ⊕ Fin (a+b)) => (e.card:ℝ)))
      (ν:=μL + (Fintype.card (ExpanderClauses E q r 48):ℝ)/2 +
        countMean (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b)))
          (fun e : Finset (Fin (y+1) ⊕ Fin (a+b)) => (e.card:ℝ)))
      (Δ:=μL - μR)
      hwidth14 hnum_le hqpos hwidth_d
      (lightSoftStatusFamily E (rightIndependentStatuses E))
      (lightSoftStatusFamily E (leftIndependentStatuses E))
      (by omega) hmpos hμnn_anchor (by linarith only [hSum100, h64]) hSum100
      (by linarith only [hSum100]) (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; omega)
      (fun X hX => hlight_of_mem hX) (fun X hX => hlight_of_mem hX) hedgeBudget
      hdriftLanchor hdriftRanchor
      (fun X _ => hVar_of_T4 (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b))) hT4anch X)
      (fun X _ => hVar_of_T4 (anchorGoodExtra (P:=Fin (y+1)) (A:=Fin (a+b))) hT4anch X)
      hmassR0 hmassL0 qCost.positive (fun j => (rCost j).positive)
      (huniv_not_light _) (huniv_not_light _)
    dsimp only at h
    rw [Fintype.card_prod, Fintype.card_bool, yCard] at h
    exact ⟨⟨yCard, Eq.mp (congrArg (HasMinimumDegree (paddedExpanderBipartite (a:=a) (b:=b) (q:=q)
      (r:=r) (t:=48) (E:=E) y)) widths) yDegree, yConn, h.1⟩,h.2⟩

/-- At every sufficiently large target order, both padded realizations
have a strict valley at the lower logarithmic degree cutoff. -/
theorem exists_ordinaryDomination_lower_witnesses :
    ∃ offset : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ (d m q : ℕ) (r : Fin m → ℕ)
      (E : Finset (Fin m × Fin m)) (x y : ℕ),
      (1/2 * Real.logb 2 n + Real.logb 2 (Real.logb 2 n) - offset < (d:ℝ)) ∧
      OrdinaryCounterexample (paddedExpanderSplit
        (a:=d/3) (b:=d-d/3) (q:=q) (r:=r) (t:=48) (E:=E) x) n d ∧
      OrdinaryCounterexample (paddedExpanderBipartite
        (a:=d/3) (b:=d-d/3) (q:=q) (r:=r) (t:=48) (E:=E) y) n d := by
  obtain ⟨offset, N, h⟩ := exists_ordinary_and_prism_witnesses
  refine ⟨offset,N,fun n hn => ?_⟩
  obtain ⟨d,m,q,r,E,x,y,cutoff,hs,hb,_⟩ := h n hn
  exact ⟨d,m,q,r,E,x,y,cutoff,hs,hb⟩

end DominationUnimodality
