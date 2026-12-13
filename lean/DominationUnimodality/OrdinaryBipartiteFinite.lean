module

public import DominationUnimodality.CyclicOrdinaryTransfer
public import DominationUnimodality.CyclicWitness
public meta import DominationUnimodality.CyclicOrdinaryTransfer
public meta import DominationUnimodality.FiniteCertificate
public meta import DominationUnimodality.IntegerCertificate
public meta import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public meta import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public meta import Mathlib.Data.Finset.Basic
public meta import Mathlib.Data.Matrix.Basic
public meta import Mathlib.Data.Nat.Choose.Basic
public meta import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite certificate for ordinary domination in the bipartite cyclic
witness. The ordinary split weight decomposition is multiplied by the
anchor factor `(1 + X) * (1 + X)^(b+1) - (1 + X) + X = (1 + X)^(b+2) - 1`
in factored form, and the two correction terms are bounded by the peak
binomial coefficient and by the uncovered-selection bound. -/

@[expose] public section

open Finset Polynomial
set_option synthInstance.maxSize 512

namespace DominationUnimodality

/-- A sum of weighted terms times a fixed polynomial has a scaled
coefficient bound at the middle rank. Terms with at least `h` free choices
contribute at most the binomial peak times their mass. Each other term
contributes at most `K.eval 1 * 2^h`. -/
theorem coeff_weight_sum_mul_le {α : Type*} (S : Finset α)
    (degree choices : α → ℕ) (K : ℕ[X]) (h k : ℕ) :
    2 ^ h * (∑ s ∈ S, (X : ℕ[X]) ^ (degree s) * (1 + X) ^ (choices s) * K).coeff k ≤
      h.choose (h / 2) * (∑ s ∈ S, (X : ℕ[X]) ^ (degree s) * (1 + X) ^ (choices s) * K).eval 1 +
        S.card * (K.eval 1 * (2 ^ h * 2 ^ h)) := by
  let term (s : α) : ℕ[X] := (X : ℕ[X]) ^ (degree s) * (1 + X) ^ (choices s) * K
  change 2 ^ h * (∑ s ∈ S, term s).coeff k ≤
    h.choose (h / 2) * (∑ s ∈ S, term s).eval 1 + S.card * (K.eval 1 * (2 ^ h * 2 ^ h))
  have step (s : α) : 2 ^ h * (term s).coeff k ≤
      h.choose (h / 2) * (term s).eval 1 + K.eval 1 * (2 ^ h * 2 ^ h) := by
    have mass : (term s).eval 1 = 2 ^ (choices s) * K.eval 1 := by
      simp [term, eval_mul, eval_add, eval_pow]
    by_cases enough : h ≤ choices s
    · let base : ℕ[X] := (X : ℕ[X]) ^ (degree s) * (1 + X) ^ (choices s - h) * K
      have factor : term s = base * (1 + X) ^ h := by
        show (X : ℕ[X]) ^ (degree s) * (1 + X) ^ (choices s) * K =
          ((X : ℕ[X]) ^ (degree s) * (1 + X) ^ (choices s - h) * K) * (1 + X) ^ h
        calc (X : ℕ[X]) ^ (degree s) * (1 + X) ^ (choices s) * K
            = (X : ℕ[X]) ^ (degree s) * ((1 + X) ^ (choices s - h) * (1 + X) ^ h) * K := by
              rw [← pow_add, Nat.sub_add_cancel enough]
          _ = ((X : ℕ[X]) ^ (degree s) * (1 + X) ^ (choices s - h) * K) * (1 + X) ^ h := by
              ring
      have scaled := Nat.mul_le_mul_left (2 ^ h) (coeff_mul_binomial_le base h k)
      rw [← factor] at scaled
      have scaledMass : 2 ^ h * base.eval 1 = (term s).eval 1 := by
        rw [factor]
        simp [eval_mul, eval_pow, eval_add, mul_comm]
      calc 2 ^ h * (term s).coeff k ≤ 2 ^ h * (base.eval 1 * h.choose (h / 2)) := scaled
        _ = h.choose (h / 2) * (term s).eval 1 := by rw [← scaledMass]; ring
        _ ≤ h.choose (h / 2) * (term s).eval 1 + K.eval 1 * (2 ^ h * 2 ^ h) :=
          Nat.le_add_right _ _
    · have point := coeff_mul_binomial_le (term s) 0 k
      simp only [pow_zero, mul_one, Nat.zero_div, Nat.choose_zero_right] at point
      have bound : (term s).coeff k ≤ 2 ^ h * K.eval 1 := by
        refine point.trans ?_
        rw [mass]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      calc 2 ^ h * (term s).coeff k ≤ 2 ^ h * (2 ^ h * K.eval 1) :=
            Nat.mul_le_mul_left _ bound
        _ = K.eval 1 * (2 ^ h * 2 ^ h) := by ring
        _ ≤ h.choose (h / 2) * (term s).eval 1 + K.eval 1 * (2 ^ h * 2 ^ h) :=
          Nat.le_add_left _ _
  calc 2 ^ h * (∑ s ∈ S, term s).coeff k
      = ∑ s ∈ S, 2 ^ h * (term s).coeff k := by rw [finsetSum_coeff, mul_sum]
    _ ≤ ∑ s ∈ S, (h.choose (h / 2) * (term s).eval 1 + K.eval 1 * (2 ^ h * 2 ^ h)) :=
      sum_le_sum fun s _ => step s
    _ = h.choose (h / 2) * (∑ s ∈ S, term s).eval 1 +
        S.card * (K.eval 1 * (2 ^ h * 2 ^ h)) := by
      simp [sum_add_distrib, ← mul_sum, eval_finsetSum]

/-- Pure count for the ordinary bipartite witness: the anchored pure terms
with `C + 1` free clause and dummy choices, plus the shifted pure terms
from the anchor-free case. -/
def generalOrdinaryBipartitePureCount (m p q b k : ℕ) : ℕ :=
  (∑ t ∈ Finset.Icc 1 (b + 1), (b + 1).choose t *
    generalPureCount m p q b (2 * m * p * q + 1) (k - t)) +
  generalPureCount m p q b (2 * m * p * q) (k - 1)

/-- The general-width ordinary bipartite comparison: pure counts scaled by
`2 ^ (C/2) * 2 ^ (2 * min p q)`, with the residual, overlap, discard, and
uncovered bounds. -/
def generalOrdinaryBipartiteComparison (m p q b i j k : ℕ) : Prop :=
  (2 ^ ((2 * m * p * q) / 2) * 2 ^ (2 * min p q)) *
      generalOrdinaryBipartitePureCount m p q b j +
    2 ^ (2 * min p q) * (((2 * m * p * q) / 2).choose (((2 * m * p * q) / 2) / 2) *
        generalOrdinaryResidualCount m p q b * (2 ^ (b + 2) - 1) +
      2 ^ (m * (p + b * q)) * (2 ^ (b + 2) - 1) *
        (2 ^ ((2 * m * p * q) / 2) * 2 ^ ((2 * m * p * q) / 2))) +
    (2 ^ ((2 * m * p * q) / 2) * 2 ^ (2 * min p q)) *
      ((2 ^ b - 1) ^ (m * q) * (2 ^ (b + 2) - 1) * (2 * m * p * q).choose ((2 * m * p * q) / 2)) +
    (2 ^ ((2 * m * p * q) / 2) * 2 ^ (2 * min p q)) * 2 ^ (b + 1) +
    2 ^ ((2 * m * p * q) / 2) * (m * (p + b * q)) *
      Matrix.trace (cyclicOrdinaryCountMatrix p q b ^ m) <
  (2 ^ ((2 * m * p * q) / 2) * 2 ^ (2 * min p q)) *
    min (generalOrdinaryBipartitePureCount m p q b i)
      (generalOrdinaryBipartitePureCount m p q b k)

/-- The exact integer comparison at general bundle width handles the
ordinary bipartite cyclic witness. -/
theorem generalCyclicOrdinaryBipartite_certificate (n p q b : ℕ)
    (leftBundles : 0 < p) (rightBundles : 0 < q) {i j k : ℕ}
    (orders : i < j ∧ j < k)
    (lower : (n + 1) * p + (b + 1) ≤ i ∧ b * ((n + 1) * q) + (b + 1) ≤ i)
    (upper : k ≤ (n + 1) * p + (2 * (n + 1) * p * q + 1))
    (checked : generalOrdinaryBipartiteComparison (n + 1) p q b i j k) :
    let a := (dominationPolynomial (cyclicBipartiteGraph (n + 1) p q b) true).coeff
    a j < min (a i) (a k) := by
  classical
  let m := n + 1
  let C := 2 * m * p * q
  let h := C / 2
  let d := 2 * min p q
  let scale := 2 ^ h * 2 ^ d
  let V := CyclicVariable m p q b
  let N := cyclicNeighborhood (m := m) (p := p) (q := q) (b := b)
  let L : Finset V → Prop := cyclicPureLeft
  let R : Finset V → Prop := cyclicPureRight
  let extra := (univ : Finset (Finset V)).filter (fun s => ¬ L s ∧ ¬ R s)
  let f (s : Finset V) := (forcedClauses cyclicNeighborhood s).card
  let weight (s : Finset V) : ℕ[X] := X ^ (s.card + f s) * (1 + X) ^ (C - f s)
  let residual := ∑ s ∈ extra, weight s
  let l := rankPolynomial L
  let r := rankPolynomial R
  let overlap := rankPolynomial (fun s => L s ∧ R s)
  let bin : ℕ[X] := (1 + X) ^ C
  let splitOrd := dominationPolynomial (cyclicSplitGraph m p q b) true
  let bipOrd := dominationPolynomial (cyclicBipartiteGraph (n + 1) p q b) true
  let Anch : ℕ[X] := rankPolynomial (fun s : Finset (Fin (b + 1)) => s.Nonempty)
  let K : ℕ[X] := (1 + X) * Anch + X
  let discard : ℕ[X] := X ^ C *
    rankPolynomial (fun s : Finset (Fin (b + 1)) => s.Nonempty ∧ s ≠ univ)
  let U : ℕ[X] := ordinarySplitUncoveredPolynomial N
  have mainWeight : splitOrd = ∑ s : Finset V, weight s := by
    change dominationPolynomial (splitClauseGraph
      (cyclicNeighborhood (m := m) (p := p) (q := q) (b := b))) true = _
    rw [ordinaryDominationPolynomial_splitClauseGraph _
      (cyclicNeighborhood_covers leftBundles rightBundles)]
    have count : Fintype.card (CyclicClause m p q) = C := by
      simp [C, CyclicClause, Fintype.card_prod]
      ring
    rw [count]
  have clear_weight (U' : Finset V → Prop) [DecidablePred U']
      (valid : ∀ s, U' s → satisfiesClauses cyclicNeighborhood s) :
      (∑ s ∈ univ.filter U', weight s) = rankPolynomial U' * bin := by
    rw [rankPolynomial, sum_mul]
    refine sum_congr rfl fun s hs => ?_
    have none : forcedClauses cyclicNeighborhood s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨v, hv, hn⟩ := valid s (mem_filter.mp hs).2 c
      exact disjoint_left.mp (mem_filter.mp hc).2 hv hn
    simp [weight, f, none, bin]
  have part : splitOrd + overlap * bin = l * bin + r * bin + residual := by
    rw [mainWeight, ← clear_weight (fun s => L s ∧ R s) (fun _ h => cyclicPureLeft_valid h.1),
      ← clear_weight L (fun _ h => cyclicPureLeft_valid h),
      ← clear_weight R (fun _ h => cyclicPureRight_valid h)]
    simp only [residual, extra, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases hL : L s <;> by_cases hR : R s <;> simp [hL, hR]
  have bipEq : bipOrd + discard + U * X = splitOrd * K :=
    ordinaryDominationPolynomial_cyclicBipartiteWithUncovered n p q b
      leftBundles rightBundles
  have evalL : l.eval 1 = 2 ^ (b * (m * q)) := by
    rw [show l = _ from rankPolynomial_cyclicPureLeft_general m p q b]
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, one_pow, one_mul]
  have evalR : r.eval 1 = 2 ^ (m * p) * (2 ^ b - 1) ^ (m * q) := by
    rw [show r = _ from rankPolynomial_cyclicPureRight_general m p q b]
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one,
      eval_rankPolynomial_nonempty_fin]
  have evalOverlap : overlap.eval 1 = (2 ^ b - 1) ^ (m * q) := by
    rw [show overlap = _ from rankPolynomial_cyclicPureOverlap_general m p q b]
    simp only [eval_mul, eval_pow, eval_X, one_pow, one_mul,
      eval_rankPolynomial_nonempty_fin]
  have evalBin : bin.eval 1 = 2 ^ C := by simp [bin, eval_pow, eval_add]
  have evalResidual : residual.eval 1 = generalOrdinaryResidualCount m p q b := by
    have mass := congrArg (Polynomial.eval 1) part
    simp only [eval_add, eval_mul, evalL, evalR, evalBin, evalOverlap] at mass
    change (dominationPolynomial (cyclicSplitGraph (n + 1) p q b) true).eval 1 + _ = _ at mass
    rw [eval_ordinaryDominationPolynomial_cyclicSplit n p q b leftBundles rightBundles] at mass
    dsimp only [generalOrdinaryResidualCount]
    rw [Nat.add_mul (2 ^ (b * (m * q))) (2 ^ (m * p) * (2 ^ b - 1) ^ (m * q)) (2 ^ C)]
    exact Nat.eq_sub_of_add_eq' mass.symm
  have evalAnch : Anch.eval 1 = 2 ^ (b + 1) - 1 :=
    eval_rankPolynomial_nonempty_fin (b + 1)
  have evalK : K.eval 1 = 2 ^ (b + 2) - 1 := by
    have e : K = (1 + X) * Anch + X := rfl
    rw [e]
    simp only [eval_add, eval_mul, eval_add, eval_one, eval_X, evalAnch]
    have h2 : (2 : ℕ) ^ (b + 2) = 2 * 2 ^ (b + 1) := by rw [pow_succ]; ring
    have h1 : 0 < (2 : ℕ) ^ (b + 1) := by positivity
    omega
  have hpure (C' u' : ℕ) (h1 : m * p ≤ u') (h2 : u' ≤ m * p + C') :
      (l * (1 + X) ^ C').coeff u' + (r * (1 + X) ^ C').coeff u' =
        generalPureCount m p q b C' u' := by
    rw [generalPureCount_eq m p q b C' u' h1 h2,
      show l = _ from rankPolynomial_cyclicPureLeft_general m p q b,
      show r = _ from rankPolynomial_cyclicPureRight_general m p q b,
      show ((1 + X : ℕ[X]) ^ (m * p)
          * (rankPolynomial (fun s : Finset (Fin b) => s.Nonempty)) ^ (m * q)) * (1 + X) ^ C'
        = ((rankPolynomial (fun s : Finset (Fin b) => s.Nonempty)) ^ (m * q))
          * (1 + X) ^ (m * p) * (1 + X) ^ C' from by ring]
  have pureKcoeff (u : ℕ) (lo : i ≤ u) (hi : u ≤ k) :
      ((l * bin) * K).coeff u + ((r * bin) * K).coeff u =
        generalOrdinaryBipartitePureCount m p q b u := by
    have hfactor (Q : ℕ[X]) : (Q * bin) * K = Q * (1 + X) ^ (C + 1) * Anch + (Q * bin) * X := by
      have eK : K = (1 + X) * Anch + X := rfl
      have ebin : bin = (1 + X) ^ C := rfl
      rw [eK, ebin, mul_add]
      congr 1
      rw [pow_succ]
      ring
    have hdu : b + 1 ≤ u := by omega
    have hx (Q : ℕ[X]) : ((Q * bin) * X).coeff u = (Q * bin).coeff (u - 1) := by
      rw [← pow_one (X : ℕ[X]), coeff_mul_X_pow', ite_eq_left (show 1 ≤ u by omega)]
    have e1 : ((l * bin) * K).coeff u =
        (∑ t ∈ Finset.Icc 1 (b + 1), (b + 1).choose t * (l * (1 + X) ^ (C + 1)).coeff (u - t)) +
          (l * bin).coeff (u - 1) := by
      rw [hfactor l, coeff_add, coeff_mul_anchored_general l (b + 1) (C + 1) u hdu, hx l]
    have e2 : ((r * bin) * K).coeff u =
        (∑ t ∈ Finset.Icc 1 (b + 1), (b + 1).choose t * (r * (1 + X) ^ (C + 1)).coeff (u - t)) +
          (r * bin).coeff (u - 1) := by
      rw [hfactor r, coeff_add, coeff_mul_anchored_general r (b + 1) (C + 1) u hdu, hx r]
    have hsum : (∑ t ∈ Finset.Icc 1 (b + 1), (b + 1).choose t *
          (l * (1 + X) ^ (C + 1)).coeff (u - t)) +
        (∑ t ∈ Finset.Icc 1 (b + 1), (b + 1).choose t *
          (r * (1 + X) ^ (C + 1)).coeff (u - t)) =
        ∑ t ∈ Finset.Icc 1 (b + 1), (b + 1).choose t *
          generalPureCount m p q b (2 * m * p * q + 1) (u - t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.mem_Icc] at ht
      have ht1 : m * p ≤ u - t := by
        show (n + 1) * p ≤ u - t
        omega
      have ht2 : u - t ≤ m * p + (2 * m * p * q + 1) := by
        show u - t ≤ (n + 1) * p + (2 * (n + 1) * p * q + 1)
        omega
      rw [← hpure (2 * m * p * q + 1) (u - t) ht1 ht2]
      ring
    have hlast : (l * bin).coeff (u - 1) + (r * bin).coeff (u - 1) =
        generalPureCount m p q b (2 * m * p * q) (u - 1) := by
      have h1 : m * p ≤ u - 1 := by
        show (n + 1) * p ≤ u - 1
        omega
      have h2 : u - 1 ≤ m * p + (2 * m * p * q) := by
        show u - 1 ≤ (n + 1) * p + 2 * (n + 1) * p * q
        omega
      have := hpure (2 * m * p * q) (u - 1) h1 h2
      have ebin : bin = (1 + X) ^ C := rfl
      rw [ebin]
      exact this
    rw [e1, e2]
    dsimp only [generalOrdinaryBipartitePureCount]
    rw [← hlast, ← hsum]
    ring
  have countExtra : extra.card ≤ 2 ^ (m * (p + b * q)) := by
    have count : Fintype.card V = m * (p + b * q) := by
      simp [V, CyclicVariable, Fintype.card_sum, Fintype.card_prod]
      ring
    have bound := card_le_univ extra
    rwa [Fintype.card_finset, count] at bound
  have residBound : scale * (residual * K).coeff j ≤
      2 ^ d * (h.choose (h / 2) * generalOrdinaryResidualCount m p q b * (2 ^ (b + 2) - 1) +
        2 ^ (m * (p + b * q)) * (2 ^ (b + 2) - 1) * (2 ^ h * 2 ^ h)) := by
    have hresid := coeff_weight_sum_mul_le extra (fun s => s.card + f s)
      (fun s => C - f s) K h j
    rw [← Finset.sum_mul] at hresid
    change 2 ^ h * (residual * K).coeff j ≤
      h.choose (h / 2) * (residual * K).eval 1 + extra.card * (K.eval 1 * (2 ^ h * 2 ^ h)) at hresid
    rw [eval_mul, evalResidual, evalK] at hresid
    have h2 := Nat.mul_le_mul_left (2 ^ d) hresid
    calc scale * (residual * K).coeff j
        = 2 ^ d * (2 ^ h * (residual * K).coeff j) := by
          rw [show scale = 2 ^ h * 2 ^ d from rfl]; ring
      _ ≤ 2 ^ d * (h.choose (h / 2) * (generalOrdinaryResidualCount m p q b * (2 ^ (b + 2) - 1)) +
          extra.card * ((2 ^ (b + 2) - 1) * (2 ^ h * 2 ^ h))) := h2
      _ ≤ 2 ^ d * (h.choose (h / 2) * generalOrdinaryResidualCount m p q b * (2 ^ (b + 2) - 1) +
          2 ^ (m * (p + b * q)) * (2 ^ (b + 2) - 1) * (2 ^ h * 2 ^ h)) := by
          refine Nat.mul_le_mul_left _ (Nat.add_le_add ?_ ?_)
          · exact le_of_eq (by ring)
          · calc extra.card * ((2 ^ (b + 2) - 1) * (2 ^ h * 2 ^ h))
                ≤ 2 ^ (m * (p + b * q)) * ((2 ^ (b + 2) - 1) * (2 ^ h * 2 ^ h)) :=
                  Nat.mul_le_mul_right _ countExtra
              _ = 2 ^ (m * (p + b * q)) * (2 ^ (b + 2) - 1) * (2 ^ h * 2 ^ h) := by ring
  have overlap_bound (u : ℕ) : scale * ((overlap * bin) * K).coeff u ≤
      scale * ((2 ^ b - 1) ^ (m * q) * (2 ^ (b + 2) - 1) * C.choose (C / 2)) := by
    have h1 := coeff_mul_binomial_le (overlap * K) C u
    rw [eval_mul, evalOverlap, evalK] at h1
    have e : (overlap * bin) * K = (overlap * K) * bin := by
      rw [show bin = (1 + X) ^ C from rfl]; ring
    rw [e]
    exact Nat.mul_le_mul_left _ h1
  have discard_bound (u : ℕ) : scale * discard.coeff u ≤ scale * 2 ^ (b + 1) := by
    refine Nat.mul_le_mul_left _ ?_
    have h1 := coeff_mul_binomial_le discard 0 u
    simp only [pow_zero, mul_one, Nat.zero_div, Nat.choose_zero_right] at h1
    have hproper : (rankPolynomial
        (fun s : Finset (Fin (b + 1)) => s.Nonempty ∧ s ≠ univ)).eval 1 ≤ 2 ^ (b + 1) := by
      have h := rankPolynomial_anchor_proper_add (A := Fin (b + 1))
      have hev := congrArg (Polynomial.eval 1) h
      simp only [eval_add, eval_one, eval_pow, eval_X, Fintype.card_fin,
        show (1 : ℕ) + 1 = 2 from rfl, one_pow] at hev
      omega
    have hev : discard.eval 1 ≤ 2 ^ (b + 1) := by
      have e : discard = X ^ C *
          rankPolynomial (fun s : Finset (Fin (b + 1)) => s.Nonempty ∧ s ≠ univ) := rfl
      rw [e]
      simp only [eval_mul, eval_pow, eval_X, one_pow, one_mul]
      exact hproper
    omega
  have ux_bound (u : ℕ) : scale * (U * X).coeff u ≤
      2 ^ h * (m * (p + b * q)) * Matrix.trace (cyclicOrdinaryCountMatrix p q b ^ m) := by
    have h1 := coeff_ordinarySplitUncovered_le N d u (fun v => cyclicIncidentClauses_card_ge v)
    have hcard : Fintype.card V = m * (p + b * q) := by
      simp [V, CyclicVariable, Fintype.card_sum, Fintype.card_prod]
      ring
    rw [hcard] at h1
    have hev : (dominationPolynomial (splitClauseGraph N) true).eval 1 =
        Matrix.trace (cyclicOrdinaryCountMatrix p q b ^ m) :=
      eval_ordinaryDominationPolynomial_cyclicSplit n p q b leftBundles rightBundles
    rw [hev] at h1
    calc scale * (U * X).coeff u = 2 ^ h * (2 ^ d * (U * X).coeff u) := by
          rw [show scale = 2 ^ h * 2 ^ d from rfl, mul_assoc]
      _ ≤ 2 ^ h * ((m * (p + b * q)) * Matrix.trace (cyclicOrdinaryCountMatrix p q b ^ m)) :=
          Nat.mul_le_mul_left _ h1
      _ = 2 ^ h * (m * (p + b * q)) * Matrix.trace (cyclicOrdinaryCountMatrix p q b ^ m) := by
          ring
  have polyEq : bipOrd + discard + U * X + (overlap * bin) * K =
      (l * bin) * K + (r * bin) * K + residual * K := by
    have partK : splitOrd * K + (overlap * bin) * K =
        (l * bin) * K + (r * bin) * K + residual * K := by
      have h := congrArg (fun P : ℕ[X] => P * K) part
      simpa only [add_mul] using h
    rw [← partK, ← bipEq]
  have compare (u : ℕ) (lo : i ≤ u) (hi : u ≤ k) :
      scale * bipOrd.coeff u + scale * discard.coeff u + scale * (U * X).coeff u +
        scale * ((overlap * bin) * K).coeff u =
      scale * generalOrdinaryBipartitePureCount m p q b u +
        scale * (residual * K).coeff u := by
    have rank := congrArg (fun P : ℕ[X] => P.coeff u) polyEq
    simp only [coeff_add] at rank
    rw [pureKcoeff u lo hi] at rank
    have scaled := congrArg (fun x => scale * x) rank
    rwa [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add] at scaled
  have hscale : 0 < scale := by
    show 0 < 2 ^ h * 2 ^ d
    positivity
  change scale * generalOrdinaryBipartitePureCount m p q b j +
      2 ^ d * (h.choose (h / 2) * generalOrdinaryResidualCount m p q b * (2 ^ (b + 2) - 1) +
        2 ^ (m * (p + b * q)) * (2 ^ (b + 2) - 1) * (2 ^ h * 2 ^ h)) +
      scale * ((2 ^ b - 1) ^ (m * q) * (2 ^ (b + 2) - 1) * C.choose (C / 2)) +
      scale * 2 ^ (b + 1) +
      2 ^ h * (m * (p + b * q)) * Matrix.trace (cyclicOrdinaryCountMatrix p q b ^ m) <
    scale * min (generalOrdinaryBipartitePureCount m p q b i)
      (generalOrdinaryBipartitePureCount m p q b k) at checked
  rw [mul_min] at checked
  obtain ⟨left, right⟩ := lt_min_iff.mp checked
  have midpoint := compare j orders.1.le orders.2.le
  change bipOrd.coeff j < min (bipOrd.coeff i) (bipOrd.coeff k)
  refine lt_min ?_ ?_
  · have first := compare i le_rfl (orders.1.trans orders.2).le
    have o1 := overlap_bound i
    have d1 := discard_bound i
    have u1 := ux_bound i
    exact (Nat.mul_lt_mul_left hscale).mp (by omega)
  · have last := compare k (orders.1.trans orders.2).le le_rfl
    have o1 := overlap_bound k
    have d1 := discard_bound k
    have u1 := ux_bound k
    exact (Nat.mul_lt_mul_left hscale).mp (by omega)

private theorem trace_pow_le_mul_bip {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℕ) (scale : ℕ)
    (bound : ∀ i j, A i j ≤ scale * B i j) (m : ℕ) :
    Matrix.trace (A ^ m) ≤ scale ^ m * Matrix.trace (B ^ m) := by
  have powers (r : ℕ) (i j : Fin d) : (A ^ r) i j ≤ scale ^ r * (B ^ r) i j := by
    induction r generalizing i j with
    | zero => simp
    | succ r ih =>
      rw [pow_succ A, pow_succ B, Matrix.mul_apply, Matrix.mul_apply, mul_sum]
      apply sum_le_sum
      intro k _
      calc
        _ ≤ (scale ^ r * (B ^ r) i k) * (scale * B k j) := Nat.mul_le_mul (ih i k) (bound k j)
        _ = _ := by rw [pow_succ scale]; ring
  unfold Matrix.trace
  rw [mul_sum]
  exact sum_le_sum fun i _ => powers m i i

private abbrev StoredNatMatrixBip (d : ℕ) := Vector (Vector ℕ d) d

private def storeNatMatrixBip {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) : StoredNatMatrixBip d :=
  Vector.ofFn (fun i => Vector.ofFn (M i))

private def readNatMatrixBip {d : ℕ} (rows : StoredNatMatrixBip d) : Matrix (Fin d) (Fin d) ℕ :=
  fun i j => rows[i.val][j.val]

private theorem readNatMatrixBip_store {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) :
    readNatMatrixBip (storeNatMatrixBip M) = M := by
  ext i j
  simp [readNatMatrixBip, storeNatMatrixBip]

@[noinline] private def mulStoredNatMatrixBip {d : ℕ} (A B : StoredNatMatrixBip d) :
    StoredNatMatrixBip d :=
  storeNatMatrixBip (readNatMatrixBip A * readNatMatrixBip B)

private def cachedNatMatrixPowBip {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (m : ℕ) :
    Matrix (Fin d) (Fin d) ℕ :=
  let base := storeNatMatrixBip M
  readNatMatrixBip (Nat.rec (storeNatMatrixBip 1)
    (fun _ result => mulStoredNatMatrixBip result base) m)

private theorem cachedNatMatrixPowBip_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (m : ℕ) :
    cachedNatMatrixPowBip M m = M ^ m := by
  induction m with
  | zero => exact readNatMatrixBip_store 1
  | succ m ih =>
    change readNatMatrixBip (storeNatMatrixBip
      (cachedNatMatrixPowBip M m * readNatMatrixBip (storeNatMatrixBip M))) = M ^ (m + 1)
    rw [readNatMatrixBip_store, readNatMatrixBip_store, ih, pow_succ]

private def roundedOrdinaryMatrixBip (p q shift : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℕ :=
  fun i j => cyclicOrdinaryCountMatrix p q 2 i j / 2 ^ shift + 1

private def ordinaryBipartiteTraceUpper (p q m shift : ℕ) : ℕ :=
  2 ^ (shift * m) * Matrix.trace (cachedNatMatrixPowBip (roundedOrdinaryMatrixBip p q shift) m)

private theorem ordinaryBipartiteTraceUpper_ge (p q m shift : ℕ) :
    Matrix.trace (cyclicOrdinaryCountMatrix p q 2 ^ m) ≤
      ordinaryBipartiteTraceUpper p q m shift := by
  dsimp only [ordinaryBipartiteTraceUpper]
  rw [cachedNatMatrixPowBip_eq, pow_mul (2 : ℕ) shift m]
  exact trace_pow_le_mul_bip _ _ _ (fun i j => (Nat.lt_mul_div_succ
    (cyclicOrdinaryCountMatrix p q 2 i j) (by positivity : 0 < 2 ^ shift)).le) _

private def ordinaryBipartiteResidualUpper (m p q shift : ℕ) : ℕ :=
  ordinaryBipartiteTraceUpper p q m shift + (2 ^ 2 - 1) ^ (m * q) * 2 ^ (2 * m * p * q)
    - (2 ^ (2 * (m * q)) + 2 ^ (m * p) * (2 ^ 2 - 1) ^ (m * q)) * 2 ^ (2 * m * p * q)

private theorem ordinaryBipartiteResidualUpper_ge (m p q shift : ℕ) :
    generalOrdinaryResidualCount m p q 2 ≤ ordinaryBipartiteResidualUpper m p q shift := by
  dsimp only [generalOrdinaryResidualCount, ordinaryBipartiteResidualUpper]
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  exact ordinaryBipartiteTraceUpper_ge p q m shift

private def ordinaryBipartiteUpperComparison (m p q i j k res tr : ℕ) : Prop :=
  (2 ^ ((2 * m * p * q) / 2) * 2 ^ (2 * min p q)) *
      generalOrdinaryBipartitePureCount m p q 2 j +
    2 ^ (2 * min p q) * (((2 * m * p * q) / 2).choose (((2 * m * p * q) / 2) / 2) *
        res * (2 ^ (2 + 2) - 1) +
      2 ^ (m * (p + 2 * q)) * (2 ^ (2 + 2) - 1) *
        (2 ^ ((2 * m * p * q) / 2) * 2 ^ ((2 * m * p * q) / 2))) +
    (2 ^ ((2 * m * p * q) / 2) * 2 ^ (2 * min p q)) *
      ((2 ^ 2 - 1) ^ (m * q) * (2 ^ (2 + 2) - 1) * (2 * m * p * q).choose ((2 * m * p * q) / 2)) +
    (2 ^ ((2 * m * p * q) / 2) * 2 ^ (2 * min p q)) * 2 ^ (2 + 1) +
    2 ^ ((2 * m * p * q) / 2) * (m * (p + 2 * q)) * tr <
  (2 ^ ((2 * m * p * q) / 2) * 2 ^ (2 * min p q)) *
    min (generalOrdinaryBipartitePureCount m p q 2 i)
      (generalOrdinaryBipartitePureCount m p q 2 k)

private theorem ordinaryBipartiteComparison_mono {m p q i j k : ℕ}
    (h : ordinaryBipartiteUpperComparison m p q i j k
      (ordinaryBipartiteResidualUpper m p q 2310) (ordinaryBipartiteTraceUpper p q m 2310)) :
    generalOrdinaryBipartiteComparison m p q 2 i j k := by
  have hr := ordinaryBipartiteResidualUpper_ge m p q 2310
  have ht := ordinaryBipartiteTraceUpper_ge p q m 2310
  have hr2 : ((2 * m * p * q) / 2).choose (((2 * m * p * q) / 2) / 2) *
        generalOrdinaryResidualCount m p q 2 * (2 ^ (2 + 2) - 1) ≤
      ((2 * m * p * q) / 2).choose (((2 * m * p * q) / 2) / 2) *
        ordinaryBipartiteResidualUpper m p q 2310 * (2 ^ (2 + 2) - 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
  have hr3 : 2 ^ (2 * min p q) * (((2 * m * p * q) / 2).choose (((2 * m * p * q) / 2) / 2) *
        generalOrdinaryResidualCount m p q 2 * (2 ^ (2 + 2) - 1) +
      2 ^ (m * (p + 2 * q)) * (2 ^ (2 + 2) - 1) *
        (2 ^ ((2 * m * p * q) / 2) * 2 ^ ((2 * m * p * q) / 2))) ≤
    2 ^ (2 * min p q) * (((2 * m * p * q) / 2).choose (((2 * m * p * q) / 2) / 2) *
        ordinaryBipartiteResidualUpper m p q 2310 * (2 ^ (2 + 2) - 1) +
      2 ^ (m * (p + 2 * q)) * (2 ^ (2 + 2) - 1) *
        (2 ^ ((2 * m * p * q) / 2) * 2 ^ ((2 * m * p * q) / 2))) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hr2 _)
  have ht2 : 2 ^ ((2 * m * p * q) / 2) * (m * (p + 2 * q)) *
        Matrix.trace (cyclicOrdinaryCountMatrix p q 2 ^ m) ≤
      2 ^ ((2 * m * p * q) / 2) * (m * (p + 2 * q)) *
        ordinaryBipartiteTraceUpper p q m 2310 :=
    Nat.mul_le_mul_left _ ht
  dsimp only [generalOrdinaryBipartiteComparison, ordinaryBipartiteUpperComparison] at h ⊢
  omega

private theorem degreeThreeOrdinaryBipartiteIntegerComparisonUpper :
    ordinaryBipartiteUpperComparison 80 22 53 99302 99495 99792
      (ordinaryBipartiteResidualUpper 80 22 53 2310)
      (ordinaryBipartiteTraceUpper 22 53 80 2310) := by
  unfold ordinaryBipartiteUpperComparison
  native_decide

theorem degreeThreeOrdinaryBipartiteIntegerComparison :
    generalOrdinaryBipartiteComparison 80 22 53 2 99302 99495 99792 :=
  ordinaryBipartiteComparison_mono degreeThreeOrdinaryBipartiteIntegerComparisonUpper

theorem degreeThreeOrdinaryBipartite_strictValley :
    let a := (dominationPolynomial (cyclicBipartiteGraph (79 + 1) 22 53 2) true).coeff
    a 99495 < min (a 99302) (a 99792) :=
  @generalCyclicOrdinaryBipartite_certificate 79 22 53 2 (by omega) (by omega)
    99302 99495 99792 (by omega) (by omega) (by omega)
    degreeThreeOrdinaryBipartiteIntegerComparison

theorem degreeThreeOrdinaryBipartite_nonunimodal :
    ¬ UnimodalThrough
      (dominationPolynomial (cyclicBipartiteGraph (79 + 1) 22 53 2) true).coeff 196804 :=
  not_unimodalThrough_of_strictValley (by omega) (by omega) (by omega)
    degreeThreeOrdinaryBipartite_strictValley

theorem degreeThreeOrdinaryBipartite_certificate :
    let G := cyclicBipartiteGraph (79 + 1) 22 53 2
    G.Connected ∧ HasMinimumDegree G 3 ∧
      Fintype.card (((CyclicVariable (79 + 1) 22 53 2) ⊕ Fin 1) ⊕
        ((CyclicClause (79 + 1) 22 53) ⊕ Fin (2 + 1))) = 196804 ∧
      ¬ UnimodalThrough (dominationPolynomial G true).coeff 196804 :=
  ⟨cyclicBipartite_connected _ _ _ _, cyclicBipartite_minDegree (by omega) (by omega) (by omega),
    (cyclicBipartite_order _ _ _ _).trans (by omega), degreeThreeOrdinaryBipartite_nonunimodal⟩

end DominationUnimodality
