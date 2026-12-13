module

public import DominationUnimodality.LogConcave
public import DominationUnimodality.GraphOperations
public import DominationUnimodality.IntegerCertificate
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Unimodal families: complete bipartite graphs, complete graphs, the empty
graph, and disjoint unions. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

/-- Binomial coefficients are adjacent log-concave at positive indices. -/
theorem choose_adj_logConcave (r k : ℕ) (hk : 1 ≤ k) :
    r.choose k * r.choose (k + 2) ≤ r.choose (k + 1) * r.choose (k + 1) := by
  by_cases hkr : k < r
  · have hα : r.choose (k + 1) * (k + 1) = r.choose k * (r - k) :=
      Nat.choose_succ_right_eq r k
    have hβ : r.choose (k + 2) * (k + 2) = r.choose (k + 1) * (r - k - 1) := by
      have h := Nat.choose_succ_right_eq r (k + 1)
      rwa [show k + 1 + 1 = k + 2 from by omega,
        show r - (k + 1) = r - k - 1 from by omega] at h
    have hkey : r.choose (k + 2) * (k + 1) ≤ r.choose (k + 1) * (r - k) := by
      have e1 : r.choose (k + 1) * (r - k)
          = r.choose (k + 1) * (r - k - 1) + r.choose (k + 1) := by
        conv_lhs => rw [show r - k = (r - k - 1) + 1 by omega]
        rw [mul_add, mul_one]
      rw [e1, ← hβ]
      exact (Nat.mul_le_mul_left _ (show k + 1 ≤ k + 2 by omega)).trans (Nat.le_add_right _ _)
    have hmul : r.choose (k + 1) * (r.choose (k + 2) * (k + 1))
        ≤ r.choose (k + 1) * (r.choose (k + 1) * (r - k)) :=
      Nat.mul_le_mul_left _ hkey
    have hgoal : r.choose k * r.choose (k + 2) * (r - k)
        ≤ r.choose (k + 1) * r.choose (k + 1) * (r - k) := by
      have heq1 : r.choose k * r.choose (k + 2) * (r - k)
          = r.choose (k + 1) * (r.choose (k + 2) * (k + 1)) := by
        have hrw : r.choose (k + 1) * (r.choose (k + 2) * (k + 1))
            = r.choose (k + 2) * (r.choose (k + 1) * (k + 1)) := by ring
        rw [hrw, hα]
        ring
      have heq2 : r.choose (k + 1) * r.choose (k + 1) * (r - k)
          = r.choose (k + 1) * (r.choose (k + 1) * (r - k)) := by ring
      rw [heq1, heq2]
      exact hmul
    exact Nat.le_of_mul_le_mul_right hgoal (by omega)
  · rw [Nat.choose_eq_zero_of_lt (show r < k + 2 by omega)]
    simp

/-- Coefficients of the nonempty-subset polynomial: zero at `0`, binomial
coefficients afterwards. -/
def seqNonempty (r k : ℕ) : ℕ := if k = 0 then 0 else r.choose k

theorem seqNonempty_intervalLogConcave {r : ℕ} (hr : 0 < r) :
    IntervalLogConcave (seqNonempty r) 1 r := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk1 hk2
    unfold seqNonempty
    rw [if_neg (by omega)]
    exact Nat.choose_pos hk2
  · intro k hk
    unfold seqNonempty
    by_cases hk0 : k = 0
    · rw [if_pos hk0]
    · rw [if_neg hk0]
      exact Nat.choose_eq_zero_of_lt (by rcases hk with h | h <;> omega)
  · intro k
    by_cases hk0 : k = 0
    · subst hk0
      simp [seqNonempty]
    · have e0 : seqNonempty r k = r.choose k := by simp [seqNonempty, hk0]
      have e1 : seqNonempty r (k + 1) = r.choose (k + 1) := by
        simp [seqNonempty, show k + 1 ≠ 0 by omega]
      have e2 : seqNonempty r (k + 2) = r.choose (k + 2) := by
        simp [seqNonempty, show k + 2 ≠ 0 by omega]
      rw [e0, e1, e2]
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      exact choose_adj_logConcave r k hk1

theorem coeff_rankPolynomial_nonempty (r k : ℕ) :
    (rankPolynomial (fun s : Finset (Fin r) => s.Nonempty)).coeff k = seqNonempty r k := by
  classical
  have h := congrArg (fun q : ℕ[X] => q.coeff k)
    (rankPolynomial_nonempty_add_one (α := Fin r))
  rw [Fintype.card_fin] at h
  simp only [coeff_add, coeff_one_add_X_pow, Nat.cast_id] at h
  by_cases hk : k = 0
  · subst hk
    simp at h
    simp [seqNonempty]
    omega
  · have h1 : ((1 : ℕ[X]).coeff k) = 0 := by simp [Polynomial.coeff_one, hk]
    rw [h1, add_zero] at h
    simp [seqNonempty, hk, h]

/-- The total domination polynomial of a complete bipartite graph is a product
of two log-concave sequences, hence unimodal. -/
theorem unimodal_totalDominationPolynomial_completeBipartite (r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) :
    UnimodalThrough
      (dominationPolynomial (completeBipartiteGraph (Fin r) (Fin s)) false).coeff (r + s) := by
  classical
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  haveI : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  rw [totalDominationPolynomial_completeBipartite]
  have hcoeff : ∀ k, ((rankPolynomial (fun t : Finset (Fin r) => t.Nonempty)
        * rankPolynomial (fun t : Finset (Fin s) => t.Nonempty)).coeff k)
      = convSeq (seqNonempty r) (seqNonempty s) k := by
    intro k
    rw [Polynomial.coeff_mul]
    unfold convSeq
    apply Finset.sum_congr rfl
    intro p _
    rw [coeff_rankPolynomial_nonempty, coeff_rankPolynomial_nonempty]
  rw [show ((rankPolynomial (fun t : Finset (Fin r) => t.Nonempty)
        * rankPolynomial (fun t : Finset (Fin s) => t.Nonempty)).coeff)
      = convSeq (seqNonempty r) (seqNonempty s) from funext hcoeff]
  exact unimodalThrough_of_noStrictValley
    (convSeq_intervalLogConcave (seqNonempty_intervalLogConcave hr)
      (seqNonempty_intervalLogConcave hs) (by omega) (by omega)).noStrictValley _

theorem hits_top_true_iff {n : ℕ} (hn : 0 < n) (s : Finset (Fin n)) :
    hits (neighborhoodFamily (⊤ : SimpleGraph (Fin n)) true) s ↔ s.Nonempty := by
  rw [hits_neighborhoodFamily_iff]
  constructor
  · intro h
    obtain ⟨u, hu, _⟩ := h ⟨0, hn⟩
    exact ⟨u, hu⟩
  · rintro ⟨u0, hu0⟩ v
    by_cases h : u0 = v
    · exact ⟨u0, hu0, Or.inr ⟨rfl, h⟩⟩
    · exact ⟨u0, hu0, Or.inl ((SimpleGraph.top_adj v u0).mpr (Ne.symm h))⟩

theorem hits_top_false_iff {n : ℕ} (hn : 0 < n) (s : Finset (Fin n)) :
    hits (neighborhoodFamily (⊤ : SimpleGraph (Fin n)) false) s ↔ 2 ≤ s.card := by
  rw [hits_neighborhoodFamily_iff]
  simp only [Bool.false_eq_true, false_and, or_false, SimpleGraph.top_adj]
  constructor
  · intro h
    by_contra hlt
    have hle : s.card ≤ 1 := by omega
    interval_cases hc : s.card
    · have hs0 : s = ∅ := Finset.card_eq_zero.mp hc
      obtain ⟨u, hu, _⟩ := h ⟨0, hn⟩
      rw [hs0] at hu
      exact (Finset.notMem_empty u) hu
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc
      obtain ⟨w, hw, hne⟩ := h u
      rw [Finset.mem_singleton] at hw
      exact hne hw.symm
  · intro hcard v
    obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) v
    exact ⟨u, hu, Ne.symm huv⟩

/-- Coefficients for total domination in a complete graph: binomial
coefficients from rank two onwards. -/
def seqTop (n k : ℕ) : ℕ := if 2 ≤ k then n.choose k else 0

theorem seqTop_intervalLogConcave (n : ℕ) : IntervalLogConcave (seqTop n) 2 n := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk1 hk2
    unfold seqTop
    rw [if_pos hk1]
    exact Nat.choose_pos hk2
  · intro k hk
    unfold seqTop
    by_cases h2 : 2 ≤ k
    · rw [if_pos h2]
      exact Nat.choose_eq_zero_of_lt (by rcases hk with h | h <;> omega)
    · rw [if_neg h2]
  · intro k
    by_cases hk2 : 2 ≤ k
    · have e0 : seqTop n k = n.choose k := by simp [seqTop, hk2]
      have e1 : seqTop n (k + 1) = n.choose (k + 1) := by
        simp [seqTop, show 2 ≤ k + 1 by omega]
      have e2 : seqTop n (k + 2) = n.choose (k + 2) := by
        simp [seqTop, show 2 ≤ k + 2 by omega]
      rw [e0, e1, e2]
      exact choose_adj_logConcave n k (by omega)
    · have e0 : seqTop n k = 0 := by simp [seqTop, hk2]
      rw [e0]
      simp

theorem coeff_dominationPolynomial_top_false {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (dominationPolynomial (⊤ : SimpleGraph (Fin n)) false).coeff k = seqTop n k := by
  classical
  have hpoly : dominationPolynomial (⊤ : SimpleGraph (Fin n)) false
      = rankPolynomial (fun s : Finset (Fin n) => 2 ≤ s.card) :=
    rankPolynomial_congr _ _ (hits_top_false_iff hn)
  rw [hpoly, rankPolynomial_coeff]
  unfold rankCount rank
  by_cases h2 : 2 ≤ k
  · have hset : (univ.powersetCard k).filter (fun s : Finset (Fin n) => 2 ≤ s.card)
        = univ.powersetCard k := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · intro h
        exact h.1
      · intro h
        exact ⟨h, by omega⟩
    rw [hset, Finset.card_powersetCard]
    simp [seqTop, h2]
  · have hset : (univ.powersetCard k).filter (fun s : Finset (Fin n) => 2 ≤ s.card) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨hk, h2k⟩
      omega
    rw [hset]
    simp [seqTop, h2]

theorem coeff_dominationPolynomial_top_true {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (dominationPolynomial (⊤ : SimpleGraph (Fin n)) true).coeff k = seqNonempty n k := by
  classical
  have hpoly : dominationPolynomial (⊤ : SimpleGraph (Fin n)) true
      = rankPolynomial (fun s : Finset (Fin n) => s.Nonempty) :=
    rankPolynomial_congr _ _ (hits_top_true_iff hn)
  rw [hpoly]
  exact coeff_rankPolynomial_nonempty n k

/-- Complete graphs have unimodal ordinary and total domination polynomials. -/
theorem unimodal_dominationPolynomial_top (n : ℕ) (hn : 0 < n) (closed : Bool) :
    UnimodalThrough (dominationPolynomial (⊤ : SimpleGraph (Fin n)) closed).coeff n := by
  cases closed with
  | false =>
    have hfun : (dominationPolynomial (⊤ : SimpleGraph (Fin n)) false).coeff = seqTop n :=
      funext (coeff_dominationPolynomial_top_false hn)
    rw [hfun]
    exact unimodalThrough_of_noStrictValley (seqTop_intervalLogConcave n).noStrictValley n
  | true =>
    have hfun : (dominationPolynomial (⊤ : SimpleGraph (Fin n)) true).coeff = seqNonempty n :=
      funext (coeff_dominationPolynomial_top_true hn)
    rw [hfun]
    exact unimodalThrough_of_noStrictValley (seqNonempty_intervalLogConcave hn).noStrictValley n

theorem hits_bot_true_iff {n : ℕ} (s : Finset (Fin n)) :
    hits (neighborhoodFamily (⊥ : SimpleGraph (Fin n)) true) s ↔ s = univ := by
  rw [hits_neighborhoodFamily_iff]
  simp only [SimpleGraph.bot_adj, eq_self_iff_true, true_and, false_or]
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨u, hu, huv⟩ := h v
    rwa [huv] at hu
  · intro hs v
    rw [hs]
    exact ⟨v, Finset.mem_univ v, rfl⟩

/-- The unit sequence at `n`. -/
def seqDelta (n k : ℕ) : ℕ := if k = n then 1 else 0

theorem seqDelta_intervalLogConcave (n : ℕ) : IntervalLogConcave (seqDelta n) n n := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk1 hk2
    have : k = n := by omega
    simp [seqDelta, this]
  · intro k hk
    simp [seqDelta, show k ≠ n by omega]
  · intro k
    by_cases h1 : k + 2 = n
    · have e1 : seqDelta n (k + 1) = 0 := by simp [seqDelta, show k + 1 ≠ n by omega]
      have e2 : seqDelta n k = 0 := by simp [seqDelta, show k ≠ n by omega]
      rw [e1, e2]
      simp
    · have e3 : seqDelta n (k + 2) = 0 := by simp [seqDelta, h1]
      rw [e3]
      simp

theorem coeff_dominationPolynomial_bot_true (n k : ℕ) :
    (dominationPolynomial (⊥ : SimpleGraph (Fin n)) true).coeff k = seqDelta n k := by
  classical
  have hpoly : dominationPolynomial (⊥ : SimpleGraph (Fin n)) true
      = rankPolynomial (fun s : Finset (Fin n) => s = univ) :=
    rankPolynomial_congr _ _ hits_bot_true_iff
  rw [hpoly, rankPolynomial_full]
  simp [seqDelta, Polynomial.coeff_X_pow, eq_comm]

/-- The empty graph has unimodal ordinary domination polynomial `X^n`. -/
theorem unimodal_dominationPolynomial_bot_true (n : ℕ) :
    UnimodalThrough (dominationPolynomial (⊥ : SimpleGraph (Fin n)) true).coeff n := by
  have hfun : (dominationPolynomial (⊥ : SimpleGraph (Fin n)) true).coeff = seqDelta n :=
    funext (coeff_dominationPolynomial_bot_true n)
  rw [hfun]
  exact unimodalThrough_of_noStrictValley (seqDelta_intervalLogConcave n).noStrictValley n

noncomputable instance {α β : Type*} [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (SimpleGraph.sum G H).Adj :=
  fun x y => Classical.propDecidable _

theorem hits_sum_iff {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (closed : Bool) (s : Finset (α ⊕ β)) :
    hits (neighborhoodFamily (SimpleGraph.sum G H) closed) s ↔
      hits (neighborhoodFamily G closed) s.toLeft
        ∧ hits (neighborhoodFamily H closed) s.toRight := by
  rw [hits_neighborhoodFamily_iff, hits_neighborhoodFamily_iff, hits_neighborhoodFamily_iff]
  constructor
  · intro h
    constructor
    · intro v
      obtain ⟨u, hu, huv⟩ := h (Sum.inl v)
      cases u with
      | inl u =>
        refine ⟨u, Finset.mem_toLeft.mpr hu, ?_⟩
        rcases huv with hadj | ⟨hc, he⟩
        · exact Or.inl (SimpleGraph.sum_adj_inl.mp hadj)
        · exact Or.inr ⟨hc, Sum.inl.inj he⟩
      | inr u =>
        exfalso
        simp [SimpleGraph.sum_adj] at huv
    · intro v
      obtain ⟨u, hu, huv⟩ := h (Sum.inr v)
      cases u with
      | inl u =>
        exfalso
        simp [SimpleGraph.sum_adj] at huv
      | inr u =>
        refine ⟨u, Finset.mem_toRight.mpr hu, ?_⟩
        rcases huv with hadj | ⟨hc, he⟩
        · exact Or.inl (SimpleGraph.sum_adj_inr.mp hadj)
        · exact Or.inr ⟨hc, Sum.inr.inj he⟩
  · rintro ⟨hG, hH⟩ (v | v)
    · obtain ⟨u, hu, huv⟩ := hG v
      refine ⟨Sum.inl u, Finset.mem_toLeft.mp hu, ?_⟩
      rcases huv with hadj | ⟨hc, he⟩
      · exact Or.inl (SimpleGraph.sum_adj_inl.mpr hadj)
      · exact Or.inr ⟨hc, by rw [he]⟩
    · obtain ⟨u, hu, huv⟩ := hH v
      refine ⟨Sum.inr u, Finset.mem_toRight.mp hu, ?_⟩
      rcases huv with hadj | ⟨hc, he⟩
      · exact Or.inl (SimpleGraph.sum_adj_inr.mpr hadj)
      · exact Or.inr ⟨hc, by rw [he]⟩

/-- Both domination polynomials of a disjoint union are the products of the
polynomials of the parts. -/
theorem dominationPolynomial_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (closed : Bool) :
    dominationPolynomial (SimpleGraph.sum G H) closed
      = dominationPolynomial G closed * dominationPolynomial H closed := by
  classical
  unfold dominationPolynomial
  rw [← rankPolynomial_sum_product]
  exact rankPolynomial_congr _ _ (hits_sum_iff G H closed)

end DominationUnimodality
