module

public import DominationUnimodality.FixedSizes
public import DominationUnimodality.ProductBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend a uniform subset to higher ranks while tracking features that survive
most one-element extensions. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

private theorem normalize_survival (unused count loss total : ℝ)
    (hu : unused ≠ 0) (hc : count ≠ 0) :
    unused * count * ((1 - loss / unused) * (total / count)) =
      (unused - loss) * total := by
  field_simp

/-- The one-step rank growth bound for a finite set of features. At most L of
the extensions of a set can destroy any given feature. -/
theorem rankAverage_card_succ_ge (features : Finset α → Finset β)
    {k L : ℕ} (hk : k < Fintype.card α) (hL : L ≤ Fintype.card α - k)
    (survives : ∀ s : Finset α, s.card = k → ∀ y ∈ features s,
      Fintype.card α - k - L ≤ ((univ \ s).filter fun x => y ∈ features (insert x s)).card) :
    (1 - (L : ℝ) / ((Fintype.card α : ℝ) - k)) *
        rankAverage (fun s => (features s).card) k ≤
      rankAverage (fun s => (features s).card) (k + 1) := by
  let n := Fintype.card α
  have lower (s : Finset α) (hs : s.card = k) : (n - k - L) * (features s).card ≤
      ∑ x ∈ univ \ s, (features (insert x s)).card := by
    calc
      _ = ∑ _y ∈ features s, (n - k - L) := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ features s, ((univ \ s).filter fun x => y ∈ features (insert x s)).card :=
        sum_le_sum (fun y hy => survives s hs y hy)
      _ = ∑ x ∈ univ \ s, ((features s).filter fun y => y ∈ features (insert x s)).card := by
        simp only [card_filter, sum_comm (s := features s)]
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        exact card_le_card (fun _ hy => (mem_filter.mp hy).2)
  have edges := rank_edge_sum_filtered (fun _ : Finset α => True) (fun _ => True) k
    (fun _ t => (features t).card)
  simp only [rank, filter_true_of_mem (fun _ _ => trivial), removable, additions, sum_const,
    nsmul_eq_mul] at edges
  have oneStep :
      (n - k - L) * ∑ s ∈ (univ : Finset α).powersetCard k, (features s).card ≤
        (k + 1) * ∑ t ∈ (univ : Finset α).powersetCard (k + 1), (features t).card := by
    rw [mul_sum, mul_sum]
    calc
      _ ≤ ∑ s ∈ (univ : Finset α).powersetCard k, ∑ x ∈ univ \ s,
          (features (insert x s)).card :=
        sum_le_sum (fun s hs => lower s (mem_powersetCard.mp hs).2)
      _ = ∑ t ∈ (univ : Finset α).powersetCard (k + 1), t.card * (features t).card :=
        edges.symm
      _ = _ := by
        apply sum_congr rfl
        intro t ht
        rw [(mem_powersetCard.mp ht).2]
  have chooseLo : (0 : ℝ) < n.choose k := by
    exact_mod_cast Nat.choose_pos hk.le
  have chooseHi : (0 : ℝ) < n.choose (k + 1) := by
    exact_mod_cast Nat.choose_pos hk
  have unused : 0 < (n : ℝ) - k := by
    exact sub_pos.mpr (by exact_mod_cast hk)
  have kp : 0 < (k : ℝ) + 1 := by positivity
  have hk' : k ≤ n := hk.le
  have hL' : L ≤ n - k := hL
  have edgeReal :
      ((n : ℝ) - k - L) * ∑ s ∈ (univ : Finset α).powersetCard k, ((features s).card : ℝ) ≤
        ((k : ℝ) + 1) * ∑ t ∈ (univ : Finset α).powersetCard (k + 1), ((features t).card : ℝ) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr oneStep
    simpa only [Nat.cast_mul, Nat.cast_sub hL', Nat.cast_sub hk', Nat.cast_sum, Nat.cast_add,
      Nat.cast_one] using hcast
  have sizes : ((k : ℝ) + 1) * n.choose (k + 1) = ((n : ℝ) - k) * n.choose k := by
    have cast := congrArg (Nat.cast : ℕ → ℝ) (rank_card_balance n k)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk'] using cast
  apply (mul_le_mul_iff_right₀ (mul_pos kp chooseHi)).mp
  calc
    _ = ((n : ℝ) - k - L) * ∑ s ∈ (univ : Finset α).powersetCard k, ((features s).card : ℝ) := by
      rw [sizes]
      unfold rankAverage
      change ((n : ℝ) - k) * n.choose k *
        ((1 - (L : ℝ) / ((n : ℝ) - k)) * ((_ : ℝ) / n.choose k)) = _
      exact normalize_survival _ _ _ _ unused.ne' chooseLo.ne'
    _ ≤ ((k : ℝ) + 1) * ∑ t ∈ (univ : Finset α).powersetCard (k + 1), ((features t).card : ℝ) :=
      edgeReal
    _ = _ := by
      unfold rankAverage
      change _ = ((k : ℝ) + 1) * n.choose (k + 1) * ((_ : ℝ) / n.choose (k + 1))
      rw [mul_assoc, mul_div_cancel₀ _ chooseHi.ne']

omit [DecidableEq β] in
/-- A short witness has at most M vertices and contains exactly one selected element. -/
def shortEssential (family : Finset (Finset α)) (M : ℕ) (s : Finset α) : Finset α :=
  s.filter fun x => ∃ e ∈ family, e.card ≤ M ∧ s ∩ e = {x}

omit [DecidableEq β] in
/-- The ordered pairs of elements with short witnesses, counted only for valid sets. -/
def shortEssentialPairs (family : Finset (Finset α)) (M : ℕ) (s : Finset α) : Finset (α × α) :=
  if hits family s then (shortEssential family M s) ×ˢ (shortEssential family M s) else ∅

omit [DecidableEq β] in
theorem shortEssentialPairs_survive (family : Finset (Finset α)) (M : ℕ) (s : Finset α)
    {y : α × α} (hy : y ∈ shortEssentialPairs family M s) :
    Fintype.card α - s.card - 2 * M ≤
      ((univ \ s).filter fun x => y ∈ shortEssentialPairs family M (insert x s)).card := by
  have hv : hits family s := by
    by_contra h
    simp [shortEssentialPairs, h] at hy
  rw [shortEssentialPairs, ite_eq_left hv, mem_product] at hy
  obtain ⟨inLeft, e, he, eSmall, eWitness⟩ := mem_filter.mp hy.1
  obtain ⟨inRight, f, hf, fSmall, fWitness⟩ := mem_filter.mp hy.2
  let allowed : Finset α := (univ \ s) \ (e ∪ f)
  have good : allowed ⊆ ((univ \ s).filter fun x =>
      y ∈ shortEssentialPairs family M (insert x s)) := by
    intro x hx
    obtain ⟨outside, unused⟩ := mem_sdiff.mp hx
    have x₁ : x ∉ e := fun h => unused (mem_union_left _ h)
    have x₂ : x ∉ f := fun h => unused (mem_union_right _ h)
    have valid : hits family (insert x s) := hits_monotone family (subset_insert x s) hv
    refine mem_filter.mpr ⟨outside, ?_⟩
    rw [shortEssentialPairs, ite_eq_left valid, mem_product]
    constructor
    · refine mem_filter.mpr ⟨mem_insert_of_mem inLeft, e, he, eSmall, ?_⟩
      simpa [insert_inter_of_notMem x₁] using eWitness
    · refine mem_filter.mpr ⟨mem_insert_of_mem inRight, f, hf, fSmall, ?_⟩
      simpa [insert_inter_of_notMem x₂] using fWitness
  have unused := card_sdiff_of_subset (subset_univ s)
  rw [card_univ] at unused
  have allowedCount := card_sdiff_add_card_inter (univ \ s) (e ∪ f)
  have unionBound := (card_union_le e f).trans (Nat.add_le_add eSmall fSmall)
  have interBound := card_le_card (inter_subset_right (s₁ := univ \ s) (s₂ := e ∪ f))
  exact (show _ ≤ allowed.card by dsimp [allowed]; omega).trans (card_le_card good)

omit [DecidableEq β] in
/-- The short-witness pair count at rank r retains a fraction of its mean at
rank k. A uniform one-step loss bound c gives a total loss of at most (r-k)c. -/
theorem rankAverage_shortEssentialPairs_ge (family : Finset (Finset α)) (M : ℕ)
    {k r : ℕ} (hkr : k ≤ r) (hr : r ≤ Fintype.card α)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (loss : (2 * (M : ℝ)) ≤ c * ((Fintype.card α : ℝ) - r)) :
    (1 - ((r - k : ℕ) : ℝ) * c) *
        rankAverage (fun s => (shortEssentialPairs family M s).card) k ≤
      rankAverage (fun s => (shortEssentialPairs family M s).card) r := by
  let f : ℕ → ℝ := rankAverage (fun s => (shortEssentialPairs family M s).card)
  have nonneg (j : ℕ) : 0 ≤ f j := rankAverage_nonneg (fun _ => by positivity) j
  have steps (j : ℕ) (hj : j < r) : (1 - c) * f j ≤ f (j + 1) := by
    have hjn := hj.trans_le hr
    have cast_le : (j : ℝ) ≤ r := by exact_mod_cast hj.le
    have positive : 0 < (Fintype.card α : ℝ) - j :=
      sub_pos.mpr (by exact_mod_cast hjn)
    have loss' := loss.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left cast_le _) hc)
    have used : (2 * M : ℕ) ≤ Fintype.card α - j := by
      have hh := loss'.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc' positive.le)
      rw [← Nat.cast_sub hjn.le] at hh
      exact_mod_cast hh
    have step := rankAverage_card_succ_ge (shortEssentialPairs family M) hjn used
      (fun s hs y hy => by simpa only [hs] using shortEssentialPairs_survive family M s hy)
    have ratio : ((2 * M : ℕ) : ℝ) / ((Fintype.card α : ℝ) - j) ≤ c := by
      apply (div_le_iff₀ positive).mpr
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using loss'
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ratio _) (nonneg j)).trans step
  have product (j : ℕ) (lo : k ≤ j) (hi : j ≤ r) : (1 - c) ^ (j - k) * f k ≤ f j := by
    induction j, lo using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [show j + 1 - k = (j - k) + 1 by omega, pow_succ']
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr hc')).trans
        (steps j (by omega))
  have bernoulli : 1 - ((r - k : ℕ) : ℝ) * c ≤ (1 - c) ^ (r - k) := by
    simpa only [mul_neg, ← sub_eq_add_neg] using
      (one_add_mul_le_pow (a := -c) (by linarith) (r - k))
  exact (mul_le_mul_of_nonneg_right bernoulli (nonneg k)).trans (product r hkr le_rfl)

end DominationUnimodality
