module

public import DominationUnimodality.Counting
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Hitting sets and the bound on one-element repairs above the central ranks. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {α : Type*} [DecidableEq α]

/-- A set is valid if it meets every tested set. -/
def hits (family : Finset (Finset α)) (s : Finset α) : Prop :=
  ∀ e ∈ family, ¬ Disjoint s e

instance (family : Finset (Finset α)) : DecidablePred (hits family) :=
  fun s => inferInstanceAs (Decidable (∀ e ∈ family, ¬ Disjoint s e))

theorem not_hits_iff {family : Finset (Finset α)} {s : Finset α} :
    ¬ hits family s ↔ ∃ e ∈ family, Disjoint s e := by
  classical
  simp [hits, not_forall]

theorem hits_iff_nonempty_inter {family : Finset (Finset α)} {s : Finset α} :
    hits family s ↔ ∀ e ∈ family, (s ∩ e).Nonempty := by
  simp [hits, disjoint_iff_inter_eq_empty, nonempty_iff_ne_empty]

omit [DecidableEq α] in
theorem hits_monotone (family : Finset (Finset α)) : Monotone (hits family) := by
  intro s t hst hs e he hd
  exact hs e he (disjoint_of_subset_left hst hd)

variable [Fintype α]

/-- The number of sets in the given rank that miss a prescribed set. -/
theorem rankCount_disjoint (e : Finset α) (k : ℕ) :
    rankCount (fun s => Disjoint s e) k = (Fintype.card α - e.card).choose k := by
  have sets : rank (fun s => Disjoint s e) k = (univ \ e).powersetCard k := by
    ext s
    rw [mem_rank, mem_powersetCard]
    simp only [subset_sdiff, subset_univ, true_and]
    exact and_comm
  rw [rankCount, sets, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ]

/-- If a set misses a tested set, every one-element repair must use an element of it. -/
theorem additions_hits_subset_of_disjoint {family : Finset (Finset α)} {e s : Finset α}
    (he : e ∈ family) (hd : Disjoint s e) : additions (hits family) s ⊆ e := by
  intro x hx
  by_contra hn
  have hvalid := (mem_filter.mp hx).2
  exact hvalid e he (disjoint_insert_left.mpr ⟨hn, hd⟩)

/-- Above the three-quarter rank, each additional missed vertex costs a factor of at least four. -/
theorem pow_four_mul_choose_sub_le {n k s : ℕ} (hs : s ≤ n) (hr : 3 * n ≤ 4 * k) :
    4 ^ s * (n - s).choose k ≤ n.choose k := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hs' : s ≤ n := by omega
      have hr' : 3 * n ≤ 4 * k := by omega
      have hfactor : 4 * (n + 1 - k) ≤ n + 1 := by omega
      have hstep : 4 * n.choose k ≤ (n + 1).choose k := by
        apply Nat.le_of_mul_le_mul_right (c := n + 1) _ (by omega)
        calc
          (4 * n.choose k) * (n + 1) = 4 * (n.choose k * (n + 1)) := by ac_rfl
          _ = (n + 1).choose k * (4 * (n + 1 - k)) := by
            rw [Nat.choose_mul_succ_eq]
            ac_rfl
          _ ≤ (n + 1).choose k * (n + 1) := Nat.mul_le_mul_left _ hfactor
      rw [show n + 1 - (s + 1) = n - s by omega, pow_succ', Nat.mul_assoc]
      exact (Nat.mul_le_mul_left 4 (ih hs' hr')).trans hstep


/-- Count the sets that miss each test and charge all their possible repairs to the test. -/
theorem repairCount_add_invalid_le (family : Finset (Finset α)) (k : ℕ) :
    repairCount (hits family) k + rankCount (fun s => ¬ hits family s) k ≤
      ∑ e ∈ family, (e.card + 1) * (Fintype.card α - e.card).choose k := by
  have localBound (s : Finset α) (hinvalid : ¬ hits family s) :
      (additions (hits family) s).card + 1 ≤
        ∑ e ∈ family with Disjoint s e, (e.card + 1) := by
    obtain ⟨e, he, hd⟩ := not_hits_iff.mp hinvalid
    exact (Nat.add_le_add_right (card_le_card (additions_hits_subset_of_disjoint he hd)) 1).trans
      (single_le_sum (f := fun e : Finset α => e.card + 1)
        (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨he, hd⟩))
  calc
    _ = ∑ s ∈ rank (fun s => ¬ hits family s) k, ((additions (hits family) s).card + 1) := by
      simp [repairCount, rankCount, sum_add_distrib]
    _ ≤ ∑ s ∈ rank (fun s => ¬ hits family s) k,
        ∑ e ∈ family with Disjoint s e, (e.card + 1) :=
      sum_le_sum (fun s hs => localBound s (mem_rank.mp hs).2)
    _ ≤ ∑ s ∈ (univ : Finset α).powersetCard k,
        ∑ e ∈ family with Disjoint s e, (e.card + 1) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← sum_filter]
      have h : ((univ.powersetCard k).filter (fun s => Disjoint s e)).card =
          (Fintype.card α - e.card).choose k := rankCount_disjoint e k
      simp [h, nsmul_eq_mul, Nat.mul_comm]

theorem rankCount_hits_add_invalid (family : Finset (Finset α)) (k : ℕ) :
    rankCount (hits family) k + rankCount (fun s => ¬ hits family s) k =
      (Fintype.card α).choose k := by
  simpa only [rankCount, rank, card_powersetCard, card_univ] using
    card_filter_add_card_filter_not (s := (univ : Finset α).powersetCard k) (p := hits family)

/-- At ranks at least three quarters of the ground-set size, a prescribed test of size
`s` is missed by at most a fraction `(1/4)^s` of the sets. -/
theorem rankCount_disjoint_le (e : Finset α) {k : ℕ} (hr : 3 * Fintype.card α ≤ 4 * k) :
    (rankCount (fun s => Disjoint s e) k : ℚ) ≤
      ((Fintype.card α).choose k : ℚ) * (1 / 4) ^ e.card := by
  have h := pow_four_mul_choose_sub_le (card_le_univ (s := e)) hr
  rw [rankCount_disjoint, one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_comm _ _).trans_le h

/-- The sum of the missed-set and repair counts is bounded by the combined
quarter-power budget on the tested sets. -/
theorem repairCount_add_invalid_le_of_high_rank (family : Finset (Finset α)) {k : ℕ}
    (hr : 3 * Fintype.card α ≤ 4 * k) :
    ((repairCount (hits family) k + rankCount (fun s => ¬ hits family s) k : ℕ) : ℚ) ≤
      ((Fintype.card α).choose k : ℚ) *
        ∑ e ∈ family, ((e.card : ℚ) + 1) * (1 / 4) ^ e.card := by
  calc
    _ ≤ ∑ e ∈ family, ((e.card : ℚ) + 1) * ((Fintype.card α - e.card).choose k : ℚ) := by
      exact_mod_cast repairCount_add_invalid_le family k
    _ ≤ ∑ e ∈ family, ((e.card : ℚ) + 1) *
        (((Fintype.card α).choose k : ℚ) * (1 / 4) ^ e.card) := by
      apply sum_le_sum
      intro e _
      have h := rankCount_disjoint_le e hr
      rw [rankCount_disjoint] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      ring

/-- At ranks at least three quarters of the ground-set size, a budget of at most
one keeps the number of repairs below the number of valid sets. -/
theorem repairCount_hits_le_rankCount_of_budget (family : Finset (Finset α)) {k : ℕ}
    (hr : 3 * Fintype.card α ≤ 4 * k)
    (hbudget : ∑ e ∈ family, ((e.card : ℚ) + 1) * (1 / 4) ^ e.card ≤ 1) :
    repairCount (hits family) k ≤ rankCount (hits family) k := by
  have hbounded : ((repairCount (hits family) k + rankCount (fun s => ¬ hits family s) k : ℕ) : ℚ)
      ≤ ((Fintype.card α).choose k : ℚ) := by
    refine (repairCount_add_invalid_le_of_high_rank family hr).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hbudget
      (show 0 ≤ ((Fintype.card α).choose k : ℚ) by positivity)
  have hnat : repairCount (hits family) k + rankCount (fun s => ¬ hits family s) k ≤
      (Fintype.card α).choose k := by exact_mod_cast hbounded
  have htotal := rankCount_hits_add_invalid family k
  omega

private theorem quarter_weight_antitone : Antitone (fun s : ℕ => ((s : ℚ) + 1) * (1 / 4) ^ s) := by
  apply antitone_nat_of_succ_le
  intro s
  push_cast
  rw [pow_succ]
  have hstep : ((s : ℚ) + 1 + 1) * (1 / 4) ≤ (s : ℚ) + 1 := by
    linarith [show 0 ≤ (s : ℚ) by positivity]
  convert mul_le_mul_of_nonneg_right hstep
    (show 0 ≤ (1 / 4 : ℚ) ^ s by positivity) using 1; ring

omit [DecidableEq α] [Fintype α] in
/-- A sufficient budget bound in terms of the number and minimum size of the tests. -/
theorem hitting_quarter_budget_le_one (family : Finset (Finset α)) {ℓ : ℕ}
    (hmin : ∀ e ∈ family, ℓ ≤ e.card) (hsmall : family.card * (ℓ + 1) ≤ 4 ^ ℓ) :
    ∑ e ∈ family, ((e.card : ℚ) + 1) * (1 / 4) ^ e.card ≤ 1 := by
  calc
    _ ≤ ∑ _e ∈ family, ((ℓ : ℚ) + 1) * (1 / 4) ^ ℓ :=
      sum_le_sum (fun e he => quarter_weight_antitone (hmin e he))
    _ = (family.card : ℚ) * ((ℓ : ℚ) + 1) * (1 / 4) ^ ℓ := by
      simp [nsmul_eq_mul, mul_assoc]
    _ ≤ 1 := by
      rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
      exact_mod_cast hsmall

/-- A degree and size bound sufficient for the high-rank repair inequality. -/
theorem repairCount_hits_le_rankCount_of_minimum_size (family : Finset (Finset α)) {k ℓ : ℕ}
    (hr : 3 * Fintype.card α ≤ 4 * k) (hmin : ∀ e ∈ family, ℓ ≤ e.card)
    (hsmall : family.card * (ℓ + 1) ≤ 4 ^ ℓ) :
    repairCount (hits family) k ≤ rankCount (hits family) k :=
  repairCount_hits_le_rankCount_of_budget family hr (hitting_quarter_budget_le_one family hmin hsmall)

/-- The finite form of the paper's monotonicity statement above the three-quarter rank. -/
theorem rankCount_hits_succ_le_of_minimum_size (family : Finset (Finset α)) {k ℓ : ℕ}
    (hr : 3 * Fintype.card α ≤ 4 * k) (hmin : ∀ e ∈ family, ℓ ≤ e.card)
    (hsmall : family.card * (ℓ + 1) ≤ 4 ^ ℓ) :
    rankCount (hits family) (k + 1) ≤ rankCount (hits family) k :=
  rankCount_succ_le_of_repairCount_le _ (hits_monotone family) (by omega)
    (repairCount_hits_le_rankCount_of_minimum_size family hr hmin hsmall)

end DominationUnimodality
