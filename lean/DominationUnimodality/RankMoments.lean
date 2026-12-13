module

public import DominationUnimodality.RankGrowth
public import DominationUnimodality.Valley
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rank averages of essential elements with short and long witnesses. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
theorem shortEssential_subset_essential (family : Finset (Finset α)) (M : ℕ) (s : Finset α) :
    shortEssential family M s ⊆ essential (hits family) s := by
  intro x hx
  obtain ⟨hx, e, he, _, witness⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx, fun valid => ?_⟩
  obtain ⟨y, hy, hye⟩ := not_disjoint_iff.mp (valid e he)
  have hyx : y = x := by
    apply mem_singleton.mp
    rw [← witness]
    exact mem_inter.mpr ⟨(mem_erase.mp hy).2, hye⟩
  exact (mem_erase.mp hy).1 hyx

omit [Fintype α] in
/-- A long tested set has at most one selected element. -/
def longWitnessEvent (family : Finset (Finset α)) (M : ℕ) (s : Finset α) : Prop :=
  ∃ e ∈ family, M < e.card ∧ (s ∩ e).card ≤ 1

instance (family : Finset (Finset α)) (M : ℕ) : DecidablePred (longWitnessEvent family M) :=
  fun _ => inferInstanceAs (Decidable (∃ e ∈ family, M < e.card ∧ (_ ∩ e).card ≤ 1))

omit [Fintype α] in
theorem shortEssential_eq_of_not_longWitness (family : Finset (Finset α)) (M : ℕ)
    (s : Finset α) (valid : hits family s) (h : ¬ longWitnessEvent family M s) :
    shortEssential family M s = essential (hits family) s := by
  apply Subset.antisymm (shortEssential_subset_essential family M s)
  intro x hx
  obtain ⟨e, he, hw⟩ := essential_has_witness valid hx
  have hM : e.card ≤ M := by
    by_contra! hsize
    exact h ⟨e, he, hsize, by simp [hw]⟩
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1, e, he, hM, hw⟩

omit [DecidableEq α] in
theorem rankAverage_mono (f g : Finset α → ℝ) (h : ∀ s, f s ≤ g s) (k : ℕ) :
    rankAverage f k ≤ rankAverage g k := by
  unfold rankAverage
  exact div_le_div_of_nonneg_right (sum_le_sum (fun s _ => h s)) (by positivity)

omit [DecidableEq α] in
theorem weightedMoment_eq_rank_mixture (Valid : Finset α → Prop) [DecidablePred Valid]
    (p : ℝ) (f : Finset α → ℝ) :
    weightedMoment Valid p f =
      ∑ k ∈ range (Fintype.card α + 1), binomialMass (Fintype.card α) p k *
        rankAverage (fun s => if Valid s then f s else 0) k := by
  simpa only [weightedMoment, sum_filter, mul_ite, mul_zero] using
    sum_bernoulliWeight_mul_eq_sum_rankAverage p (fun s => if Valid s then f s else 0)

/-- If a binomial window has mass at least 3/4, and the mean short-witness
pair count at each rank in the window is at least half its mean at k,
then the product-weighted raw second moment is at least 3/8 of that mean. -/
theorem three_eighths_rankShort_le_weightedEssentialSq
    (family : Finset (Finset α)) (M k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (Good : ℕ → Prop) [DecidablePred Good]
    (mass : 3 / 4 ≤
      ∑ j ∈ (range (Fintype.card α + 1)).filter Good, binomialMass (Fintype.card α) p j)
    (survival : ∀ j ≤ Fintype.card α, Good j →
      (1 / 2) * rankAverage (fun s => (shortEssentialPairs family M s).card) k ≤
        rankAverage (fun s => (shortEssentialPairs family M s).card) j) :
    (3 / 8) * rankAverage (fun s => (shortEssentialPairs family M s).card) k ≤
      weightedMoment (hits family) p (fun s => ((essential (hits family) s).card : ℝ) ^ 2) := by
  let f : Finset α → ℝ := fun s => (shortEssentialPairs family M s).card
  let g : Finset α → ℝ := fun s => if hits family s then ((essential (hits family) s).card : ℝ)^2 else 0
  let window := (range (Fintype.card α + 1)).filter Good
  have compare (s : Finset α) : f s ≤ g s := by
    by_cases h : hits family s
    · simp only [f, g, shortEssentialPairs, ite_eq_left h, card_product, pow_two]
      have hcard := card_le_card (shortEssential_subset_essential family M s)
      exact_mod_cast Nat.mul_le_mul hcard hcard
    · simp [f, g, shortEssentialPairs, h]
  calc
    _ = ((1 / 2) * rankAverage f k) * (3 / 4) := by ring
    _ ≤ ((1 / 2) * rankAverage f k) *
        ∑ j ∈ window, binomialMass (Fintype.card α) p j := by
      exact mul_le_mul_of_nonneg_left mass
        (mul_nonneg (by norm_num) (rankAverage_nonneg (fun s => Nat.cast_nonneg _) k))
    _ ≤ ∑ j ∈ window, binomialMass (Fintype.card α) p j * rankAverage g j := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      obtain ⟨hjr, hGood⟩ := mem_filter.mp hj
      rw [mul_comm (((1 / 2) * rankAverage f k))]
      exact mul_le_mul_of_nonneg_left
        ((survival j (Nat.lt_succ_iff.mp (mem_range.mp hjr)) hGood).trans
          (rankAverage_mono f g compare j)) (binomialMass_nonneg hp hp')
    _ ≤ ∑ j ∈ range (Fintype.card α + 1), binomialMass (Fintype.card α) p j * rankAverage g j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ =>
        mul_nonneg (binomialMass_nonneg hp hp')
          (rankAverage_nonneg (fun s => by dsimp [g]; split <;> positivity) j))
    _ = _ := (weightedMoment_eq_rank_mixture (hits family) p _).symm

/-- The mass of valid sets with a long witness is bounded by Harris's
inequality and the binomial tail for a single large tested set. -/
theorem bernoulliMass_longWitness_le (family : Finset (Finset α)) (M : ℕ)
    {p : ℝ} (hp : 1 / 2 ≤ p) (hp' : p ≤ 1) :
    bernoulliMass p (fun s => hits family s ∧ longWitnessEvent family M s) ≤
      bernoulliMass p (hits family) * (8 * family.card * (M + 1 : ℕ) * (1 / 2 : ℝ) ^ (M + 1)) := by
  let large := family.filter fun e => M < e.card
  let f : Finset α → ℕ := fun s => if longWitnessEvent family M s then 1 else 0
  have count (s : Finset α) : f s ≤ (large.filter fun e => (s ∩ e).card ≤ 1).card := by
    by_cases h : longWitnessEvent family M s
    · rw [show f s = 1 by simp [f, h]]
      obtain ⟨e, he, hM, hs⟩ := h
      have hmem : e ∈ large.filter (fun e => (s ∩ e).card ≤ 1) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨he, hM⟩, hs⟩
      exact Nat.succ_le_iff.mpr (card_pos.mpr ⟨e, hmem⟩)
    · simp [f, h]
  have h0 : 0 ≤ p := by linarith
  have upper := weightedMoment_le_witness_sum (hits family) (hits_monotone family) f large 1
    h0 hp' (fun s _ => count s)
  have weight_eq : weightedMoment (hits family) p (fun s => (f s : ℝ)) =
      bernoulliMass p (fun s => hits family s ∧ longWitnessEvent family M s) := by
    simp only [weightedMoment, bernoulliMass, sum_filter]
    apply sum_congr rfl
    intro s _
    by_cases h : hits family s <;> by_cases j : longWitnessEvent family M s <;> simp [f, h, j]
  rw [← weight_eq]
  apply upper.trans
  apply mul_le_mul_of_nonneg_left _ (bernoulliMass_nonneg _ h0 hp')
  calc
    _ ≤ ∑ _e ∈ large, 8 * ((M + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1) := by
      apply sum_le_sum
      intro e he
      exact bernoulliMass_card_inter_le_one_bound h0 hp' le_rfl (by linarith)
        e (Nat.succ_pos _) (Nat.succ_le_iff.mpr (mem_filter.mp he).2) (by
          nlinarith only [pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) (M + 1)])
    _ = (large.card : ℝ) * (8 * ((M + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hc : (large.card : ℝ) ≤ family.card := by exact_mod_cast card_filter_le family _
      calc
        _ ≤ (family.card : ℝ) * (8 * ((M + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring

omit [DecidableEq α] in
/-- The probability of an event at one rank, multiplied by the mass of the
rank, is at most the total probability of the event. -/
theorem binomialMass_mul_rankFraction_le (Valid : Finset α → Prop) [DecidablePred Valid]
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {k : ℕ} (hk : k ≤ Fintype.card α) :
    binomialMass (Fintype.card α) p k * rankFraction Valid k ≤ bernoulliMass p Valid := by
  rw [bernoulliMass_eq_sum_rankFraction]
  exact single_le_sum (s := range (Fintype.card α + 1))
    (f := fun r => binomialMass (Fintype.card α) p r * rankFraction Valid r)
    (fun r _ => mul_nonneg (binomialMass_nonneg hp hp')
    (rankFraction_nonneg Valid r)) (mem_range.mpr (Nat.lt_succ_iff.mpr hk))

/-- The valid rank second moment is the unconditional rank average divided
by the fraction of valid sets. -/
theorem rankFraction_mul_meanEssentialSq (Valid : Finset α → Prop) [DecidablePred Valid]
    (k : ℕ) :
    rankFraction Valid k * ((meanEssentialSq Valid k : ℚ) : ℝ) =
      rankAverage (fun s => if Valid s then ((essential Valid s).card : ℝ)^2 else 0) k := by
  unfold rankFraction meanEssentialSq rankAverage
  push_cast
  rw [← sum_filter]
  change _ = (∑ s ∈ rank Valid k, ((essential Valid s).card : ℝ)^2) / _
  by_cases empty : rankCount Valid k = 0
  · have hr : rank Valid k = ∅ := card_eq_zero.mp empty
    simp [empty, hr]
  · have hcast : (rankCount Valid k : ℝ) ≠ 0 := by exact_mod_cast empty
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hcast]

/-- Only the long-witness event can make the essential-element count differ
from the short-witness count. -/
theorem rankFraction_mul_meanEssentialSq_le (family : Finset (Finset α)) (M k : ℕ) :
    rankFraction (hits family) k * ((meanEssentialSq (hits family) k : ℚ) : ℝ) ≤
      rankAverage (fun s => (shortEssentialPairs family M s).card) k +
      (Fintype.card α : ℝ)^2 *
        rankFraction (fun s => hits family s ∧ longWitnessEvent family M s) k := by
  rw [rankFraction_mul_meanEssentialSq, ← rankAverage_indicator]
  have point (s : Finset α) :
      (if hits family s then ((essential (hits family) s).card : ℝ)^2 else 0) ≤
        ((shortEssentialPairs family M s).card : ℝ) +
         (Fintype.card α : ℝ)^2 * (if hits family s ∧ longWitnessEvent family M s then 1 else 0) := by
    by_cases h : hits family s
    · by_cases hw : longWitnessEvent family M s
      · simp only [h, hw, true_and, ite_true, mul_one]
        have c : ((essential (hits family) s).card : ℝ) ≤ Fintype.card α := by
          exact_mod_cast card_le_univ (s := essential (hits family) s)
        exact (pow_le_pow_left₀ (by positivity) c 2).trans (le_add_of_nonneg_left (by positivity))
      · simp [shortEssentialPairs, h, hw, shortEssential_eq_of_not_longWitness family M s h hw, pow_two]
    · simp [shortEssentialPairs, h]
  have bound := rankAverage_mono _ _ point k
  simpa only [rankAverage, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc] using bound

end DominationUnimodality
