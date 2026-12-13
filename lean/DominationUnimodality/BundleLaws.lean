module

public import DominationUnimodality.BundleMoments
public import DominationUnimodality.BundleCounts
public import DominationUnimodality.ConditionalCounts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Relate the binomial moment formulas to the actual sets selected in a bundle. -/

@[expose] public section

open Finset

namespace DominationUnimodality

private theorem half_binomial_mass {s k : ℕ} (hk : k ≤ s) :
    binomialMass s (1/2) k = (s.choose k : ℝ)/(2:ℝ)^s := by
  unfold binomialMass
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, ← pow_add, Nat.add_sub_of_le hk,
    one_div, inv_pow, div_eq_mul_inv]

/-- The rank law for a uniform selection from all subsets of a bundle. -/
theorem countMean_allBundle (s : ℕ) (f : ℕ → ℝ) :
    countMean univ (fun t : Finset (Fin s) => f t.card) =
      ∑ k ∈ range (s+1), binomialMass s (1/2) k * f k := by
  let ranks := range (s+1)
  have whereRank (t : Finset (Fin s)) (_ : t ∈ univ) : t.card ∈ ranks :=
    mem_range_succ_iff.mpr (by simpa using card_le_univ t)
  have sum :
      ∑ t : Finset (Fin s), f t.card = ∑ k ∈ ranks, (s.choose k : ℝ) * f k := by
    rw [← sum_fiberwise_of_maps_to whereRank (fun t => f t.card)]
    apply sum_congr rfl
    intro k _
    have fiber : (univ : Finset (Finset (Fin s))).filter (fun t => t.card = k) =
        (univ : Finset (Fin s)).powersetCard k := by ext t; simp [mem_powersetCard]
    rw [fiber]
    calc
      _ = ∑ t ∈ (univ : Finset (Fin s)).powersetCard k, f k :=
        sum_congr rfl fun t ht => congrArg f (mem_powersetCard.mp ht).2
      _ = _ := by simp [card_powersetCard, nsmul_eq_mul]
  rw [countMean, card_univ, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    sum, sum_div]
  apply sum_congr rfl
  intro k hk
  rw [half_binomial_mass (mem_range_succ_iff.mp hk), div_mul_eq_mul_div]

theorem countMean_allBundle_size (s : ℕ) :
    countMean univ (fun t : Finset (Fin s) => (t.card : ℝ)) = (s:ℝ)/2 := by
  rw [countMean_allBundle s (fun k => (k : ℝ)), sum_binomialMass_mul_rank]
  ring

theorem countVariance_allBundle (s : ℕ) :
    countSecondMoment univ (fun t : Finset (Fin s) => (t.card : ℝ)) ((s:ℝ)/2) = (s:ℝ)/4 := by
  let size (t : Finset (Fin s)) : ℝ := t.card
  have raw : countSecondMoment univ size 0 = ((s:ℝ)^2+s)/4 := by
    unfold countSecondMoment size
    simp only [sub_zero]
    rw [countMean_allBundle s (fun k => (k : ℝ)^2)]
    have expand :
        ∑ k ∈ range (s+1), binomialMass s (1/2) k * (k:ℝ)^2 =
          (∑ k ∈ range (s+1), binomialMass s (1/2) k * (k:ℝ)*((k:ℝ)-1)) +
            ∑ k ∈ range (s+1), binomialMass s (1/2) k * (k:ℝ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [expand, sum_binomialMass_mul_rank_mul_pred, sum_binomialMass_mul_rank]
    ring
  have shift := countSecondMoment_shift univ size 0 (⟨∅, mem_univ _⟩)
  rw [countMean_allBundle_size s, raw, sub_zero] at shift
  change countSecondMoment univ size _ = _
  nlinarith only [shift]

/-- A uniform choice among the nonempty subsets of a real bundle has
exactly the conditioned fair-binomial size law. -/
theorem countMean_nonemptyBundle (s : ℕ) (f : ℕ → ℝ) :
    countMean ((univ : Finset (Finset (Fin s))).filter Finset.Nonempty) (fun t => f t.card) =
      nonemptyBundleMean s f := by
  classical
  let choices := (univ : Finset (Finset (Fin s))).filter Finset.Nonempty
  let ranks := (range (s+1)).erase 0
  have whereRank : ∀ t ∈ choices, t.card ∈ ranks := by
    intro t ht
    apply mem_erase.mpr
    refine ⟨(card_pos.mpr (mem_filter.mp ht).2).ne', ?_⟩
    exact mem_range_succ_iff.mpr (by simpa using card_le_univ t)
  have byRank :
      ∑ t ∈ choices, f t.card = ∑ k ∈ ranks, (s.choose k : ℝ) * f k := by
    rw [← sum_fiberwise_of_maps_to whereRank (fun t => f t.card)]
    apply sum_congr rfl
    intro k hk
    have fibers : (choices.filter fun t => t.card = k) = (univ : Finset (Fin s)).powersetCard k := by
      ext t
      simp only [choices, mem_filter, mem_powersetCard, mem_univ, true_and, subset_univ, true_and]
      constructor
      · exact And.right
      · intro h
        exact ⟨card_pos.mp (h ▸ Nat.pos_of_ne_zero (mem_erase.mp hk).1), h⟩
    rw [fibers]
    calc
      _ = ∑ t ∈ (univ : Finset (Fin s)).powersetCard k, f k := by
        exact sum_congr rfl fun t ht => congrArg f (mem_powersetCard.mp ht).2
      _ = _ := by simp [card_powersetCard, nsmul_eq_mul]
  have choiceCard : choices.card = (2:ℕ)^s-1 := by
    have both := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin s)))) Finset.Nonempty
    have empty : (univ : Finset (Finset (Fin s))).filter (fun t => ¬ t.Nonempty) = {∅} := by
      ext t
      simp [not_nonempty_iff_eq_empty]
    rw [empty, card_singleton, card_univ, Fintype.card_finset, Fintype.card_fin] at both
    exact Nat.eq_sub_of_add_eq both
  change (∑ t ∈ choices, f t.card) / choices.card = _
  rw [byRank, choiceCard]
  have natPow : 1 ≤ (2:ℕ)^s := Nat.one_le_pow s 2 (by omega)
  have weight : ∑ k ∈ ranks, binomialMass s (1/2) k * f k =
      (∑ k ∈ ranks, (s.choose k : ℝ) * f k) / (2:ℝ)^s := by
    rw [sum_div]
    apply sum_congr rfl
    intro k hk
    rw [half_binomial_mass ((mem_range_succ_iff.mp (mem_erase.mp hk).2)), div_mul_eq_mul_div]
  change _ = (∑ k ∈ ranks, _) / bundleHitMass s
  rw [weight, bundleHitMass, one_div, inv_pow, Nat.cast_sub natPow, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, div_div]
  congr 1
  have pow0 : (2:ℝ)^s ≠ 0 := by positivity
  field_simp

/-- The variance of the number selected in a nonempty bundle is at most
one fourth of its width. -/
theorem countVariance_nonemptyBundle {s : ℕ} (width : 0 < s) :
    let choices := (univ : Finset (Finset (Fin s))).filter Finset.Nonempty
    let size (t : Finset (Fin s)) := (t.card : ℝ)
    countSecondMoment choices size (countMean choices size) ≤ (s : ℝ)/4 := by
  dsimp only
  let F := (univ : Finset (Finset (Fin s))).filter Finset.Nonempty
  let size (t : Finset (Fin s)) := (t.card : ℝ)
  have F0 : F.Nonempty :=
    ⟨{⟨0, width⟩}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _⟩⟩
  have shift := countSecondMoment_shift F size 0 F0
  have raw : countSecondMoment F size 0 = nonemptyBundleMean s (fun k => (k : ℝ)^2) := by
    unfold countSecondMoment size
    simp only [sub_zero]
    exact countMean_nonemptyBundle s (fun k => (k : ℝ)^2)
  have mean : countMean F size = nonemptyBundleMean s (fun k => (k : ℝ)) := countMean_nonemptyBundle s _
  rw [raw, mean, sub_zero] at shift
  rw [← mean] at shift
  have bound := nonemptyBundle_variance_le width
  rw [← mean] at bound
  change countSecondMoment F size (countMean F size) ≤ _
  linarith only [shift, bound]

end DominationUnimodality
