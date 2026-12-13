module

public import DominationUnimodality.BundleLaws
public import DominationUnimodality.BundleParameters
public import DominationUnimodality.RoundedHardPhases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact block means and variance bounds from independent bundle selections. -/

@[expose] public section

open Finset

namespace DominationUnimodality

abbrev BlockChoices (q s : ℕ) := Fin q → Finset (Fin s)

def goodBlockSelections (q s : ℕ) : Finset (BlockChoices q s) :=
  univ.filter fun f => ∀ i, (f i).Nonempty

def badBlockSelections (q s : ℕ) : Finset (BlockChoices q s) :=
  univ \ goodBlockSelections q s

noncomputable def bundleBlockSize {q s : ℕ} (f : BlockChoices q s) : ℝ := ∑ i, (f i).card

abbrev NonemptyBundleChoices (s : ℕ) : Finset (Finset (Fin s)) :=
  univ.filter Finset.Nonempty

def goodBlockEquiv (q s : ℕ) :
    (goodBlockSelections q s : Type) ≃ (Fin q → (NonemptyBundleChoices s : Type)) where
  toFun f i := ⟨f.1 i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp f.2).2 i⟩⟩
  invFun f := ⟨fun i => (f i).1, mem_filter.mpr ⟨mem_univ _, fun i => (mem_filter.mp (f i).2).2⟩⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := funext fun _ => Subtype.ext rfl

private theorem goodBundleType_nonempty {s : ℕ} (pos : 0 < s) :
    Nonempty (NonemptyBundleChoices s : Type) :=
  ⟨⟨{⟨0, pos⟩}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _⟩⟩⟩

theorem countMean_goodBlock (q : ℕ) {s : ℕ} (positive : 0 < s) :
    countMean (goodBlockSelections q s) bundleBlockSize = (q:ℝ)*s/(2*bundleHitMass s) := by
  let _ := goodBundleType_nonempty positive
  let f (_ : Fin q) (T : (NonemptyBundleChoices s : Type)) := (T.1.card : ℝ)
  rw [countMean_subtype]
  change countMean univ ((fun S : Fin q → (NonemptyBundleChoices s : Type) => ∑ i, f i (S i)) ∘
    goodBlockEquiv q s) = _
  rw [countMean_equiv, countMean_uniform_product]
  have loc (i : Fin q) : countMean univ (f i) = (s:ℝ)/(2*bundleHitMass s) := by
    rw [← countMean_subtype (NonemptyBundleChoices s) (fun T => (T.card : ℝ))]
    exact (countMean_nonemptyBundle s (fun k => (k:ℝ))).trans (nonemptyBundleMean_size s)
  simp only [loc, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  ring

theorem countVariance_goodBlock (q : ℕ) {s : ℕ} (positive : 0 < s) :
    countSecondMoment (goodBlockSelections q s) bundleBlockSize
      (countMean (goodBlockSelections q s) bundleBlockSize) ≤ (q:ℝ)*s/4 := by
  let _ := goodBundleType_nonempty positive
  let f (_ : Fin q) (T : (NonemptyBundleChoices s : Type)) := (T.1.card : ℝ)
  let μ := countMean (goodBlockSelections q s) bundleBlockSize
  have eq : μ = ∑ i, countMean univ (f i) := by
    unfold μ
    rw [countMean_subtype]
    change countMean univ ((fun S : Fin q → (NonemptyBundleChoices s : Type) => ∑ i, f i (S i)) ∘
      goodBlockEquiv q s) = _
    rw [countMean_equiv, countMean_uniform_product]
  change countSecondMoment (goodBlockSelections q s) bundleBlockSize μ ≤ _
  rw [countSecondMoment, countMean_subtype]
  change countMean univ ((fun S : Fin q → (NonemptyBundleChoices s : Type) =>
    ((∑ i, f i (S i))-μ)^2) ∘ goodBlockEquiv q s) ≤ _
  rw [countMean_equiv, eq]
  change countSecondMoment univ (fun (S : Fin q → (NonemptyBundleChoices s : Type)) => ∑ i, f i (S i))
    (∑ i, countMean univ (f i)) ≤ _
  rw [countSecondMoment_uniform_product]
  calc
    _ ≤ ∑ _i : Fin q, (s:ℝ)/4 := by
      apply sum_le_sum
      intro i _
      have bound := countVariance_nonemptyBundle positive
      dsimp only at bound
      rw [countMean_subtype (NonemptyBundleChoices s) (fun T => (T.card : ℝ)),
        countSecondMoment, countMean_subtype (NonemptyBundleChoices s)] at bound
      exact bound
    _ = _ := by simp; ring

theorem countMean_allBlock (q s : ℕ) :
    countMean (univ : Finset (BlockChoices q s)) bundleBlockSize = (q:ℝ)*s/2 := by
  rw [show bundleBlockSize (q:=q) (s:=s) = (fun f : BlockChoices q s => ∑ i, ((f i).card : ℝ)) from rfl,
    countMean_uniform_product (I:=Fin q) (C:=fun _ => Finset (Fin s)) (fun _ T => (T.card : ℝ))]
  simp only [countMean_allBundle_size, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  ring

theorem countVariance_allBlock (q s : ℕ) :
    countSecondMoment (univ : Finset (BlockChoices q s)) bundleBlockSize ((q:ℝ)*s/2) =
      (q:ℝ)*s/4 := by
  have center : (q:ℝ)*s/2 = ∑ _i : Fin q, (s:ℝ)/2 := by simp; ring
  rw [center, ← countMean_allBundle_size s]
  change countSecondMoment univ (fun x : BlockChoices q s => ∑ i, (x i).card)
    (∑ _i : Fin q, countMean univ (fun x : Finset (Fin s) => (x.card : ℝ))) = _
  rw [countSecondMoment_uniform_product (I:=Fin q) (C:=fun _ => Finset (Fin s))
    (fun _ T => (T.card : ℝ))]
  simp only [countMean_allBundle_size, countVariance_allBundle, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin]
  ring

/-- The conditional variance on the bad choices is at most the unconditional
variance divided by the bad fraction. -/
theorem countVariance_badBlock (q s : ℕ) (present : (badBlockSelections q s).Nonempty) :
    countSecondMoment (badBlockSelections q s) bundleBlockSize
      (countMean (badBlockSelections q s) bundleBlockSize) ≤
      ((Fintype.card (BlockChoices q s) : ℝ)/(badBlockSelections q s).card) * ((q:ℝ)*s/4) := by
  have bound := countVariance_condition_le (subset_univ (badBlockSelections q s)) present
    bundleBlockSize ((q:ℝ)*s/2)
  simpa only [card_univ, countVariance_allBlock] using bound

theorem goodBlockSelections_card (q s : ℕ) :
    (goodBlockSelections q s).card = (2^s-1)^q := by
  have all : allBundleSelections q s = univ := eq_univ_of_forall (mem_allBundleSelections (q:=q) (s:=s))
  simpa [all, goodBlockSelections] using card_good_bundle_block q s

theorem goodBlockSelections_nonempty (q : ℕ) {s : ℕ} (hs : 0 < s) :
    (goodBlockSelections q s).Nonempty :=
  ⟨fun _ => {⟨0, hs⟩}, mem_filter.mpr ⟨mem_univ _, fun _ => singleton_nonempty _⟩⟩

theorem badBlockSelections_nonempty {q : ℕ} (s : ℕ) (hq : 0 < q) :
    (badBlockSelections q s).Nonempty := by
  refine ⟨fun _ => ∅, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
  intro h
  exact (mem_filter.mp h).2 ⟨0, hq⟩ |>.ne_empty rfl

theorem goodBlockSelections_fraction (q s : ℕ) :
    ((goodBlockSelections q s).card : ℝ) / Fintype.card (BlockChoices q s) = bundleHitMass s ^ q := by
  have pow1 : 1 ≤ (2:ℕ)^s := Nat.one_le_pow s 2 (by decide)
  have all : Fintype.card (BlockChoices q s) = (2^s)^q := by
    simp [BlockChoices, Fintype.card_finset]
  rw [goodBlockSelections_card, all,
    Nat.cast_pow, Nat.cast_pow, ← div_pow, Nat.cast_sub pow1, Nat.cast_pow, Nat.cast_one,
    Nat.cast_ofNat, sub_div, div_self (by positivity : (2:ℝ)^s ≠ 0)]
  rw [bundleHitMass, div_pow, one_pow]

theorem countMean_good_badBlock_gap {q s : ℕ} (width : 0 < s) (count : 0 < q) :
    countMean (goodBlockSelections q s) bundleBlockSize -
        countMean (badBlockSelections q s) bundleBlockSize =
      (s:ℝ)*q*(1/2 : ℝ)^s /
        (2*(1-(1/2 : ℝ)^s)*(1-bundleHitMass s ^ q)) := by
  have mix := countMean_mixture (subset_univ (goodBlockSelections q s))
    (univ_nonempty : (univ : Finset (BlockChoices q s)).Nonempty)
    (goodBlockSelections_nonempty q width) (badBlockSelections_nonempty s count) bundleBlockSize
  rw [card_univ, goodBlockSelections_fraction, countMean_allBlock] at mix
  have rsmall : (1/2 : ℝ)^s < 1 := pow_lt_one₀ (by norm_num) (by norm_num) width.ne'
  have hitRange : 0 ≤ bundleHitMass s ∧ bundleHitMass s < 1 := by
    unfold bundleHitMass
    exact ⟨sub_nonneg.mpr rsmall.le, sub_lt_self _ (by positivity)⟩
  apply bundle_good_bad_mean_gap rsmall (pow_lt_one₀ hitRange.1 hitRange.2 count.ne')
  · simpa only [badBlockSelections, mul_comm (s:ℝ) q] using mix
  · rw [countMean_goodBlock q width, mul_comm (s:ℝ) q]
    rfl

/-- Good and bad block means differ by between 350 and 360 times the
bundle width at the selected cost. -/
theorem selectedBlock_gap_bounds {q s : ℕ} (width : 14 ≤ s) (cost : NearBundleTarget s q) :
    let gap := countMean (goodBlockSelections q s) bundleBlockSize -
      countMean (badBlockSelections q s) bundleBlockSize
    350*(s:ℝ) ≤ gap ∧ gap ≤ 360*(s:ℝ) := by
  have gap := countMean_good_badBlock_gap (by omega : 0 < s) cost.positive
  have bound := bundleMeanGap_perWidth width cost.1 cost.2
  have s0 : 0 ≤ (s:ℝ) := Nat.cast_nonneg _
  dsimp only
  rw [gap, mul_assoc ((s:ℝ)) q, mul_div_assoc]
  exact ⟨by simpa only [mul_comm (350:ℝ) (s:ℝ)] using
    mul_le_mul_of_nonneg_left bound.1 s0,
    by simpa only [mul_comm (360:ℝ) (s:ℝ)] using
      mul_le_mul_of_nonneg_left bound.2 s0⟩

/-- The bad status has probability at least one half, so its variance is
at most half the number of variable vertices in the block. -/
theorem selectedBlock_badVariance_le {q s : ℕ} (width : 14 ≤ s)
    (cost : NearBundleTarget s q) :
    countSecondMoment (badBlockSelections q s) bundleBlockSize
      (countMean (badBlockSelections q s) bundleBlockSize) ≤ (q:ℝ)*s/2 := by
  have width' : 0 < s := by omega
  let β := bundleHitMass s ^ q
  let N : ℝ := Fintype.card (BlockChoices q s)
  let B : ℝ := (badBlockSelections q s).card
  have B0 : 0 < B := by
    dsimp only [B]
    exact_mod_cast card_pos.mpr (badBlockSelections_nonempty s cost.positive)
  have N0 : 0 < N := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (BlockChoices q s))
  have βp : 0 < β := by
    dsimp only [β]
    rw [bundleGoodMass_eq_exp s q width']
    exact Real.exp_pos _
  have range := (bundleBadRatio_bounds width' cost.1 cost.2).1
  change Real.exp 709 ≤ β⁻¹-1 at range
  have inverse : (2:ℝ) ≤ β⁻¹ := by linarith only [range, Real.add_one_le_exp 709]
  have half : β ≤ 1/2 := by
    rw [← one_div] at inverse
    have mul := (le_div_iff₀ βp).mp inverse
    linarith only [mul]
  have total : B + ((goodBlockSelections q s).card : ℝ) = N := by
    have h := card_sdiff_add_card_eq_card (subset_univ (goodBlockSelections q s))
    simpa only [B, N, badBlockSelections, Nat.cast_add, card_univ] using congrArg (Nat.cast : ℕ → ℝ) h
  have good := (div_eq_iff N0.ne').mp (goodBlockSelections_fraction q s)
  change ((goodBlockSelections q s).card : ℝ) = β * N at good
  have ratio : N/B ≤ 2 := by
    apply (div_le_iff₀ B0).mpr
    nlinarith only [total, good, mul_le_mul_of_nonneg_right half N0.le]
  exact (countVariance_badBlock q s (badBlockSelections_nonempty s cost.positive)).trans
    ((mul_le_mul_of_nonneg_right ratio (show 0 ≤ (q:ℝ)*s/4 by positivity)).trans_eq (by ring))

end DominationUnimodality
