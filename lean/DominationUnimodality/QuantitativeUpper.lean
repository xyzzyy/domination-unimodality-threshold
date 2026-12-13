module

public import DominationUnimodality.BinomialMode
public import DominationUnimodality.GraphPolynomials
public import DominationUnimodality.MomentEstimates
public import DominationUnimodality.RankMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite criterion for unimodality, with explicit numerical hypotheses. -/

@[expose] public section

open Finset

namespace DominationUnimodality

noncomputable def firstMomentCap (tests ℓ : ℕ) : ℝ := 8 * tests * ℓ * (1 / 2) ^ ℓ

noncomputable def pairMomentCap (tests ℓ : ℕ) : ℝ := 16 * tests * (ℓ : ℝ)^2 * (1 / 2) ^ ℓ

noncomputable def longWitnessCap (tests M : ℕ) : ℝ := 8 * tests * (M + 1 : ℕ) * (1 / 2) ^ (M + 1)

noncomputable def targetRankMass (n : ℕ) : ℝ :=
  (3 / 4) / (2 * (⌈Real.sqrt n⌉₊ : ℕ) + 1 : ℝ)

/-- The numerical hypotheses for the upper bound on a hitting-set sequence.
They separate the finite probability proof from the choice of logarithmic parameters. -/
structure UpperBoundParameters (n tests ℓ M : ℕ) : Prop where
  large : 32 ≤ Real.sqrt n
  minSize : 2 ≤ ℓ
  shortSize : (M : ℝ) ≤ Real.sqrt n / 96
  smallTail : (1 / 2 + 2 / Real.sqrt n) ^ ℓ ≤ 2 * (1 / 2 : ℝ) ^ ℓ
  firstSmall : firstMomentCap tests ℓ ≤ Real.sqrt n / 768
  shortBudget : 32 * Real.sqrt n * firstMomentCap tests ℓ +
    (32 / 3) * (firstMomentCap tests ℓ + 2 * pairMomentCap tests ℓ) ≤ (n : ℝ) / 16
  longBudget : 4 * (n : ℝ)^2 * longWitnessCap tests M ≤ (n : ℝ) / 16 * targetRankMass n
  repairBudget : tests * (ℓ + 1) ≤ 4 ^ ℓ

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 :=
  (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)

set_option maxHeartbeats 900000 in
/-- The conditional raw second moment at each middle rank satisfies the
bound needed by the no-valley argument. -/
theorem middle_moment_le (family : Finset (Finset α)) {ℓ M k : ℕ}
    (h : UpperBoundParameters (Fintype.card α) family.card ℓ M)
    (size : ∀ e ∈ family, ℓ ≤ e.card)
    (klo : Fintype.card α ≤ 2 * k) (khi : 4 * k ≤ 3 * Fintype.card α + 3) :
    meanEssentialSq (hits family) k ≤ (Fintype.card α : ℚ) / 8 := by
  let n := Fintype.card α
  let t := Real.sqrt n
  let d := t⁻¹
  let p0 : ℝ := (k : ℝ) / n
  let pm := p0 - 2 * d
  let pq := p0 - d
  let p1 := p0 + d
  let p2 := p0 + 2 * d
  let H : ℝ → ℝ := fun p => bernoulliMass p (hits family)
  let U := firstMomentCap family.card ℓ
  let V := pairMomentCap family.card ℓ
  let F := rankFraction (hits family) k
  have tLarge : 32 ≤ t := h.large
  have tpos : 0 < t := by linarith
  have ds : d * t = 1 := inv_mul_cancel₀ tpos.ne'
  have dpos : 0 < d := inv_pos.mpr tpos
  have tSq : t^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have largeN : (1024 : ℝ) ≤ n := by
    nlinarith only [tLarge, tSq, mul_nonneg (sub_nonneg.mpr tLarge) tpos.le]
  have npos : (0 : ℝ) < n := by linarith
  have dn : (n : ℝ) * d = t := by rw [← tSq, pow_two, mul_assoc]; rw [mul_comm t d, ds, mul_one]
  have dsmall : d ≤ 1 / 32 := by
    nlinarith only [ds, mul_nonneg dpos.le (sub_nonneg.mpr tLarge)]
  have kn : k < n := by
    have hN : 1024 ≤ n := by exact_mod_cast largeN
    omega
  have p0n : (n : ℝ) * p0 = k := by dsimp [p0]; field_simp
  have p0lo : 1 / 2 ≤ p0 := by
    dsimp [p0]
    apply (le_div_iff₀ npos).mpr
    have hc : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast klo
    linarith
  have p0hi : p0 ≤ 3 / 4 + 3 / (4 * (n : ℝ)) := by
    dsimp [p0]
    apply (div_le_iff₀ npos).mpr
    have hc : 4 * (k : ℝ) ≤ 3 * (n : ℝ) + 3 := by exact_mod_cast khi
    have mulCancel : (3 / (4 * (n : ℝ))) * n = 3 / 4 := by field_simp
    rw [add_mul, mulCancel]
    linarith
  have smallCorrection : 3 / (4 * (n : ℝ)) ≤ 1 / 32 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have pmlo : 1 / 3 ≤ pm := by dsimp [pm]; linarith
  have pmpos : 0 < pm := by linarith
  have p2upper : p2 < 1 := by dsimp [p2]; linarith
  have full : hits family (univ : Finset α) := by
    intro e he empty
    have hEmpty : e = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun v hv => disjoint_right.mp empty hv (mem_univ v))
    have he' : e.card = 0 := by rw [hEmpty, card_empty]
    have := size e he
    have := h.minSize
    omega
  have envelope (p : ℝ) (hp : p ∈ Set.Icc pm p2) :
      weightedMoment (hits family) p (fun s => (essential (hits family) s).card) ≤ H p * U ∧
      weightedMoment (hits family) p (fun s => (obstructingPairs (hits family) s).card) ≤ H p * V := by
    have hp0 := pmpos.le.trans hp.1
    have hp1 := hp.2.trans p2upper.le
    have hq : 1 / 2 ≤ 1 / 2 + 2 * d := by linarith
    have below : 1 - p ≤ 1 / 2 + 2 * d := by dsimp [pm] at hp; linarith [hp.1]
    have small : (1 / 2 + 2 * d)^ℓ ≤ 2 * (1 / 2 : ℝ)^ℓ := by
      simpa only [d, t, div_eq_mul_inv] using h.smallTail
    exact ⟨weightedEssential_le family hp0 hp1 hq below (Nat.le_trans (by decide : 1 ≤ 2) h.minSize) size small,
      weightedObstructingPairs_le family hp0 hp1 hq below h.minSize size small⟩
  have near (p : ℝ) (hp : p ∈ Set.Icc pm p2) : H p ≤ 2 * H pm := by
    have growth := bernoulliMass_growth (hits family) (hits_monotone family) full pmpos hp.1
      (hp.2.trans p2upper.le) (fun r hr => (envelope r ⟨hr.1, hr.2.trans hp.2⟩).1)
    change H p ≤ H pm * Real.exp (U / pm * (p - pm)) at growth
    have firstSmall : U ≤ t / 768 := h.firstSmall
    have aBound : U / pm ≤ 3 * t / 768 := by
      apply (div_le_iff₀ pmpos).mpr
      nlinarith only [firstSmall, mul_nonneg (sub_nonneg.mpr pmlo) tpos.le]
    have length : p - pm ≤ 4 * d := by dsimp [pm, p2] at *; linarith [hp.2]
    have expBound : U / pm * (p - pm) ≤ 1 / 2 :=
      (mul_le_mul aBound length (sub_nonneg.mpr hp.1) (by positivity)).trans (by nlinarith only [ds])
    have hH : 0 ≤ H pm := bernoulliMass_nonneg _ pmpos.le (hp.1.trans (hp.2.trans p2upper.le))
    exact growth.trans (by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr expBound).trans exp_half_le_two) hH)
  have pmq : pm ≤ pq := by dsimp [pm, pq]; linarith
  have qp2 : pq ≤ p2 := by dsimp [pq, p2]; linarith
  have gap : 1 ≤ (pq - pm) * ((k : ℝ) - (n : ℝ) * pq) := by
    dsimp [pq, pm]
    rw [mul_sub (n : ℝ) p0 d, p0n, dn]
    nlinarith only [ds]
  have lower := bernoulliMass_le_two_rankFraction (hits family) (hits_monotone family)
    pmpos.le pmq (pmpos.trans_le pmq) (qp2.trans_lt p2upper) kn.le gap (near pq ⟨pmq, qp2⟩)
  change H pm ≤ 2 * F at lower
  have F0 : 0 ≤ F := rankFraction_nonneg _ _
  have pmMass : 0 < H pm := bernoulliMass_pos_of_univ _ pmpos (pmq.trans (qp2.trans p2upper.le)) full
  have Fpos : 0 < F := by linarith
  have uniformH (p : ℝ) (hp : p ∈ Set.Icc pm p2) : H p ≤ 4 * F := by linarith [near p hp]
  have p12 : p1 < p2 := by dsimp [p1, p2]; linarith
  have mp1 : pm ≤ p1 := by dsimp [pm, p1]; linarith
  have nonnegU : 0 ≤ U := by unfold U firstMomentCap; positivity
  have nonnegV : 0 ≤ V := by unfold V pairMomentCap; positivity
  obtain ⟨p, hp, upper⟩ := exists_weightedEssentialSq_le (hits family) (hits_monotone family)
    (pmpos.trans_le mp1) p12 p2upper.le nonnegU (by positivity : 0 ≤ 4 * F)
    (fun r hr => (envelope r ⟨mp1.trans hr.1, hr.2⟩).1.trans
      (mul_le_mul_of_nonneg_right (uniformH r ⟨mp1.trans hr.1, hr.2⟩) nonnegU))
    (fun r hr => (envelope r ⟨mp1.trans hr.1, hr.2⟩).2.trans
      (mul_le_mul_of_nonneg_right (uniformH r ⟨mp1.trans hr.1, hr.2⟩) nonnegV))
  let good (r : ℕ) := k ≤ r ∧ (r : ℝ) ≤ k + 3 * t
  have centerLo : (k : ℝ) + t ≤ (n : ℝ) * p := by
    have := mul_le_mul_of_nonneg_left hp.1.le npos.le
    dsimp [p1] at this
    rw [mul_add, p0n, dn] at this
    exact this
  have centerHi : (n : ℝ) * p ≤ (k : ℝ) + 2 * t := by
    have := mul_le_mul_of_nonneg_left hp.2.le npos.le
    dsimp [p2] at this
    rw [mul_add, ← mul_assoc, mul_comm (n : ℝ) (2 : ℝ), mul_assoc, dn, p0n] at this
    exact this
  have pNonneg := (pmpos.le.trans mp1).trans hp.1.le
  have pUnder := hp.2.le.trans p2upper.le
  have mass := three_quarters_le_binomialMass_window n pNonneg pUnder tpos tSq.ge good (by
    intro r _ outside
    have sep : r < k ∨ (k : ℝ) + 3 * t < r := by
      simpa only [good, not_and_or, not_le] using outside
    obtain hl | hh := sep
    · have hc : (r : ℝ) ≤ k := by exact_mod_cast hl.le
      rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith)
  have rCoeff : 0 ≤ (1 / (6 * t) : ℝ) := by positivity
  have rCoeff' : (1 / (6 * t) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  let S : ℕ → ℝ := rankAverage (fun s => (shortEssentialPairs family M s).card)
  have survives (r : ℕ) (hr : r ≤ n) (rg : good r) : (1 / 2) * S k ≤ S r := by
    have hkcast : 4 * (k : ℝ) ≤ 3 * (n : ℝ) + 3 := by exact_mod_cast khi
    have tquad : 0 ≤ t * (t - 32) := mul_nonneg tpos.le (sub_nonneg.mpr tLarge)
    have space : (n : ℝ) / 8 ≤ (n : ℝ) - r := by nlinarith only [tquad, tSq, hkcast, rg.2, tLarge]
    have hcut : 2 * (M : ℝ) ≤ (1 / (6 * t)) * ((n : ℝ) - r) := by
      have shortSize : (M : ℝ) ≤ t / 96 := h.shortSize
      have hstep : t / 48 = (1 / (6 * t)) * ((n : ℝ) / 8) := by rw [← tSq]; field_simp; ring
      calc
        _ ≤ t / 48 := by linarith
        _ = _ := hstep
        _ ≤ _ := mul_le_mul_of_nonneg_left space rCoeff
    have grows := rankAverage_shortEssentialPairs_ge family M rg.1 hr rCoeff rCoeff' hcut
    have distance : ((r - k : ℕ) : ℝ) * (1 / (6 * t)) ≤ 1 / 2 := by
      rw [Nat.cast_sub rg.1, ← mul_div_assoc, mul_one]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [rg.2]
    exact (mul_le_mul_of_nonneg_right (by linarith only [distance])
      (rankAverage_nonneg (fun s => Nat.cast_nonneg _) k)).trans grows
  have lowerSq := three_eighths_rankShort_le_weightedEssentialSq family M k pNonneg pUnder good mass survives
  change (3 / 8) * S k ≤ _ at lowerSq
  have span : p2 - p1 = d := by dsimp [p2, p1]; ring
  have p2lo : 1 / 3 ≤ p2 := pmlo.trans (mp1.trans p12.le)
  have mainTerm : 4 * F * U / p2 / (p2 - p1) ≤ 4 * F * U * (3 * t) := by
    rw [span, show d = t⁻¹ by rfl, div_inv_eq_mul]
    have bound : 4 * F * U / p2 ≤ 4 * F * U * 3 := by
      apply (div_le_iff₀ (pmpos.trans_le (mp1.trans p12.le))).mpr
      nlinarith only [mul_nonneg (show 0 ≤ 4 * F * U by positivity) (sub_nonneg.mpr p2lo)]
    calc
      _ ≤ (4 * F * U * 3) * t := mul_le_mul_of_nonneg_right bound tpos.le
      _ = _ := by ring
  have shortBudget := mul_le_mul_of_nonneg_left h.shortBudget F0
  change F * (32 * t * U + (32 / 3) * (U + 2 * V)) ≤ F * ((n : ℝ) / 16) at shortBudget
  have Sbound : S k ≤ F * ((n : ℝ) / 16) := by
    nlinarith only [lowerSq, upper, mainTerm, shortBudget]
  let G := rankFraction (fun s => hits family s ∧ longWitnessEvent family M s) k
  let T := binomialMass n p0 k
  let W := longWitnessCap family.card M
  have p0member : p0 ∈ Set.Icc pm p2 := ⟨by dsimp [pm]; linarith, by dsimp [p2]; linarith⟩
  have W0 : 0 ≤ W := by unfold W longWitnessCap; positivity
  have long : T * G ≤ (4 * F) * W := by
    refine (binomialMass_mul_rankFraction_le _ (by linarith) (p0member.2.trans p2upper.le) kn.le).trans
      ((bernoulliMass_longWitness_le family M p0lo (p0member.2.trans p2upper.le)).trans
        (mul_le_mul_of_nonneg_right (uniformH p0 p0member) W0))
  have mode : targetRankMass n ≤ T := binomialMass_target_lower n kn
  have Tpos : 0 < T := (show 0 < targetRankMass n by unfold targetRankMass; positivity).trans_le mode
  have Gbound : (n : ℝ)^2 * G ≤ F * ((n : ℝ) / 16) := by
    apply (mul_le_mul_iff_left₀ Tpos).mp
    calc
      _ = (n : ℝ)^2 * (T * G) := by ring
      _ ≤ (n : ℝ)^2 * (4 * F * W) := mul_le_mul_of_nonneg_left long (sq_nonneg _)
      _ = F * (4 * (n : ℝ)^2 * W) := by ring
      _ ≤ F * ((n : ℝ) / 16 * targetRankMass n) := mul_le_mul_of_nonneg_left h.longBudget F0
      _ ≤ F * ((n : ℝ) / 16 * T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mode (by positivity)) F0
      _ = _ := by ring
  have total := rankFraction_mul_meanEssentialSq_le family M k
  change F * ((meanEssentialSq (hits family) k : ℚ) : ℝ) ≤ S k + (n : ℝ)^2 * G at total
  have bound : ((meanEssentialSq (hits family) k : ℚ) : ℝ) ≤ (n : ℝ) / 8 := by
    apply (mul_le_mul_iff_left₀ Fpos).mp
    linarith only [total, Sbound, Gbound]
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using bound

/-- All coefficients of the hitting-set polynomial are unimodal under the
finite numerical hypotheses above. -/
theorem unimodal_hits_of_upperBoundParameters (family : Finset (Finset α)) {ℓ M : ℕ}
    (h : UpperBoundParameters (Fintype.card α) family.card ℓ M)
    (size : ∀ e ∈ family, ℓ ≤ e.card) :
    UnimodalThrough (rankPolynomial (hits family)).coeff (Fintype.card α) :=
  unimodal_hits_of_middle_moment family size h.repairBudget
    (fun _ lo hi => middle_moment_le family h size lo hi)

end DominationUnimodality
