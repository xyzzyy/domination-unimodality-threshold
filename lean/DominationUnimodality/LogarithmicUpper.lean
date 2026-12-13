module

public import DominationUnimodality.QuantitativeUpper
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The logarithmic parameter choice for the unimodality upper bound. -/

@[expose] public section

open Finset

namespace DominationUnimodality

noncomputable def logarithmicCutoff (n : ℕ) : ℕ :=
  ⌈(1 / 2 : ℝ) * Real.logb 2 n + Real.logb 2 (Real.logb 2 n) + 12⌉₊

noncomputable def longWitnessCutoff (n : ℕ) : ℕ :=
  ⌈10 * Real.logb 2 n⌉₊

private theorem logb_two_le_four_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 x ≤ 4 * Real.sqrt x := by
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logHalf : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have bound := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at bound
  rw [Real.logb, div_le_iff₀ logPos]
  nlinarith only [bound, mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr logHalf)]

private theorem half_pow_le_inv {x : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ (2 : ℝ)^k) :
    (1 / 2 : ℝ)^k ≤ 1 / x := by
  rw [one_div, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le hx h

private theorem exp_half_le_two' : Real.exp (1 / 2 : ℝ) ≤ 2 :=
  (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)

set_option maxHeartbeats 700000 in
/-- The finite numerical hypotheses hold for the paper's logarithmic cutoff.
The coarse explicit lower bound on the order keeps the numerical proof simple. -/
theorem logarithmic_upperBoundParameters {n : ℕ} (big : 2 ^ 65536 ≤ n) :
    UpperBoundParameters n n (logarithmicCutoff n) (longWitnessCutoff n) := by
  let s := Real.sqrt n
  let L := Real.logb 2 n
  let ℓ := logarithmicCutoff n
  let M := longWitnessCutoff n
  have nPos : (0 : ℝ) < n := by
    exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) 65536).trans_le big
  have nBig : (2 : ℝ)^65536 ≤ n := by exact_mod_cast big
  have Lbig : (65536 : ℝ) ≤ L := by
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (pow_pos (by norm_num : (0 : ℝ) < 2) 65536) nBig
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have Lpos : 0 < L := by linarith
  have sBig : (67108864 : ℝ) ≤ s := by
    have n52 : (2 : ℝ)^52 ≤ n :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 52 ≤ 65536)).trans nBig
    apply Real.le_sqrt_of_sq_le
    exact (show (67108864 : ℝ)^2 = (2 : ℝ)^52 by norm_num).le.trans n52
  have sPos : 0 < s := by linarith
  have sSq : s^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have Lgrowth : L ≤ 8 * Real.sqrt s := by
    have h := logb_two_le_four_sqrt sPos.le
    change Real.logb 2 n ≤ _
    rw [← sSq, Real.logb_pow]
    norm_num
    linarith
  have logLpos : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have cutoffPos : 0 ≤ (1 / 2 : ℝ) * L + Real.logb 2 L + 12 := by linarith
  have ceilLo : (1 / 2 : ℝ) * L + Real.logb 2 L + 12 ≤ (ℓ : ℝ) := Nat.le_ceil _
  have ceilHi : (ℓ : ℝ) ≤ (1 / 2 : ℝ) * L + Real.logb 2 L + 13 := by
    have hceil : (ℓ : ℝ) < ((1 / 2 : ℝ) * L + Real.logb 2 L + 12) + 1 :=
      Nat.ceil_lt_add_one cutoffPos
    linarith only [hceil]
  have ℓTwo : 2 ≤ ℓ := by
    have hl : (2 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast hl
  have ℓUpper : (ℓ : ℝ) ≤ 2 / 3 * L := by
    have root := logb_two_le_four_sqrt Lpos.le
    have sq := Real.sq_sqrt Lpos.le
    have large : 256 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith only [ceilHi, root, sq, large,
      mul_nonneg (Real.sqrt_nonneg L) (sub_nonneg.mpr large)]
  have rBig : 8192 ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by linarith)
  have rSq := Real.sq_sqrt sPos.le
  have space : 8 * (ℓ : ℝ) + 1 ≤ s := by
    nlinarith only [rBig, rSq, ℓUpper, Lgrowth,
      mul_nonneg (Real.sqrt_nonneg s) (sub_nonneg.mpr rBig)]
  have mLo : 10 * L ≤ (M : ℝ) := Nat.le_ceil _
  have mHi : (M : ℝ) ≤ 10 * L + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * L)).le
  have short : (M : ℝ) ≤ s / 96 := by
    nlinarith only [mHi, Lgrowth, rBig, rSq,
      mul_nonneg (Real.sqrt_nonneg s) (sub_nonneg.mpr rBig)]
  have powL : (2 : ℝ) ^ L = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) nPos
  have powHalf : (2 : ℝ) ^ ((1 / 2 : ℝ) * L) = s := by
    rw [mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), powL, ← Real.sqrt_eq_rpow]
  have powScale : (2 : ℝ) ^ ((1 / 2 : ℝ) * L + Real.logb 2 L + 12) = 4096 * s * L := by
    rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ)), Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
      powHalf, Real.rpow_logb (by norm_num) (by norm_num) Lpos]
    norm_num
    ring
  have inverse : (1 / 2 : ℝ)^ℓ ≤ 1 / (4096 * s * L) := by
    apply half_pow_le_inv (by positivity)
    rw [← powScale, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ceilLo
  have first : firstMomentCap n ℓ ≤ s / 768 := by
    unfold firstMomentCap
    calc
      _ ≤ 8 * (n : ℝ) * (ℓ : ℝ) * (1 / (4096 * s * L)) :=
        mul_le_mul_of_nonneg_left inverse (by positivity)
      _ ≤ 8 * (n : ℝ) * (2 / 3 * L) * (1 / (4096 * s * L)) := by gcongr
      _ = _ := by rw [← sSq]; field_simp; ring
  have first_nonneg : 0 ≤ firstMomentCap n ℓ := by unfold firstMomentCap; positivity
  have pair : pairMomentCap n ℓ = 2 * (ℓ : ℝ) * firstMomentCap n ℓ := by
    unfold firstMomentCap pairMomentCap
    ring
  have shortBudget :
      32 * s * firstMomentCap n ℓ +
        (32 / 3) * (firstMomentCap n ℓ + 2 * pairMomentCap n ℓ) ≤ (n : ℝ) / 16 := by
    rw [pair]
    have term1 := mul_le_mul_of_nonneg_left first (by positivity : 0 ≤ 32 * s)
    have term2 : firstMomentCap n ℓ + 2 * (2 * (ℓ : ℝ) * firstMomentCap n ℓ) ≤ (n : ℝ)/768 := calc
      _ = (1 + 4 * (ℓ : ℝ)) * firstMomentCap n ℓ := by ring
      _ ≤ s * (s / 768) := mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) first
        first_nonneg sPos.le
      _ = _ := by rw [← sSq]; ring
    nlinarith only [term1, term2, sSq, nPos]
  have tails : (1 / 2 + 2 / s) ^ ℓ ≤ 2 * (1 / 2 : ℝ)^ℓ := by
    have additive : 1 + 4 / s ≤ Real.exp (4 / s) := by
      simpa only [add_comm (4 / s)] using Real.add_one_le_exp (4 / s)
    have powExp := pow_le_pow_left₀
      (show 0 ≤ 1 + 4 / s by positivity) additive ℓ
    have expBound : (ℓ : ℝ) * (4 / s) ≤ 1 / 2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ sPos).mpr
      linarith
    calc
      _ = ((1 / 2 : ℝ) * (1 + 4 / s))^ℓ := by congr 1; ring
      _ = (1 / 2 : ℝ)^ℓ * (1 + 4 / s)^ℓ := mul_pow _ _ _
      _ ≤ (1 / 2 : ℝ)^ℓ * (Real.exp (4 / s))^ℓ := mul_le_mul_of_nonneg_left
        powExp (by positivity)
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr expBound).trans exp_half_le_two')
          (by positivity)
  have large_n : (1024 : ℝ) ≤ n := by nlinarith only [sBig, sSq, mul_nonneg sPos.le (sub_nonneg.mpr sBig)]
  have longInv : (1 / 2 : ℝ)^(M + 1) ≤ 1 / (n : ℝ)^10 := by
    apply half_pow_le_inv (by positivity)
    have eq : (2 : ℝ) ^ (10 * L) = (n : ℝ)^10 := by
      rw [mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), powL]
      norm_num
    rw [← eq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have longSmall : longWitnessCap n M ≤ 1 / (n : ℝ)^8 := by
    have hm : 8 * ((M + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      nlinarith only [short, sBig, sSq, mul_nonneg sPos.le (sub_nonneg.mpr sBig)]
    unfold longWitnessCap
    calc
      _ ≤ 8 * (n : ℝ) * (M + 1 : ℕ) * (1 / (n : ℝ)^10) :=
        mul_le_mul_of_nonneg_left longInv (by positivity)
      _ ≤ (n : ℝ)^2 * (1 / (n : ℝ)^10) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith only [mul_le_mul_of_nonneg_left hm nPos.le]
      _ = _ := by field_simp
  have longBudget : 4 * (n : ℝ)^2 * longWitnessCap n M ≤ (n : ℝ) / 16 * targetRankMass n := by
    have ceiling : (⌈s⌉₊ : ℝ) ≤ s + 1 := (Nat.ceil_lt_add_one sPos.le).le
    have denom : 2 * (⌈s⌉₊ : ℝ) + 1 ≤ n := by
      nlinarith only [ceiling, sBig, sSq, mul_nonneg sPos.le (sub_nonneg.mpr sBig)]
    have mode : (3 / 4 : ℝ) / n ≤ targetRankMass n := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity) denom
    have high : (1024 : ℝ) ≤ (n : ℝ)^6 :=
      large_n.trans (le_self_pow₀ (by linarith only [large_n]) (by decide))
    calc
      _ ≤ 4 * (n : ℝ)^2 * (1 / (n : ℝ)^8) :=
        mul_le_mul_of_nonneg_left longSmall (by positivity)
      _ = 4 / (n : ℝ)^6 := by field_simp
      _ ≤ (3 / 64 : ℝ) := by apply (div_le_iff₀ (by positivity)).mpr; linarith
      _ = (n : ℝ) / 16 * ((3 / 4) / n) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left mode (by positivity)
  have repair : n * (ℓ + 1) ≤ 4 ^ ℓ := by
    have weak : firstMomentCap n ℓ ≤ 8 * s := first.trans (by linarith)
    have hpow : (s * (ℓ : ℝ)) ≤ (2 : ℝ)^ℓ := by
      unfold firstMomentCap at weak
      rw [one_div (2 : ℝ), inv_pow, ← div_eq_mul_inv] at weak
      have hw := (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^ℓ)).mp weak
      apply (mul_le_mul_iff_left₀ (show 0 < 8 * s by positivity)).mp
      nlinarith only [hw, congrArg (fun x : ℝ => x * (ℓ : ℝ)) sSq]
    have square := pow_le_pow_left₀ (show 0 ≤ s * (ℓ : ℝ) by positivity) hpow 2
    rw [mul_pow, sSq, ← pow_mul, Nat.mul_comm ℓ 2, pow_mul] at square
    norm_num at square
    have castSquare : n * ℓ^2 ≤ (4 : ℕ)^ℓ := by exact_mod_cast square
    apply (Nat.mul_le_mul_left _ ?_).trans castSquare
    rw [pow_two]
    exact (show ℓ + 1 ≤ 2 * ℓ by omega).trans (Nat.mul_le_mul_right _ ℓTwo)
  exact ⟨by linarith, ℓTwo, short, tails, first, shortBudget, longBudget, repair⟩

/-- Removing tests can only improve the numerical upper-bound conditions. -/
theorem UpperBoundParameters.of_tests_le {n tests tests' ℓ M : ℕ}
    (h : UpperBoundParameters n tests ℓ M) (le : tests' ≤ tests) :
    UpperBoundParameters n tests' ℓ M := by
  have hc : (tests' : ℝ) ≤ tests := by exact_mod_cast le
  have first : firstMomentCap tests' ℓ ≤ firstMomentCap tests ℓ := by
    unfold firstMomentCap
    gcongr
  have pair : pairMomentCap tests' ℓ ≤ pairMomentCap tests ℓ := by
    unfold pairMomentCap
    gcongr
  have long : longWitnessCap tests' M ≤ longWitnessCap tests M := by
    unfold longWitnessCap
    gcongr
  refine ⟨h.large, h.minSize, h.shortSize, h.smallTail, first.trans h.firstSmall, ?_, ?_, ?_⟩
  · exact (show _ ≤ 32 * Real.sqrt n * firstMomentCap tests ℓ +
      (32 / 3) * (firstMomentCap tests ℓ + 2 * pairMomentCap tests ℓ) by gcongr).trans h.shortBudget
  · exact (mul_le_mul_of_nonneg_left long (by positivity)).trans h.longBudget
  · exact (Nat.mul_le_mul_right _ le).trans h.repairBudget

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The logarithmic upper bound for a hitting-set polynomial with at most n tests. -/
theorem unimodal_hits_of_logarithmicCutoff (family : Finset (Finset α))
    (big : 2 ^ 65536 ≤ Fintype.card α) (count : family.card ≤ Fintype.card α)
    (size : ∀ e ∈ family, logarithmicCutoff (Fintype.card α) ≤ e.card) :
    UnimodalThrough (rankPolynomial (hits family)).coeff (Fintype.card α) :=
  unimodal_hits_of_upperBoundParameters family
    ((logarithmic_upperBoundParameters big).of_tests_le count) size

/-- The minimum-degree upper bound for ordinary and total domination. The
closed-neighborhood case counts the vertex itself as one more element. -/
theorem unimodal_dominationPolynomial_of_logarithmicCutoff (G : SimpleGraph α)
    [DecidableRel G.Adj] (closed : Bool) (big : 2 ^ 65536 ≤ Fintype.card α)
    (degree : ∀ v, logarithmicCutoff (Fintype.card α) ≤
      ((univ : Finset α).filter (G.Adj v)).card + if closed then 1 else 0) :
    UnimodalThrough (dominationPolynomial G closed).coeff (Fintype.card α) := by
  apply unimodal_hits_of_logarithmicCutoff _ big (card_neighborhoodFamily_le G closed)
  intro e he
  obtain ⟨v, _, rfl⟩ := mem_image.mp he
  have notAdjacent : v ∉ (univ : Finset α).filter (G.Adj v) := by simp
  cases closed <;> simpa [card_insert_of_notMem notAdjacent] using degree v

end DominationUnimodality
