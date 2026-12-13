module

public import DominationUnimodality.ProductBounds
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from pointwise first-moment estimates to bounds on the growth of
the validity probability and on the raw second moment at an interior rate. -/

@[expose] public section

open Finset Set

namespace DominationUnimodality

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (Valid : Finset α → Prop) [DecidablePred Valid]

omit [DecidableEq α] in
/-- The validity event has positive mass if the full set is valid and the
sampling rate is positive. -/
theorem bernoulliMass_pos_of_univ {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (present : Valid univ) : 0 < bernoulliMass p Valid := by
  have singleton_le : bernoulliWeight p (univ : Finset α) ≤ bernoulliMass p Valid := by
    unfold bernoulliMass
    exact (by
      simpa [present] using
        (single_le_sum (s := (univ : Finset (Finset α)))
          (f := fun s => if Valid s then bernoulliWeight p s else 0)
          (fun s _ => by split <;> simp [bernoulliWeight_nonneg hp.le hp' s])
          (mem_univ (univ : Finset α))))
  have positive : 0 < bernoulliWeight p (univ : Finset α) := by
    simpa [bernoulliWeight] using pow_pos hp (Fintype.card α)
  exact positive.trans_le singleton_le

/-- For positive sampling rates the validity derivative is nonnegative. -/
theorem selectionDerivative_nonneg (upward : Monotone Valid)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    0 ≤ (selectionPolynomial Valid).derivative.eval p := by
  apply nonneg_of_mul_nonneg_right ?_ hp
  rw [selectionPolynomial_first_derivative Valid upward]
  exact sum_nonneg (fun s _ => mul_nonneg (bernoulliWeight_nonneg hp.le hp' s) (by positivity))

/-- The second derivative identity rewritten in terms of the raw second moment. -/
theorem weightedEssentialSq_eq (upward : Monotone Valid) (p : ℝ) :
    weightedMoment Valid p (fun s => ((essential Valid s).card : ℝ)^2) =
      p^2 * (selectionPolynomial Valid).derivative.derivative.eval p +
      weightedMoment Valid p (fun s => (essential Valid s).card) +
      2 * weightedMoment Valid p (fun s => (obstructingPairs Valid s).card) := by
  rw [selectionPolynomial_second_derivative Valid upward]
  simp only [weightedMoment, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  ring

/-- A uniform first-moment bound controls the growth of the validity mass. -/
theorem bernoulliMass_growth (upward : Monotone Valid) (present : Valid univ)
    {a b U : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (first : ∀ p ∈ Set.Icc a b,
      weightedMoment Valid p (fun s => (essential Valid s).card) ≤ bernoulliMass p Valid * U) :
    bernoulliMass b Valid ≤ bernoulliMass a Valid * Real.exp (U / a * (b - a)) := by
  by_cases equal : a = b
  · subst b
    simp
  have ab : a < b := lt_of_le_of_ne hab equal
  let P := selectionPolynomial Valid
  have positive (p : ℝ) (h : p ∈ Set.Icc a b) : 0 < P.eval p := by
    rw [selectionPolynomial_eval]
    exact bernoulliMass_pos_of_univ Valid (ha.trans_le h.1) (h.2.trans hb) present
  have deriv (p : ℝ) (h : p ∈ Set.Icc a b) :
      HasDerivAt (fun p => Real.log (P.eval p)) (P.derivative.eval p / P.eval p) p := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_log (positive p h).ne').comp p (P.hasDerivAt p)
  have hpcont : ContinuousOn (fun p => Real.log (P.eval p)) (Set.Icc a b) :=
    fun p hp => (deriv p hp).continuousAt.continuousWithinAt
  obtain ⟨p, hp, slope⟩ := exists_hasDerivAt_eq_slope _ _ ab hpcont
    (fun p hp => deriv p ⟨hp.1.le, hp.2.le⟩)
  have hp' : p ∈ Set.Icc a b := ⟨hp.1.le, hp.2.le⟩
  have bound : P.derivative.eval p / P.eval p ≤ U / a := by
    have w := first p hp'
    unfold weightedMoment at w
    rw [← selectionPolynomial_first_derivative Valid upward, ← selectionPolynomial_eval] at w
    apply (div_le_div_iff₀ (positive p hp') ha).mpr
    have der := selectionDerivative_nonneg Valid upward (ha.trans hp.1) (hp.2.le.trans hb)
    have ha' := mul_le_mul_of_nonneg_left hp.1.le der
    change p * P.derivative.eval p ≤ P.eval p * U at w
    linarith
  have logdiff : Real.log (P.eval b) - Real.log (P.eval a) ≤ U / a * (b - a) := by
    rw [slope] at bound
    exact (div_le_iff₀ (sub_pos.mpr ab)).mp bound
  have logle : Real.log (P.eval b) ≤ Real.log (P.eval a) + U / a * (b - a) := by linarith
  have := Real.exp_le_exp.mpr logle
  rw [Real.exp_log (positive b ⟨hab, le_rfl⟩), Real.exp_add,
    Real.exp_log (positive a ⟨le_rfl, hab⟩)] at this
  simpa only [P, selectionPolynomial_eval] using this

/-- If the first moment and the obstructing-pair moment are bounded on a rate
interval, the mean value theorem gives one rate with controlled second moment. -/
theorem exists_weightedEssentialSq_le (upward : Monotone Valid)
    {a b U V H : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hU : 0 ≤ U) (hH : 0 ≤ H)
    (first : ∀ p ∈ Set.Icc a b,
      weightedMoment Valid p (fun s => (essential Valid s).card) ≤ H * U)
    (pairs : ∀ p ∈ Set.Icc a b,
      weightedMoment Valid p (fun s => (obstructingPairs Valid s).card) ≤ H * V) :
    ∃ p ∈ Set.Ioo a b,
      weightedMoment Valid p (fun s => ((essential Valid s).card : ℝ)^2) ≤
        H * U / b / (b - a) + H * U + 2 * (H * V) := by
  let P := selectionPolynomial Valid
  obtain ⟨p, hp, slope⟩ := exists_hasDerivAt_eq_slope _ _ hab
    P.derivative.continuous.continuousOn (fun p _ => P.derivative.hasDerivAt p)
  refine ⟨p, hp, ?_⟩
  have bpos := ha.trans hab
  have bder := first b ⟨hab.le, le_rfl⟩
  unfold weightedMoment at bder
  rw [← selectionPolynomial_first_derivative Valid upward] at bder
  have bder' : P.derivative.eval b ≤ H * U / b := by
    apply (le_div_iff₀ bpos).mpr
    simpa only [P, mul_comm] using bder
  have ader := selectionDerivative_nonneg Valid upward ha (hab.le.trans hb)
  have dd : P.derivative.derivative.eval p ≤ H * U / b / (b - a) := by
    rw [slope]
    exact div_le_div_of_nonneg_right (by
      change 0 ≤ P.derivative.eval a at ader
      linarith) (sub_nonneg.mpr hab.le)
  have hp' : p ∈ Set.Icc a b := ⟨hp.1.le, hp.2.le⟩
  have psq : p^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (ha.le.trans hp'.1) (hp'.2.trans hb) 2
  have span_pos := sub_pos.mpr hab
  have upper_nonneg : 0 ≤ H * U / b / (b - a) := by positivity
  rw [weightedEssentialSq_eq Valid upward]
  have main : p^2 * P.derivative.derivative.eval p ≤ H * U / b / (b - a) := calc
    _ ≤ p^2 * (H * U / b / (b - a)) := mul_le_mul_of_nonneg_left dd (sq_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right psq upper_nonneg
  have h1 := first p hp'
  have h2 := pairs p hp'
  linarith only [main, h1, h2]

end DominationUnimodality
