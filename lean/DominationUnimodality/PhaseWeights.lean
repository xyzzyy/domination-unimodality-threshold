module

public import DominationUnimodality.BlockPhases
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Weight estimates on the two phases of independent block statuses. -/

@[expose] public section

open Finset

namespace DominationUnimodality

private theorem pow_mul_switch_le {a b c E : ℝ} (b0 : 0 ≤ b) (c1 : 1 ≤ c) (h : c*b ≤ a)
    {s r : ℕ} (counts : r ≤ s) (gap : E ≤ (s-r : ℕ)) :
    c^E * (b^s * a^r) ≤ a^s * b^r := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le counts
  have a0 : 0 ≤ a := (mul_nonneg (zero_le_one.trans c1) b0).trans h
  have exp : E ≤ d := by simpa [hd] using gap
  rw [hd, pow_add, pow_add]
  calc
    _ = (a^r * b^r) * (c^E * b^d) := by ring
    _ ≤ (a^r * b^r) * a^d := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg a0 _) (pow_nonneg b0 _))
      calc
        _ ≤ c^d * b^d :=
          mul_le_mul_of_nonneg_right
            (by simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le c1 exp)
            (pow_nonneg b0 _)
        _ = (c*b)^d := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans c1) b0) h d
    _ = _ := by ring

variable {m : ℕ}

instance (edges : Finset (Fin m × Fin m)) (left right : Finset (Fin m)) :
    Decidable (independentStatus edges left right) :=
  inferInstanceAs (Decidable (∀ i ∈ left, ∀ j ∈ right, (i, j) ∉ edges))

instance (s : Finset (Fin m)) : Decidable (blockPhase s) :=
  inferInstanceAs (Decidable (254 * m ≤ 256 * s.card))

/-- The weighted independent statuses in the left phase. -/
noncomputable def leftPhaseWeight (edges : Finset (Fin m × Fin m)) (a b : ℝ) : ℝ :=
  ∑ s : Finset (Fin m ⊕ Fin m),
    if independentStatus edges s.toLeft s.toRight ∧ blockPhase s.toLeft then
      a^s.toLeft.card * b^s.toRight.card else 0

/-- The weighted independent statuses in the right phase. -/
noncomputable def rightPhaseWeight (edges : Finset (Fin m × Fin m)) (a b : ℝ) : ℝ :=
  ∑ s : Finset (Fin m ⊕ Fin m),
    if independentStatus edges s.toLeft s.toRight ∧ blockPhase s.toRight then
      a^s.toLeft.card * b^s.toRight.card else 0

private theorem independentStatus_swap {edges : Finset (Fin m × Fin m)}
    (symmetric : ∀ i j, (i, j) ∈ edges ↔ (j, i) ∈ edges)
    (S T : Finset (Fin m)) :
    independentStatus edges S T ↔ independentStatus edges T S := by
  constructor
  · intro h j hj i hi edge
    exact h i hi j hj ((symmetric j i).mp edge)
  · intro h i hi j hj edge
    exact h j hj i hi ((symmetric i j).mp edge)

private theorem rightPhaseWeight_swap (edges : Finset (Fin m × Fin m))
    (symmetric : ∀ i j, (i, j) ∈ edges ↔ (j, i) ∈ edges) (a b : ℝ) :
    rightPhaseWeight edges a b = leftPhaseWeight edges b a := by
  classical
  unfold rightPhaseWeight leftPhaseWeight
  apply Fintype.sum_equiv (Equiv.finsetCongr (Equiv.sumComm (Fin m) (Fin m)))
  intro s
  simp only [Equiv.finsetCongr_apply, toLeft_map_sumComm,
    toRight_map_sumComm]
  have same : (independentStatus edges s.toLeft s.toRight ∧ blockPhase s.toRight) ↔
      (independentStatus edges s.toRight s.toLeft ∧ blockPhase s.toRight) :=
    and_congr (independentStatus_swap symmetric s.toLeft s.toRight) Iff.rfl
  by_cases h : independentStatus edges s.toLeft s.toRight ∧ blockPhase s.toRight
  · rw [ite_eq_left h, ite_eq_left (same.mp h), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (fun hp => h (same.mpr hp))]

/-- A multiplicative advantage per left block gives an exponential
advantage for the left phase at a uniform endpoint. -/
theorem rightPhaseWeight_mul_le_left (edges : Finset (Fin m × Fin m))
    (symmetric : ∀ i j, (i, j) ∈ edges ↔ (j, i) ∈ edges)
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ edges) {a b c : ℝ} (b0 : 0 ≤ b) (c1 : 1 ≤ c)
    (bound : c*b ≤ a) :
    c^(253 * (m : ℝ)/256) * rightPhaseWeight edges a b ≤ leftPhaseWeight edges a b := by
  rw [rightPhaseWeight_swap edges symmetric]
  unfold leftPhaseWeight
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  split
  · rename_i h
    have small := independentStatus_of_left_phase expands h.1 h.2
    have left := h.2
    unfold blockPhase at left
    apply pow_mul_switch_le b0 c1 bound (by omega)
    refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr ?_
    have counts : 253 * m ≤ (s.toLeft.card - s.toRight.card) * 256 := by omega
    exact_mod_cast counts
  · simp

/-- At a uniform endpoint, a larger left weight makes the left family at
least as heavy as the right family. -/
theorem rightPhaseWeight_le_left (edges : Finset (Fin m × Fin m))
    (symmetric : ∀ i j, (i, j) ∈ edges ↔ (j, i) ∈ edges)
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ edges) {a b : ℝ} (b0 : 0 ≤ b) (bound : b ≤ a) :
    rightPhaseWeight edges a b ≤ leftPhaseWeight edges a b := by
  simpa only [Real.one_rpow, one_mul] using
    rightPhaseWeight_mul_le_left edges symmetric expands b0 le_rfl
      (by simpa only [one_mul] using bound)

/-- When the right weight is larger, side symmetry gives the opposite comparison. -/
theorem leftPhaseWeight_le_right (edges : Finset (Fin m × Fin m))
    (symmetric : ∀ i j, (i, j) ∈ edges ↔ (j, i) ∈ edges)
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ edges) {a b : ℝ} (a0 : 0 ≤ a) (bound : a ≤ b) :
    leftPhaseWeight edges a b ≤ rightPhaseWeight edges a b := by
  rw [rightPhaseWeight_swap edges symmetric]
  simpa only [rightPhaseWeight_swap edges symmetric b a] using
    rightPhaseWeight_le_left edges symmetric expands a0 bound

/-- Expansion bounds the contribution outside the two phases by the number
of statuses times a uniform bound on their weights. -/
theorem residualIndependentWeight_le (edges : Finset (Fin m × Fin m))
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ edges)
    (weight : Fin m ⊕ Fin m → ℝ) {cap : ℝ} (hcap : 1 ≤ cap)
    (nonneg : ∀ v, 0 ≤ weight v) (upper : ∀ v, weight v ≤ cap) :
    (∑ s ∈ (univ : Finset (Finset (Fin m ⊕ Fin m))).filter
        (fun s => independentStatus edges s.toLeft s.toRight ∧
          ¬ blockPhase s.toLeft ∧ ¬ blockPhase s.toRight), ∏ v ∈ s, weight v) ≤
      (4 : ℝ)^m * cap^(255 * (m : ℝ) / 256) := by
  let residual := (univ : Finset (Finset (Fin m ⊕ Fin m))).filter (fun s =>
    independentStatus edges s.toLeft s.toRight ∧ ¬ blockPhase s.toLeft ∧ ¬ blockPhase s.toRight)
  have count : residual.card ≤ 4 ^ m := calc
    _ ≤ Fintype.card (Finset (Fin m ⊕ Fin m)) := card_le_univ _
    _ = _ := by
      rw [Fintype.card_finset, Fintype.card_sum, Fintype.card_fin, pow_add, ← mul_pow]
      norm_num
  have countReal : (residual.card : ℝ) ≤ (4 : ℝ)^m := by exact_mod_cast count
  calc
    _ ≤ ∑ _s ∈ residual, cap^(255 * (m : ℝ) / 256) := by
      apply sum_le_sum
      intro s hs
      obtain ⟨ind, left, right⟩ := (mem_filter.mp hs).2
      have below := independentStatus_outside_phases expands ind left right
      have k : 256 * s.card ≤ 255 * m := by
        rw [← card_toLeft_add_card_toRight]
        exact below.le
      have size : (s.card : ℝ) ≤ 255 * (m : ℝ) / 256 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr
        exact_mod_cast (by simpa [Nat.mul_comm (s.card)] using k)
      calc
        _ ≤ ∏ _v ∈ s, cap := prod_le_prod₀ (fun v _ => nonneg v) (fun v _ => upper v)
        _ = cap^(s.card : ℝ) := by rw [prod_const, Real.rpow_natCast]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hcap size
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right countReal (by positivity)

/-- The residual weight is exponentially small relative to the weight of
the pure-left status for the numerical range used in the lower bound. -/
theorem residualIndependentWeight_exponential (edges : Finset (Fin m × Fin m))
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ edges)
    (weight : Fin m ⊕ Fin m → ℝ)
    (nonneg : ∀ v, 0 ≤ weight v) (upper : ∀ v, weight v ≤ Real.exp 710)
    (lowerLeft : ∀ i, Real.exp 709 ≤ weight (Sum.inl i)) :
    (∑ s ∈ (univ : Finset (Finset (Fin m ⊕ Fin m))).filter
        (fun s => independentStatus edges s.toLeft s.toRight ∧
          ¬ blockPhase s.toLeft ∧ ¬ blockPhase s.toRight), ∏ v ∈ s, weight v) ≤
      Real.exp (-(m : ℝ)/4) * ∏ i, weight (Sum.inl i) := by
  have upperWeight := residualIndependentWeight_le edges expands weight
    (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 710)) nonneg upper
  have left : Real.exp ((m : ℝ)*709) ≤ ∏ i, weight (Sum.inl i) := by
    rw [Real.exp_nat_mul]
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (prod_le_prod₀ (s := (univ : Finset (Fin m))) (f := fun _ => Real.exp 709)
        (g := fun i => weight (Sum.inl i)) (fun _ _ => Real.exp_nonneg _) (fun i _ => lowerLeft i))
  have four : (4 : ℝ) ≤ Real.exp (7/5) := by
    have h : Real.log 2 + Real.log 2 ≤ 7/5 := by linarith only [Real.log_two_lt_d9]
    rw [← Real.log_mul (by norm_num) (by norm_num)] at h
    have e := Real.exp_le_exp.mpr h
    rwa [Real.exp_log (by norm_num : (0:ℝ) < 2*2), show (2:ℝ)*2 = 4 by norm_num] at e
  refine upperWeight.trans ?_
  calc
    _ ≤ Real.exp ((m : ℝ)*(7/5)) * Real.exp (710*(255*(m : ℝ)/256)) := by
      rw [Real.exp_nat_mul, Real.exp_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) four _) (by positivity)
    _ ≤ Real.exp (-(m : ℝ)/4) * Real.exp ((m : ℝ)*709) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [Nat.cast_nonneg (α := ℝ) m]
    _ ≤ _ := mul_le_mul_of_nonneg_left left (Real.exp_nonneg _)

end DominationUnimodality
