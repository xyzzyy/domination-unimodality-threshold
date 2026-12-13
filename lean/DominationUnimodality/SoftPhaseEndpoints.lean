module

public import DominationUnimodality.RoundedHardPhases
public import DominationUnimodality.SoftPhaseMass
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform endpoints for the ordinary-domination phase balance. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {m : ℕ}

private theorem softPhaseEndpoint_swap (E : Finset (Fin m × Fin m))
    (symmetric : ∀ i j, (i, j) ∈ E ↔ (j, i) ∈ E) (a b : ℝ) :
    rightPhaseWeight E a b = leftPhaseWeight E b a := by
  unfold rightPhaseWeight leftPhaseWeight
  apply Fintype.sum_equiv (Equiv.finsetCongr (Equiv.sumComm (Fin m) (Fin m)))
  intro s
  simp only [Equiv.finsetCongr_apply, toLeft_map_sumComm, toRight_map_sumComm]
  have ind (S T : Finset (Fin m)) :
      independentStatus E S T → independentStatus E T S := by
    intro h i hi j hj e
    exact h j hj i hi ((symmetric i j).mp e)
  have same : (independentStatus E s.toLeft s.toRight ∧ blockPhase s.toRight) ↔
      (independentStatus E s.toRight s.toLeft ∧ blockPhase s.toRight) :=
    and_congr (Iff.intro (ind _ _) (ind _ _)) Iff.rfl
  by_cases h : independentStatus E s.toLeft s.toRight ∧ blockPhase s.toRight
  · rw [ite_eq_left h, ite_eq_left (same.mp h), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (fun hp => h (same.mpr hp))]

/-- A uniform weight advantage of `exp (1/200)` per block decides the soft endpoint. -/
theorem softPhaseEndpoint_order (E : Finset (Fin m × Fin m)) (large : 262144 ≤ m)
    (symmetric : ∀ i j, (i, j) ∈ E ↔ (j, i) ∈ E)
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ E)
    (W : Finset (Fin m ⊕ Fin m) → ℝ) {a b ρ : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (ρ0 : 0 ≤ ρ) (ρsmall : ρ ≤ 1/10000) (W0 : ∀ X, 0 ≤ W X)
    (exactWeight : ∀ X ∈ allIndependentStatuses E,
      W X = ∏ v ∈ X, Sum.elim (fun _ => a) (fun _ => b) v)
    (pointwise : ∀ X, W X ≤
      (∏ v ∈ isolatedBadBlocks (softBlockEdges E) X, Sum.elim (fun _ => a) (fun _ => b) v) *
        ρ^(defectsInStatus (softBlockEdges E) X).card) :
    let L := ∑ X ∈ softStatusFamily E (leftIndependentStatuses E), W X
    let R := ∑ X ∈ softStatusFamily E (rightIndependentStatuses E), W X
    (Real.exp (1/200)*b ≤ a → R ≤ L) ∧ (Real.exp (1/200)*a ≤ b → L ≤ R) := by
  dsimp only
  let w : Fin m ⊕ Fin m → ℝ := Sum.elim (fun _ => a) (fun _ => b)
  have w0 (v) : 0 ≤ w v := by cases v <;> assumption
  have compare {F : Finset (Finset (Fin m ⊕ Fin m))} (sub : F ⊆ allIndependentStatuses E) :=
    softStatusFamily_weight_compare E F sub W w ρ0 W0 w0 exactWeight pointwise
  have compareL := compare (F := leftIndependentStatuses E) (filter_subset _ _)
  have compareR := compare (F := rightIndependentStatuses E) (filter_subset _ _)
  rw [show w = Sum.elim (fun _ => a) (fun _ => b) by rfl,
    leftIndependentStatuses_uniform] at compareL
  rw [show w = Sum.elim (fun _ => a) (fun _ => b) by rfl,
    rightIndependentStatuses_uniform] at compareR
  have c1 : 1 ≤ Real.exp (1/200) := Real.one_le_exp (by norm_num)
  have amp := (soft_phase_numerical_bounds ρ0 ρsmall large).1
  have phaseL0 : 0 ≤ leftPhaseWeight E a b := by
    rw [← leftIndependentStatuses_uniform]
    exact sum_nonneg fun X _ => prod_nonneg fun v _ => w0 v
  have phaseR0 : 0 ≤ rightPhaseWeight E a b := by
    rw [← rightIndependentStatuses_uniform]
    exact sum_nonneg fun X _ => prod_nonneg fun v _ => w0 v
  constructor
  · intro advantage
    calc
      _ ≤ _ := compareR.2
      _ ≤ (Real.exp (1/200))^(253 * (m:ℝ)/256) * rightPhaseWeight E a b := by
        rw [mul_comm (rightPhaseWeight E a b)]
        exact mul_le_mul_of_nonneg_right amp phaseR0
      _ ≤ _ := rightPhaseWeight_mul_le_left E symmetric expands b0 c1 advantage
      _ ≤ _ := compareL.1
  · intro advantage
    have h := rightPhaseWeight_mul_le_left E symmetric expands a0 c1 advantage
    rw [softPhaseEndpoint_swap E symmetric b a, ← softPhaseEndpoint_swap E symmetric a b] at h
    calc
      _ ≤ _ := compareL.2
      _ ≤ (Real.exp (1/200))^(253 * (m:ℝ)/256) * leftPhaseWeight E a b := by
        rw [mul_comm (leftPhaseWeight E a b)]
        exact mul_le_mul_of_nonneg_right amp phaseL0
      _ ≤ _ := h
      _ ≤ _ := compareR.1

/-- A gap between the block costs gives a multiplicative advantage in the bad ratios. -/
theorem bundleBadRatio_mul_le_of_cost_gap {a b q r : ℕ} (wa : 0 < a) (wb : 0 < b)
    {γ : ℝ} (γ0 : 0 ≤ γ) (cost : (q:ℝ)*bundleLogCost a + γ ≤ (r:ℝ)*bundleLogCost b) :
    Real.exp γ * bundleBadRatio a q ≤ bundleBadRatio b r := by
  rw [bundleBadRatio_eq_exp q wa, bundleBadRatio_eq_exp r wb]
  calc
    _ = Real.exp ((q:ℝ)*bundleLogCost a + γ) - Real.exp γ := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := sub_le_sub (Real.exp_le_exp.mpr cost) (Real.one_le_exp γ0)

/-- The rounded endpoints lie in the target cost range and leave a weight
advantage on the favored side at each endpoint. -/
theorem exists_soft_endpoint_bundle_counts {a b : ℕ} (aLarge : 14 ≤ a) (bLarge : 14 ≤ b) :
    ∃ q qMin qMax : ℕ, qMin ≤ qMax ∧ NearBundleTarget a q ∧
      (∀ r, qMin ≤ r → r ≤ qMax → NearBundleTarget b r) ∧
      Real.exp (1/200)*bundleBadRatio b qMin ≤ bundleBadRatio a q ∧
      Real.exp (1/200)*bundleBadRatio a q ≤ bundleBadRatio b qMax := by
  have smallCost {s : ℕ} (hs : 14 ≤ s) :
      0 < bundleLogCost s ∧ bundleLogCost s ≤ 1/1000 := by
    let z : ℝ := (1/2 : ℝ)^s
    have z0 : 0 < z := by dsimp [z]; positivity
    have zSmall : z ≤ 1/10000 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hs
      have h : z ≤ (1/2 : ℝ)^14 := by
        dsimp [z]
        rw [hn, pow_add]
        exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (by norm_num) (by norm_num))
      exact h.trans (by norm_num)
    have h := bundleLogCost_bounds (r := z) (by linarith)
    change z ≤ bundleLogCost s ∧ bundleLogCost s ≤ z/(1-z) at h
    refine ⟨z0.trans_le h.1, h.2.trans ?_⟩
    exact (div_le_iff₀ (by linarith : 0 < 1-z)).mpr (by linarith)
  let P := 1024*Real.log 2
  let A := bundleLogCost a
  let B := bundleLogCost b
  obtain ⟨A0, ASmall⟩ := smallCost aLarge
  obtain ⟨B0, BSmall⟩ := smallCost bLarge
  have P0 : 0 ≤ P-1/100 := by dsimp [P]; linarith only [Real.log_two_gt_d9]
  let q := ⌈P/A⌉₊
  let qMin := ⌊(P-1/100)/B⌋₊
  let qMax := ⌊(P+1/100)/B⌋₊
  have qm : P ≤ (q:ℝ)*A ∧ (q:ℝ)*A < P+A :=
    bundle_ceil_rounding (by linarith : 0 ≤ P) A0
  have minCost : P-1/100-B < (qMin:ℝ)*B ∧ (qMin:ℝ)*B ≤ P-1/100 :=
    bundle_floor_rounding P0 B0
  have maxCost : P+1/100-B < (qMax:ℝ)*B ∧ (qMax:ℝ)*B ≤ P+1/100 :=
    bundle_floor_rounding (by linarith : 0 ≤ P+1/100) B0
  have between : qMin ≤ qMax := by
    apply (Nat.cast_le (α := ℝ)).mp
    by_contra! h
    have hm := mul_lt_mul_of_pos_right h B0
    linarith only [minCost.2, maxCost.1, BSmall, hm]
  refine ⟨q, qMin, qMax, between, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · change P-1/50 ≤ (q:ℝ)*A
    linarith only [qm.1]
  · change (q:ℝ)*A ≤ P+1/50
    linarith only [qm.2, ASmall]
  · intro r lo hi
    have hlo := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lo : (qMin:ℝ) ≤ r) B0.le
    have hhi := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (r:ℝ) ≤ qMax) B0.le
    change P-1/50 ≤ (r:ℝ)*B ∧ (r:ℝ)*B ≤ P+1/50
    constructor <;> linarith only [hlo, hhi, minCost.1, maxCost.2, BSmall]
  · apply bundleBadRatio_mul_le_of_cost_gap (by omega) (by omega) (by norm_num)
    change (qMin:ℝ)*B+1/200 ≤ (q:ℝ)*A
    linarith only [qm.1, minCost.2]
  · apply bundleBadRatio_mul_le_of_cost_gap (by omega) (by omega) (by norm_num)
    change (q:ℝ)*A+1/200 ≤ (qMax:ℝ)*B
    linarith only [qm.2, maxCost.1, ASmall, BSmall]

/-- The odds of an empty bundle relative to all nonempty selections. -/
noncomputable def bundleOdds (s : ℕ) : ℝ := ((2:ℝ)^s-1)⁻¹

theorem bundleBadRatio_eq_odds {s : ℕ} (q : ℕ) (width : 0 < s) :
    bundleBadRatio s q = (1+bundleOdds s)^q-1 := by
  unfold bundleBadRatio
  rw [← inv_pow]
  suffices bundleHitMass s = (1+bundleOdds s)⁻¹ by rw [this, inv_inv]
  have powBound : (2:ℝ) ≤ 2^s := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) width
  have div0 : (2:ℝ)^s - 1 ≠ 0 := by linarith
  have pow0 : (2:ℝ)^s ≠ 0 := by positivity
  unfold bundleHitMass bundleOdds
  rw [one_div, inv_pow]
  field_simp
  ring

/-- With 48 copies per clause, the soft defect factor is below 1/10000
and the one-coordinate defect-count parameter is below 1/4. -/
theorem bundleOdds_soft_bounds {s q : ℕ} (width : 14 ≤ s) (cost : NearBundleTarget s q) :
    0 ≤ bundleOdds s ∧ bundleOdds s ≤ 1/100 ∧
      (1+bundleOdds s*(1/2:ℝ)^(48/2:ℝ))^q-1 ≤ 1/10000 ∧
      (q:ℝ)*bundleOdds s*(1/2:ℝ)^(48:ℝ) ≤ 1/4 := by
  have pl : (2:ℝ)^14 ≤ 2^s := pow_le_pow_right₀ (by norm_num) width
  have p2 : (2:ℝ) ≤ 2^s := (by norm_num : (2:ℝ) ≤ 2^14).trans pl
  have p0 : 0 < (2:ℝ)^s-1 := by linarith only [p2]
  have z0 : 0 ≤ bundleOdds s := inv_nonneg.mpr p0.le
  have zSmall : bundleOdds s ≤ 1/100 := by
    rw [bundleOdds, ← one_div]
    apply (div_le_iff₀ p0).mpr
    linarith only [pl]
  have cap : (q:ℝ) ≤ 710*(2:ℝ)^s := by
    exact_mod_cast cost.upper_count (by omega : 0 < s)
  have qz : (q:ℝ)*bundleOdds s ≤ 1420 := by
    rw [bundleOdds, ← div_eq_mul_inv]
    apply (div_le_iff₀ p0).mpr
    linarith only [cap, p2]
  refine ⟨z0, zSmall, ?_, ?_⟩
  · let y := bundleOdds s*(1/2:ℝ)^24
    have y0 : 0 ≤ y := by dsimp [y]; positivity
    have qy : (q:ℝ)*y ≤ 1420*(1/2:ℝ)^24 := by
      dsimp [y]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right qz (by positivity)
    have expBound : Real.exp ((q:ℝ)*y)-1 ≤ 1/10000 := by
      have h := Real.exp_le_two_add_div_two_sub (x := (q:ℝ)*y) (by positivity)
        (by linarith only [qy, show 1420*(1/2:ℝ)^24 < 2 by norm_num])
      have hh : (2+(q:ℝ)*y)/(2-(q:ℝ)*y) ≤ 1+1/10000 := by
        apply (div_le_iff₀ (by linarith only [qy, show 1420*(1/2:ℝ)^24 < 2 by norm_num])).mpr
        norm_num at qy ⊢
        linarith only [qy]
      linarith only [h, hh]
    rw [show (48/2:ℝ) = (24:ℕ) by norm_num, Real.rpow_natCast]
    change (1+y)^q-1 ≤ 1/10000
    apply (sub_le_sub_right ?_ 1).trans expBound
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith only [Real.add_one_le_exp y]) _
  · rw [show (48:ℝ) = (48:ℕ) by norm_num, Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_right qz (by positivity)).trans (by norm_num)

end DominationUnimodality
