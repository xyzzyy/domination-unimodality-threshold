module

public import DominationUnimodality.BundleParameters
public import DominationUnimodality.HardPhaseMass
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Select rounded block sizes that balance the hard phases. -/

@[expose] public section

namespace DominationUnimodality

open Finset

/-- The relative weight of a bad block of q bundles of width s. -/
noncomputable def bundleBadRatio (s q : ℕ) : ℝ := (bundleHitMass s ^ q)⁻¹-1

/-- The range of block costs used in the size and weight estimates. -/
def NearBundleTarget (s q : ℕ) : Prop :=
  1024*Real.log 2-1/50 ≤ (q : ℝ)*bundleLogCost s ∧
    (q : ℝ)*bundleLogCost s ≤ 1024*Real.log 2+1/50

theorem NearBundleTarget.positive {s q : ℕ} (cost : NearBundleTarget s q) : 0 < q := by
  by_contra! h
  obtain rfl : q = 0 := Nat.eq_zero_of_le_zero h
  have lo := cost.1
  simp only [Nat.cast_zero, zero_mul] at lo
  linarith only [lo, Real.log_two_gt_d9]

theorem NearBundleTarget.upper_count {s q : ℕ} (width : 0 < s) (cost : NearBundleTarget s q) :
    q ≤ 710*2^s := by
  let r : ℝ := (1/2 : ℝ)^s
  have small : r < 1 := pow_lt_one₀ (by norm_num) (by norm_num) width.ne'
  have h : r ≤ bundleLogCost s := (bundleLogCost_bounds small).1
  have count : (q : ℝ)*r ≤ 710 := calc
    _ ≤ (q : ℝ)*bundleLogCost s := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ ≤ _ := by linarith only [cost.2, Real.log_two_lt_d9]
  dsimp [r] at count
  rw [one_div, inv_pow, ← div_eq_mul_inv] at count
  exact_mod_cast ((div_le_iff₀ (by positivity : (0:ℝ) < 2^s)).mp count)

theorem bundleBadRatio_eq_exp {s : ℕ} (q : ℕ) (width : 0 < s) :
    bundleBadRatio s q = Real.exp ((q : ℝ)*bundleLogCost s)-1 := by
  rw [bundleBadRatio, bundleGoodMass_eq_exp s q width, neg_mul, Real.exp_neg, inv_inv]

private theorem bundle_small_cost {s : ℕ} (wide : 14 ≤ s) :
    0 < bundleLogCost s ∧ bundleLogCost s ≤ 1/1000 ∧ (1/2 : ℝ)^s ≤ 1/10000 := by
  let r : ℝ := (1/2 : ℝ)^s
  have tiny : r ≤ 1/10000 := calc
    _ ≤ (1/2 : ℝ)^14 := by
      obtain ⟨d, eq⟩ := Nat.exists_eq_add_of_le wide
      dsimp [r]
      rw [eq, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    _ ≤ _ := by norm_num
  have rPos : 0 < r := by dsimp [r]; positivity
  have h := bundleLogCost_bounds (r := r) (by linarith)
  change r ≤ bundleLogCost s ∧ bundleLogCost s ≤ r/(1-r) at h
  refine ⟨rPos.trans_le h.1, h.2.trans ?_, tiny⟩
  apply (div_le_iff₀ (by linarith : 0 < 1-r)).mpr
  linarith

/-- Suitable rounded bundle counts exist for the concrete hard-status
weights. Each phase has at least two fifths of the total weight. -/
theorem exists_roundedHardPhases {m a b : ℕ} (mBig : 80 ≤ m) (aBig : 14 ≤ a) (bBig : 14 ≤ b)
    (E : Finset (Fin m × Fin m))
    (symmetric : ∀ i j, (i,j) ∈ E ↔ (j,i) ∈ E)
    (expands : ∀ S T : Finset (Fin m), m ≤ 256 * S.card → m ≤ 256 * T.card →
      ∃ i ∈ S, ∃ j ∈ T, (i, j) ∈ E) :
    ∃ q : ℕ, ∃ r : Fin m → ℕ, NearBundleTarget a q ∧ (∀ j, NearBundleTarget b (r j)) ∧
      let w := Sum.elim (fun _ => bundleBadRatio a q) (fun j => bundleBadRatio b (r j))
      let Z := statusFamilyWeight (allIndependentStatuses E) w
      (2/5)*Z ≤ statusFamilyWeight (leftIndependentStatuses E) w ∧
        (2/5)*Z ≤ statusFamilyWeight (rightIndependentStatuses E) w := by
  let P := 1024 * Real.log 2
  let A := bundleLogCost a
  let B := bundleLogCost b
  have P0 : 0 ≤ P := by dsimp [P]; linarith only [Real.log_two_gt_d9]
  obtain ⟨A0, ASmall, _⟩ := bundle_small_cost aBig
  obtain ⟨B0, BSmall, smallR⟩ := bundle_small_cost bBig
  let q := ⌈P/A⌉₊
  have qLo : P ≤ (q : ℝ)*A := (bundle_ceil_rounding P0 A0).1
  have qHi : (q : ℝ)*A < P+A := (bundle_ceil_rounding P0 A0).2
  let low := ⌊((q : ℝ)*A)/B⌋₊
  have lowWin := bundle_floor_rounding (P0.trans qLo) B0
  change (q : ℝ)*A-B < (low : ℝ)*B ∧ (low : ℝ)*B ≤ (q : ℝ)*A at lowWin
  have highWin : (q : ℝ)*A ≤ ((low+1 : ℕ):ℝ)*B ∧ ((low+1 : ℕ):ℝ)*B ≤ (q : ℝ)*A+B := by
    push_cast
    constructor <;> nlinarith only [lowWin.1, lowWin.2]
  let r (k : ℕ) (j : Fin m) := if (j : ℕ) < k then low+1 else low
  let w (k : ℕ) := Sum.elim (fun _ : Fin m => bundleBadRatio a q)
    (fun j : Fin m => bundleBadRatio b (r k j))
  have aWide : 0 < a := by omega
  have bWide : 0 < b := by omega
  have qCost : NearBundleTarget a q := by
    constructor
    · change P-1/50 ≤ (q : ℝ)*A
      linarith only [qLo]
    · change (q : ℝ)*A ≤ P+1/50
      linarith only [qHi, ASmall]
  have rCost (k : ℕ) (j : Fin m) : NearBundleTarget b (r k j) := by
    constructor
    · change P-1/50 ≤ (r k j : ℝ)*B
      unfold r
      split <;> linarith only [qLo, qHi, lowWin.1, lowWin.2, highWin.1, highWin.2, ASmall, BSmall]
    · change (r k j : ℝ)*B ≤ P+1/50
      unfold r
      split <;> linarith only [qLo, qHi, lowWin.1, lowWin.2, highWin.1, highWin.2, ASmall, BSmall]
  have qRange : Real.exp 709 ≤ bundleBadRatio a q ∧ bundleBadRatio a q ≤ Real.exp 710 :=
    bundleBadRatio_bounds aWide qCost.1 qCost.2
  have rRange (k : ℕ) (j : Fin m) :
      Real.exp 709 ≤ bundleBadRatio b (r k j) ∧ bundleBadRatio b (r k j) ≤ Real.exp 710 :=
    bundleBadRatio_bounds bWide (rCost k j).1 (rCost k j).2
  have loLe : bundleBadRatio b low ≤ bundleBadRatio a q := by
    rw [bundleBadRatio_eq_exp _ bWide, bundleBadRatio_eq_exp _ aWide]
    exact sub_le_sub_right (Real.exp_le_exp.mpr lowWin.2) _
  have hiLe : bundleBadRatio a q ≤ bundleBadRatio b (low+1) := by
    rw [bundleBadRatio_eq_exp _ aWide, bundleBadRatio_eq_exp _ bWide]
    exact sub_le_sub_right (Real.exp_le_exp.mpr highWin.1) _
  have w0 (k : ℕ) (v : Fin m ⊕ Fin m) : 0 ≤ w k v := by
    cases v
    · exact (Real.exp_nonneg _).trans qRange.1
    · exact (Real.exp_nonneg _).trans (rRange k _).1
  have wUpper (k : ℕ) (v : Fin m ⊕ Fin m) : w k v ≤ Real.exp 710 := by
    cases v
    · exact qRange.2
    · exact (rRange k _).2
  have start : w 0 = Sum.elim (fun _ => bundleBadRatio a q) (fun _ => bundleBadRatio b low) := by
    funext v
    cases v <;> simp [w, r]
  have stop : w m = Sum.elim (fun _ => bundleBadRatio a q) (fun _ => bundleBadRatio b (low+1)) := by
    funext v
    cases v <;> simp [w, r]
  let δ : ℝ := 4*(1/2 : ℝ)^b
  have δ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have δsmall : δ ≤ 1/20 := by dsimp [δ]; linarith
  have steps (k : ℕ) (hk : k < m) :
      ∃ j x, w (k+1) = Function.update (w k) j x ∧ w k j ≤ x ∧ x ≤ (1+δ)*w k j := by
    let j : Fin m := ⟨k, hk⟩
    refine ⟨Sum.inr j, bundleBadRatio b (low+1), ?_, ?_⟩
    · funext v
      rcases v with (i | i)
      · rw [Function.update_of_ne (by simp)]
        rfl
      · by_cases same : i = j
        · subst i
          simp [w, r, j]
        · have iff : (i:ℕ) < k+1 ↔ (i:ℕ) < k := by
            have diff : i.val ≠ k := fun h => same (Fin.ext h)
            omega
          rw [Function.update_of_ne (by simpa using same)]
          simp [w, r, iff]
    · have old : 1 ≤ bundleBadRatio b low := by
        have h := (rRange 0 j).1
        simp [r] at h
        linarith only [h, Real.add_one_le_exp 709]
      have hHit : 0 < bundleHitMass b := by unfold bundleHitMass; linarith
      have r0 : 0 ≤ (1/2 : ℝ)^b := by positivity
      have extra := bundleRatio_add_one r0 (by linarith : (1/2 : ℝ)^b ≤ 1/2)
        (pow_pos hHit low) old
      simpa [w, r, j, δ, bundleBadRatio, bundleHitMass, pow_succ] using extra
  have atStart : statusFamilyWeight (rightIndependentStatuses E) (w 0) ≤
      statusFamilyWeight (leftIndependentStatuses E) (w 0) := by
    rw [start, rightIndependentStatuses_uniform, leftIndependentStatuses_uniform]
    have low0 := w0 0 (Sum.inr (⟨0, by omega⟩ : Fin m))
    exact rightPhaseWeight_le_left E symmetric expands
      (by simpa [w, r] using low0) loLe
  have atEnd : statusFamilyWeight (leftIndependentStatuses E) (w m) ≤
      statusFamilyWeight (rightIndependentStatuses E) (w m) := by
    rw [stop, leftIndependentStatuses_uniform, rightIndependentStatuses_uniform]
    exact leftPhaseWeight_le_right E symmetric expands ((Real.exp_nonneg _).trans qRange.1) hiLe
  obtain ⟨k, _, fair⟩ := exists_hardPhaseMass E mBig expands w m δ0 δsmall
    (fun k _ => w0 k) (fun k _ => wUpper k) (fun _ _ _ => qRange.1) atStart atEnd steps
  exact ⟨q, r k, qCost, rCost k, fair⟩

end DominationUnimodality
