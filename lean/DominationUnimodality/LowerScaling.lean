module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical estimates for selecting and padding the lower-bound graphs. -/

@[expose] public section

namespace DominationUnimodality

/-- The degree used in the construction for a prescribed graph order. -/
noncomputable def lowerDegree (offset : ℝ) (n : ℕ) : ℕ :=
  ⌊(1 / 2 : ℝ) * Real.logb 2 n + Real.logb 2 (Real.logb 2 n) - offset⌋₊

/-- The number of blocks on each side before padding. -/
noncomputable def lowerBlockCount (orderFactor offset : ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) / (orderFactor * (2 : ℝ) ^ lowerDegree offset n)⌋₊

private theorem lowerScaling_log_le_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 x ≤ 4 * Real.sqrt x := by
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logHalf : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have bound := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at bound
  rw [Real.logb, div_le_iff₀ logPos]
  nlinarith only [bound, mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr logHalf)]

/-- The cutoff leaves room for padding and yields a lower bound on the phase
separation in units of the square root of the padded order. -/
theorem lowerScaling_of_large_order {orderFactor offset : ℝ} {n : ℕ} {threshold : ℕ}
    (factor_pos : 0 < orderFactor) (offset_nonneg : 0 ≤ offset)
    (log_large : 4 * (offset + 1 + (threshold : ℝ)) ≤ Real.logb 2 n)
    (sqrt_large : 32 * orderFactor * ((threshold : ℝ) + 1) ≤ Real.sqrt (Real.sqrt n)) :
    let d := lowerDegree offset n
    let m := lowerBlockCount orderFactor offset n
    threshold ≤ d ∧ threshold ≤ m ∧
      ((m : ℝ) * orderFactor * (2 : ℝ) ^ d ≤ n) ∧
      (Real.logb 2 n / 4 ≤ (d : ℝ)) ∧
      (1 / 2 * Real.logb 2 n + Real.logb 2 (Real.logb 2 n) - (offset + 1) < (d : ℝ)) ∧
      ((2 : ℝ) ^ offset * Real.sqrt n / (8 * orderFactor) ≤ (m : ℝ) * (d : ℝ)) := by
  let L := Real.logb 2 n
  let s := Real.sqrt n
  let r := Real.sqrt s
  let d := lowerDegree offset n
  let m := lowerBlockCount orderFactor offset n
  have threshold_nonneg : 0 ≤ (threshold : ℝ) := by positivity
  have n_pos : 0 < (n : ℝ) := by
    by_contra! h
    have hzero : (n : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hzero, Real.logb_zero] at log_large
    linarith only [log_large, offset_nonneg, threshold_nonneg]
  have L_pos : 0 < L := by dsimp [L]; linarith only [log_large, offset_nonneg, threshold_nonneg]
  have s_pos : 0 < s := Real.sqrt_pos.2 n_pos
  have r_pos : 0 < r := Real.sqrt_pos.2 s_pos
  have s_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt n_pos.le
  have r_sq : r ^ 2 = s := Real.sq_sqrt s_pos.le
  have L_bound : L ≤ 8 * r := by
    dsimp [L, r]
    rw [← s_sq, Real.logb_pow]
    norm_num
    linarith only [lowerScaling_log_le_sqrt s_pos.le]
  have logL_nonneg : 0 ≤ Real.logb 2 L :=
    Real.logb_nonneg (by norm_num) (by dsimp [L]; linarith only [log_large, offset_nonneg, threshold_nonneg])
  let x := (1 / 2 : ℝ) * L + Real.logb 2 L - offset
  have x_nonneg : 0 ≤ x := by dsimp [x, L] at *; linarith only [log_large, logL_nonneg, offset_nonneg, threshold_nonneg]
  have d_lo : x - 1 < (d : ℝ) := Nat.sub_one_lt_floor x
  have d_hi : (d : ℝ) ≤ x := Nat.floor_le x_nonneg
  have d_bound : L / 4 ≤ (d : ℝ) := by
    dsimp [x, L] at d_lo ⊢
    linarith only [d_lo, log_large, logL_nonneg, threshold_nonneg, offset_nonneg]
  have d_large : threshold ≤ d := by
    have h : (threshold : ℝ) ≤ (d : ℝ) := by dsimp only [L] at d_bound; linarith only [d_bound, log_large, offset_nonneg]
    exact_mod_cast h
  have two_pow_L : (2 : ℝ) ^ L = (n : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) n_pos
  have two_pow_half : (2 : ℝ) ^ ((1 / 2) * L) = s := by
    rw [mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), two_pow_L, ← Real.sqrt_eq_rpow]
  let p := (2 : ℝ) ^ offset
  have p_ge_one : 1 ≤ p := Real.one_le_rpow (by norm_num) offset_nonneg
  have p_pos : 0 < p := zero_lt_one.trans_le p_ge_one
  have d_exp : (2 : ℝ) ^ d ≤ s * L / p := by
    rw [← Real.rpow_natCast]
    calc
      _ ≤ (2 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) d_hi
      _ = _ := by
        dsimp only [x, p]
        rw [Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num),
          two_pow_half, Real.rpow_logb (by norm_num) (by norm_num) L_pos]
  let q := (n : ℝ) / (orderFactor * (2 : ℝ) ^ d)
  have q_nonneg : 0 ≤ q := by dsimp only [q]; positivity
  have q_bound : p * s / (orderFactor * L) ≤ q := by
    calc
      _ = (n : ℝ) / (orderFactor * (s * L / p)) := by
        rw [← s_sq]
        field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left n_pos.le (by positivity)
        exact mul_le_mul_of_nonneg_left d_exp factor_pos.le
  have q_sqrt_bound : r / (8 * orderFactor) ≤ q := by
    calc
      _ = s / (orderFactor * (8 * r)) := by
        rw [← r_sq]
        field_simp
      _ ≤ s / (orderFactor * L) :=
        div_le_div_of_nonneg_left s_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left L_bound factor_pos.le)
      _ ≤ p * s / (orderFactor * L) :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left s_pos.le p_ge_one) (by positivity)
      _ ≤ q := q_bound
  have q_large : 4 * ((threshold : ℝ) + 1) ≤ q := by
    apply le_trans _ q_sqrt_bound
    apply (le_div_iff₀ (by positivity : 0 < 8 * orderFactor)).mpr
    simpa only [show 4 * ((threshold : ℝ) + 1) * (8 * orderFactor) =
      32 * orderFactor * ((threshold : ℝ) + 1) by ring] using sqrt_large
  have m_lo : q - 1 < (m : ℝ) := Nat.sub_one_lt_floor q
  have m_half : q / 2 ≤ (m : ℝ) := by linarith only [m_lo, q_large, threshold_nonneg]
  have m_large : threshold ≤ m := by
    have h : (threshold : ℝ) ≤ (m : ℝ) := by linarith only [m_lo, q_large, threshold_nonneg]
    exact_mod_cast h
  have m_hi : (m : ℝ) ≤ q := Nat.floor_le q_nonneg
  refine ⟨d_large, m_large, ?_, d_bound, ?_, ?_⟩
  · have cap := (le_div_iff₀ (by positivity : 0 < orderFactor * (2 : ℝ) ^ d)).mp m_hi
    simpa only [mul_assoc] using cap
  · change 1 / 2 * L + Real.logb 2 L - (offset + 1) < (d : ℝ)
    dsimp [x] at d_lo
    linarith only [d_lo]
  · calc
      _ = (p * s / (orderFactor * L) / 2) * (L / 4) := by
        field_simp
        ring
      _ ≤ (q / 2) * (L / 4) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right q_bound (by norm_num)) (by positivity)
      _ ≤ _ := mul_le_mul m_half d_bound (by positivity) (by positivity)

/-- For fixed constants, every sufficiently large order allows both the
degree and the number of blocks to exceed any fixed lower bound. -/
theorem eventually_lowerScaling {orderFactor offset : ℝ} (factor_pos : 0 < orderFactor)
    (offset_nonneg : 0 ≤ offset) (threshold : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      let d := lowerDegree offset n
      let m := lowerBlockCount orderFactor offset n
      threshold ≤ d ∧ threshold ≤ m ∧
        ((m : ℝ) * orderFactor * (2 : ℝ) ^ d ≤ n) ∧
        (Real.logb 2 n / 4 ≤ (d : ℝ)) ∧
        (1 / 2 * Real.logb 2 n + Real.logb 2 (Real.logb 2 n) - (offset + 1) < (d : ℝ)) ∧
        ((2 : ℝ) ^ offset * Real.sqrt n / (8 * orderFactor) ≤ (m : ℝ) * (d : ℝ)) := by
  let a : ℝ := 4 * (offset + 1 + (threshold : ℝ))
  let b : ℝ := 32 * orderFactor * ((threshold : ℝ) + 1)
  let i : ℕ := 2 ^ ⌈a⌉₊
  let j : ℕ := ⌈b ^ 4⌉₊
  refine ⟨max i j, fun n hn => lowerScaling_of_large_order factor_pos offset_nonneg ?_ ?_⟩
  · have n_big : (2 : ℝ) ^ ⌈a⌉₊ ≤ (n : ℝ) := by
      exact_mod_cast (le_max_left i j).trans hn
    have log_bound := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (pow_pos (by norm_num : (0 : ℝ) < 2) _) n_big
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at log_bound
    exact (Nat.le_ceil a).trans log_bound
  · have n_big : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right i j).trans hn
    have upper : b ^ 4 ≤ (n : ℝ) := (Nat.le_ceil (b ^ 4)).trans n_big
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact upper

/-- Any fixed positive multiple of the product of the number of blocks and
the degree can be made arbitrarily large in units of the standard deviation
bound. The same choice of offset works at every sufficiently large order. -/
theorem exists_lowerScaling_with_phase_gap {orderFactor gapFactor : ℝ}
    (factor_pos : 0 < orderFactor) (gap_pos : 0 < gapFactor)
    (threshold : ℕ) (signal : ℝ) (signal_nonneg : 0 ≤ signal) :
    ∃ offset ≥ (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      let d := lowerDegree offset n
      let m := lowerBlockCount orderFactor offset n
      threshold ≤ d ∧ threshold ≤ m ∧
        ((m : ℝ) * orderFactor * (2 : ℝ) ^ d ≤ n) ∧
        (1 / 2 * Real.logb 2 n + Real.logb 2 (Real.logb 2 n) - (offset + 1) < (d : ℝ)) ∧
        ∀ Δ : ℝ, gapFactor * (m : ℝ) * (d : ℝ) ≤ Δ → signal ^ 2 * (n : ℝ) ≤ Δ ^ 2 := by
  let target := 8 * orderFactor * (signal + 1) / gapFactor
  have target_pos : 0 < target := by dsimp [target]; positivity
  let offset := max 0 (Real.logb 2 target)
  have offset_nonneg : 0 ≤ offset := le_max_left _ _
  have power : target ≤ (2 : ℝ) ^ offset := by
    rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) target_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)
  obtain ⟨N, large⟩ := eventually_lowerScaling factor_pos offset_nonneg threshold
  refine ⟨offset, offset_nonneg, N, fun n hn => ?_⟩
  obtain ⟨dLarge, mLarge, cap, _, cutoff, amplitude⟩ := large n hn
  refine ⟨dLarge, mLarge, cap, cutoff, fun Δ mean_gap => ?_⟩
  have sqrt_le : signal * Real.sqrt n ≤ Δ := calc
    _ ≤ (signal + 1) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
    _ = gapFactor * (target * Real.sqrt n / (8 * orderFactor)) := by
      dsimp only [target]
      field_simp
    _ ≤ gapFactor * ((2 : ℝ) ^ offset * Real.sqrt n / (8 * orderFactor)) := by
      gcongr
    _ ≤ gapFactor * ((lowerBlockCount orderFactor offset n : ℝ) * (lowerDegree offset n : ℝ)) :=
      mul_le_mul_of_nonneg_left amplitude gap_pos.le
    _ ≤ Δ := by simpa only [mul_assoc] using mean_gap
  calc
    _ = (signal * Real.sqrt n) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) sqrt_le 2

/-- Append exactly enough free vertices to reach the target order. If the
construction starts within the numerical cap, the padding has this size. -/
theorem padding_order_of_lowerScaling {orderFactor : ℝ} {d m n core : ℕ}
    (core_bound : (core : ℝ) ≤ (m : ℝ) * orderFactor * (2 : ℝ) ^ d)
    (capacity : (m : ℝ) * orderFactor * (2 : ℝ) ^ d ≤ n) :
    core + (n - core) = n := by
  have h : (core : ℝ) ≤ n := core_bound.trans capacity
  exact Nat.add_sub_of_le (by exact_mod_cast h)

private theorem twice_add_two_le_two_pow {a : ℕ} (large : 4 ≤ a) : 2 * a + 2 ≤ 2 ^ a := by
  induction a, large using Nat.le_induction with
  | base => decide
  | succ a h ih =>
    rw [pow_succ]
    omega

private theorem succ_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ]
    omega

/-- For the paper's bundle widths, each width is bounded by the number
of subsets of a bundle of the opposite width. -/
theorem lowerScaling_bundleWidths {d : ℕ} (large : 12 ≤ d) :
    let a := d / 3
    let b := d - a
    a + b = d ∧ a ≤ 2 ^ b ∧ b ≤ 2 ^ a := by
  let a := d / 3
  let b := d - a
  have ha : 4 ≤ a := by omega
  have hab : a ≤ b := by omega
  have hb : b ≤ 2 * a + 2 := by omega
  refine ⟨by omega, hab.trans ?_, hb.trans (twice_add_two_le_two_pow ha)⟩
  exact (Nat.le_succ b).trans (succ_le_two_pow b)

open Finset

/-- A bundle bound and a linear edge bound give an explicit bound on the
order of the unpadded construction, including the anchors and first dummy.
The copy count is one for the hard constraints and fixed for the soft ones. -/
theorem lowerCore_order_bound {d m Q D t a b qLeft extra : ℕ} (m_pos : 0 < m)
    (widths : a + b = d) (a_le : a ≤ 2 ^ b) (b_le : b ≤ 2 ^ a)
    (qRight : Fin m → ℕ) (edges : Finset (Fin m × Fin m))
    (left_bound : qLeft ≤ Q * 2 ^ a) (right_bound : ∀ j, qRight j ≤ Q * 2 ^ b)
    (edge_bound : edges.card ≤ D * m) (extra_bound : extra ≤ d + 1) :
    m * (a * qLeft) + (∑ j, b * qRight j) +
        t * (∑ e ∈ edges, qLeft * qRight e.2) + extra ≤
      m * (2 * Q + t * D * Q ^ 2 + 1) * 2 ^ d := by
  have left : a * qLeft ≤ Q * 2 ^ d := calc
    _ ≤ 2 ^ b * (Q * 2 ^ a) := Nat.mul_le_mul a_le left_bound
    _ = _ := by rw [← widths, pow_add]; ring
  have right (j : Fin m) : b * qRight j ≤ Q * 2 ^ d := calc
    _ ≤ 2 ^ a * (Q * 2 ^ b) := Nat.mul_le_mul b_le (right_bound j)
    _ = _ := by rw [← widths, pow_add]; ring
  have variables_right : (∑ j, b * qRight j) ≤ m * (Q * 2 ^ d) := by
    calc
      _ ≤ ∑ _j : Fin m, Q * 2 ^ d := sum_le_sum (fun j _ => right j)
      _ = _ := by simp
  have clause (j : Fin m) : qLeft * qRight j ≤ Q ^ 2 * 2 ^ d := calc
    _ ≤ (Q * 2 ^ a) * (Q * 2 ^ b) := Nat.mul_le_mul left_bound (right_bound j)
    _ = _ := by rw [← widths, pow_add]; ring
  have clauses : (∑ e ∈ edges, qLeft * qRight e.2) ≤ (D * m) * (Q ^ 2 * 2 ^ d) := by
    calc
      _ ≤ ∑ _e ∈ edges, Q ^ 2 * 2 ^ d := sum_le_sum (fun e _ => clause e.2)
      _ = edges.card * (Q ^ 2 * 2 ^ d) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ edge_bound
  have padding : extra ≤ m * 2 ^ d := calc
    _ ≤ d + 1 := extra_bound
    _ ≤ 2 ^ d := succ_le_two_pow d
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2 ^ d) m_pos
  calc
    _ ≤ m * (Q * 2 ^ d) + m * (Q * 2 ^ d) +
        t * ((D * m) * (Q ^ 2 * 2 ^ d)) + m * 2 ^ d :=
      Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left m left) variables_right)
          (Nat.mul_le_mul_left t clauses)) padding
    _ = _ := by ring

end DominationUnimodality
