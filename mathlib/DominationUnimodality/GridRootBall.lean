module

public import DominationUnimodality.GridBall
public import DominationUnimodality.FourierCertificate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rigorous seeds for the grid. Compute exp(iπ/N) by 80 squarings,
starting with a linear approximation at a small argument. -/

@[expose] public section

namespace DominationUnimodality.GridBall

open Real

def piBall : GridBall :=
  (fraction 314159265358979323846 (10^20)).widen (scale / 10^20 + 1)

theorem piBall_covers : piBall.Covers (π : ℂ) := by
  unfold piBall
  refine (fraction_covers _ (by norm_num : (0:ℤ) < 10^20)).widen ?_
  have e : |π - 314159265358979323846 / 10^20| ≤ (1:ℝ) / 10^20 := by
    rw [abs_le]
    constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have hc : (π : ℂ) - (↑(314159265358979323846:ℤ) : ℂ) / ↑((10:ℤ)^20) =
      ↑(π - 314159265358979323846 / 10^20 : ℝ) := by push_cast; norm_num
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right e scale_pos_real.le).trans ?_
  norm_num [scale]

def seed (N : ℕ) : GridBall :=
  ((integer 1).plus (piBall.times (fraction 1 (N * 2^80))).rotate).widen 16

def halfRoot (N : ℕ) : GridBall := (seed N).power (2^80)

noncomputable def angle (N : ℕ) : ℂ := (π : ℂ) / (N * 2^80) * Complex.I

theorem seed_covers {N : ℕ} (hn : 0 < N) : (seed N).Covers (Complex.exp (angle N)) := by
  have pos : (0:ℤ) < N * 2^80 := by positivity
  have a : (piBall.times (fraction 1 (N * 2^80))).rotate.Covers (angle N) := by
    simpa only [angle, Int.cast_one, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_ofNat, mul_one_div] using (piBall_covers.times (fraction_covers 1 pos)).rotate
  refine (one_covers.plus a).widen ?_
  have tiny : ‖angle N‖ ≤ (4:ℝ) / 2^80 := by
    unfold angle
    rw [norm_mul, Complex.norm_I, mul_one, norm_div, norm_mul, norm_pow, Complex.norm_ofNat,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have h : (1:ℝ) ≤ N := by exact_mod_cast hn
    exact div_le_div₀ (by linarith [Real.pi_lt_d2]) (by linarith [Real.pi_lt_d2])
      (by norm_num : (0:ℝ) < 2^80) (by nlinarith)
  have h := Complex.norm_exp_sub_one_sub_id_le
    (tiny.trans (by norm_num : (4:ℝ) / 2^80 ≤ 1))
  rw [← sub_sub]
  refine (mul_le_mul_of_nonneg_right (h.trans (pow_le_pow_left₀ (norm_nonneg _) tiny 2))
    scale_pos_real.le).trans ?_
  norm_num [scale]

theorem halfRoot_covers {N : ℕ} (hn : 0 < N) :
    (halfRoot N).Covers (Complex.exp ((π : ℂ) * Complex.I / N)) := by
  have h := (seed_covers hn).power (2^80)
  rw [← Complex.exp_nat_mul, show (↑((2:ℕ)^80) : ℂ) * angle N = π * Complex.I / N by
    unfold angle; push_cast; norm_num; field_simp] at h
  exact h

theorem halfRoot_sq (N : ℕ) :
    Complex.exp ((π : ℂ) * Complex.I / N) ^ 2 = gridRoot N := by
  unfold gridRoot
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem gridRoot_covers {N : ℕ} (hn : 0 < N) :
    ((halfRoot N).power 2).Covers (gridRoot N) := by
  rw [← halfRoot_sq]
  exact (halfRoot_covers hn).power 2

end DominationUnimodality.GridBall
