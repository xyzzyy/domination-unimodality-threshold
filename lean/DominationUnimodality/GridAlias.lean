module

public import DominationUnimodality.GridSample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Positive arguments for the two alias tails. The evaluation distributes
the large power of two and the compensating real powers across bundles. -/

@[expose] public section

namespace DominationUnimodality.GridBall.Family

open Polynomial

noncomputable def value (P : ℕ[X]) (r : ℝ) := P.eval₂ (Nat.castRingHom ℝ) r

theorem ev_real (P : ℕ[X]) (r : ℝ) : ev (r:ℂ) P = ↑(value P r) := by
  simp [ev, value, eval₂_eq_sum, Polynomial.sum]

theorem ev_mass (P : ℕ[X]) : ev 1 P = ↑(gridMass P) := by
  simp [ev, gridMass, eval₂_eq_sum, eval_eq_sum, Polynomial.sum]

def mass (f : Family) := f.evaluate (integer 1) (integer 1)

theorem mass_covers (f : Family) : f.mass.Covers (f.scaled (gridMass f.poly) : ℂ) := by
  have h := f.evaluate_covers one_covers one_covers
  rw [ev_mass, div_pow, one_pow, mul_one_div] at h
  simpa only [mass, scaled, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] using h

theorem baseMass_covers (f : Family) :
    (f.evalBase (integer 1) (integer 1)).Covers (f.scaled (gridMass f.base) : ℂ) := by
  have h := f.evalBase_covers one_covers one_covers
  rw [ev_mass, div_pow, one_pow, mul_one_div] at h
  simpa only [scaled, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] using h

noncomputable def arg (T : ℕ) : ℝ := ((T : ℝ)+1)/T

theorem arg_ge_one {T : ℕ} (ht : 0 < T) : 1 ≤ arg T := by
  unfold arg
  rw [le_div_iff₀ (by positivity)]
  simp

def argBall (T : ℕ) : GridBall := fraction (T+1) T
def invArgBall (T : ℕ) : GridBall := fraction T (T+1)

theorem arg_covers {T : ℕ} (ht : 0 < T) : (argBall T).Covers (arg T : ℂ) := by
  simpa [arg, argBall] using fraction_covers (↑T+1) (show 0 < (T:ℤ) by omega)

theorem invArg_covers (T : ℕ) : (invArgBall T).Covers (↑(arg T : ℝ) : ℂ)⁻¹ := by
  simpa [arg, invArgBall] using fraction_covers T (show 0 < (T:ℤ)+1 by omega)

theorem positive_covers (f : Family) {a v : GridBall} {w : ℝ}
    (ha : a.Covers (w : ℂ)) (hv : v.Covers (w : ℂ)⁻¹) (nz : w ≠ 0) (k : ℕ) :
    (f.weighted a v (f.point a v) k).Covers
      (f.scaled (value f.poly (w^2) / (w^2)^k) : ℂ) := by
  have h := f.weighted_covers ha hv (by exact_mod_cast nz) k
  rw [← Complex.ofReal_pow, ev_real, ← Complex.ofReal_pow, ← Complex.ofReal_div,
    Complex.ofReal_re] at h
  exact h

def aliases (f : Family) (T N k : ℕ) : GridBall :=
  let a := argBall T
  let v := invArgBall T
  (f.weighted a v (f.point a v) (k+N)).plus (f.weighted v a (f.point v a) (k-N))

theorem aliases_covers (f : Family) {T : ℕ} (ht : 0 < T) (N k : ℕ) :
    (f.aliases T N k).Covers
      (f.scaled (aliasBound f.poly N k ((arg T)^2) ((arg T)⁻¹^2)) : ℂ) := by
  have pos : 0 < arg T := lt_of_lt_of_le zero_lt_one (arg_ge_one ht)
  have hp := f.positive_covers (arg_covers ht) (invArg_covers T) pos.ne' (k+N)
  have hv : (invArgBall T).Covers (↑((arg T)⁻¹) : ℂ) := by
    rw [Complex.ofReal_inv]; exact invArg_covers T
  have ha : (argBall T).Covers (↑((arg T)⁻¹) : ℂ)⁻¹ := by
    rw [Complex.ofReal_inv, inv_inv]; exact arg_covers ht
  have hm := f.positive_covers hv ha (inv_ne_zero pos.ne') (k-N)
  simpa only [aliases, scaled, aliasBound, value, add_div, Complex.ofReal_add] using hp.plus hm

end DominationUnimodality.GridBall.Family
