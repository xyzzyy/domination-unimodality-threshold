module

public import DominationUnimodality.GridAlias
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Evaluate the analytic error and anchor corrections at the common scale. -/

@[expose] public section

namespace DominationUnimodality.GridBall

theorem Covers.rplus {x y : GridBall} {a b : ℝ} (hx : x.Covers (a:ℂ)) (hy : y.Covers (b:ℂ)) :
    (x.plus y).Covers (↑(a+b) : ℂ) := by rw [Complex.ofReal_add]; exact hx.plus hy

theorem Covers.rtimes {x y : GridBall} {a b : ℝ} (hx : x.Covers (a:ℂ)) (hy : y.Covers (b:ℂ)) :
    (x.times y).Covers (↑(a*b) : ℂ) := by rw [Complex.ofReal_mul]; exact hx.times hy

theorem Covers.rpow {x : GridBall} {a : ℝ} (hx : x.Covers (a:ℂ)) (n : ℕ) :
    (x.power n).Covers (↑(a^n) : ℂ) := by rw [Complex.ofReal_pow]; exact hx.power _

def decay (N t : ℕ) : GridBall :=
  (integer 1).minus ((integer 2).times ((fraction t N).power 2))

theorem decay_covers {N : ℕ} (hn : 0 < N) (t : ℕ) :
    (decay N t).Covers (gridDecay N t : ℂ) := by
  have h := one_covers.minus ((integer_covers 2).times
    ((fraction_covers t (show (0:ℤ) < N by omega)).power 2))
  simpa [decay, gridDecay] using h

def half : GridBall := fraction 1 2

theorem half_covers : half.Covers (↑(1/2:ℝ) : ℂ) := by
  simpa [half] using fraction_covers 1 (show (0:ℤ) < 2 by decide)

namespace Family

def variableCount (f : Family) : ℕ := f.m*(f.p+f.b*f.q)
def halfClauses (f : Family) : ℕ := f.m*f.p*f.q

noncomputable def tail (f : Family) (N t : ℕ) : ℝ :=
  if f.ordinary then
    let value := ordinaryGridError f.base f.m f.p f.q f.b N t
    if f.bipartite then value * gridMass (anchorPoly f.b true) else value
  else gridMass f.poly * gridDecay N t ^ (2*f.m*f.p*f.q)

noncomputable def loss (f : Family) : ℝ :=
  if f.ordinary && f.bipartite then ordinaryGridLoss f.base f.m f.p f.q f.b else 0

def ordinaryTail (f : Family) (N t : ℕ) : GridBall :=
  let main := (f.evalBase (integer 1) (integer 1)).times ((decay N t).power f.halfClauses)
  main.plus (half.power (f.degree - (f.variableCount + f.halfClauses)))

def tailBall (f : Family) (N t : ℕ) : GridBall :=
  if f.ordinary then
    if f.bipartite then (f.ordinaryTail N t).times (anchorEval (integer 1) f.b true)
    else f.ordinaryTail N t
  else f.mass.times ((decay N t).power (2*f.m*f.p*f.q))

def lossBall (f : Family) : GridBall :=
  if f.ordinary && f.bipartite then
    let proper := ((integer 2).power (f.b+1)).times (half.power f.degree)
    let uncovered := ((integer f.variableCount).times (f.evalBase (integer 1) (integer 1))).times
      (half.power (2*min f.p f.q))
    proper.plus uncovered
  else integer 0

theorem scaled_mul (f : Family) (a b : ℝ) : f.scaled (a*b) = f.scaled a * b := by
  unfold scaled
  ring

theorem scaled_add (f : Family) (a b : ℝ) : f.scaled (a+b) = f.scaled a + f.scaled b := by
  unfold scaled
  ring

theorem ordinaryTail_covers (f : Family) {N : ℕ} (hn : 0 < N) (t : ℕ) (hq : 0 < f.q) :
    (f.ordinaryTail N t).Covers
      (f.scaled (ordinaryGridError f.base f.m f.p f.q f.b N t) : ℂ) := by
  have bound : f.variableCount + f.halfClauses ≤ f.degree := by
    have h : f.m*f.p ≤ f.m*f.p*f.q := Nat.le_mul_of_pos_right _ hq
    unfold variableCount halfClauses degree normDegree
    nlinarith only [h]
  have pow : f.scaled ((2:ℝ)^f.variableCount * 2^f.halfClauses) =
      (1/2:ℝ)^(f.degree - (f.variableCount + f.halfClauses)) := by
    unfold scaled
    rw [← pow_add, one_div_pow, pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) bound,
      one_div, mul_inv_rev, inv_inv, div_eq_mul_inv]
  unfold ordinaryGridError
  unfold variableCount halfClauses at pow
  rw [scaled_add, scaled_mul, pow]
  exact (f.baseMass_covers.rtimes ((decay_covers hn t).rpow _)).rplus (half_covers.rpow _)

theorem tailBall_covers (f : Family) {N : ℕ} (hn : 0 < N) (t : ℕ) (hq : 0 < f.q) :
    (f.tailBall N t).Covers (f.scaled (f.tail N t) : ℂ) := by
  unfold tailBall tail
  split
  · split
    · rw [scaled_mul]
      have h := anchorEval_covers one_covers f.b true
      rw [ev_mass] at h
      exact (f.ordinaryTail_covers hn t hq).rtimes h
    · exact f.ordinaryTail_covers hn t hq
  · rw [scaled_mul]
    exact f.mass_covers.rtimes ((decay_covers hn t).rpow _)

theorem lossBall_covers (f : Family) : f.lossBall.Covers (f.scaled f.loss : ℂ) := by
  unfold lossBall loss
  split
  · have h2 : (integer 2).Covers (↑(2:ℝ) : ℂ) := by simpa using integer_covers 2
    have hv : (integer f.variableCount).Covers (↑(f.variableCount:ℝ) : ℂ) := by
      simpa using integer_covers f.variableCount
    have eq : f.scaled (ordinaryGridLoss f.base f.m f.p f.q f.b) =
        2^(f.b+1)*(1/2)^f.degree +
        f.variableCount*f.scaled (gridMass f.base)*(1/2)^(2*min f.p f.q) := by
      unfold ordinaryGridLoss scaled variableCount
      rw [one_div_pow, one_div_pow]
      ring
    rw [eq]
    exact ((h2.rpow _).rtimes (half_covers.rpow _)).rplus
      ((hv.rtimes f.baseMass_covers).rtimes (half_covers.rpow _))
  · simpa [scaled] using zero_covers

end Family
end DominationUnimodality.GridBall
