module

public import DominationUnimodality.GridBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An executable test for two strict inequalities between actual coefficients. -/

@[expose] public section

namespace DominationUnimodality.GridBall.Family

open Polynomial
set_option synthInstance.maxSize 1024

noncomputable def target (f : Family) : ℕ[X] :=
  if f.bipartite then dominationPolynomial (cyclicBipartiteGraph f.m f.p f.q f.b) f.ordinary
  else dominationPolynomial (cyclicSplitGraph f.m f.p f.q f.b) f.ordinary

theorem model (f : Family) (hm : 2 ≤ f.m) (hp : 0 < f.p) (hq : 0 < f.q)
    {N t : ℕ} (ht : 2*(t+1) ≤ N) :
    GridModel f.target f.poly N (t+1) (f.tail N (t+1)) f.loss := by
  have hn : 0 < N := by omega
  rcases f with ⟨_ | n, p, q, b, o, a⟩
  · contradiction
  cases o <;> cases a
  · exact gridModel_total_split n p q b hm hp hq hn ht
  · simpa only [target, poly, base, tail, loss, anchorPoly, nonemptyPoly, Bool.false_eq_true,
      Bool.false_and, ite_true, ite_false, pow_succ, mul_assoc] using
        gridModel_total_bipartite n p q b hp hq hn ht
  · exact gridModel_ordinary_split n p q b hp hq hn ht
  · exact gridModel_ordinary_bipartite n p q b hp hq hn ht

/-- The certificate contains only parameters. The evaluator recomputes every
sample and every error term using the integer arithmetic of GridBall. -/
structure Request where
  N : ℕ
  t : ℕ
  T : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  deriving Repr

def margin (f : Family) (r : Request) : ℤ :=
  let data := f.sampleTable r.N (r.t+1)
  let middle := (f.average r.N r.t data r.j).upper
  let cost := 2 * (f.tailBall r.N (r.t+1)).upper + f.lossBall.upper
  let outer (i : ℕ) := (f.average r.N r.t data i).lower - (f.aliases r.T r.N i).upper
  min (outer r.i) (outer r.k) - (middle + cost)

private theorem compare_scaled (f : Family) {i j e a l : ℝ} {I J E A L : GridBall}
    (hi : I.Covers (f.scaled i : ℂ)) (hj : J.Covers (f.scaled j : ℂ))
    (he : E.Covers (f.scaled e : ℂ)) (ha : A.Covers (f.scaled a : ℂ))
    (hl : L.Covers (f.scaled l : ℂ))
    (check : J.upper + (2 * E.upper + L.upper) < I.lower - A.upper) :
    j + e + l < i - e - a := by
  have hc : (J.upper : ℝ) + (2 * E.upper + L.upper) < I.lower - A.upper := by
    exact_mod_cast check
  have h1 := hi.re_bounds.1
  have h2 := hj.re_bounds.2
  have h3 := he.re_bounds.2
  have h4 := ha.re_bounds.2
  have h5 := hl.re_bounds.2
  simp only [Complex.ofReal_re] at h1 h2 h3 h4 h5
  have h : f.scaled j * scale + f.scaled e * scale + f.scaled l * scale <
      f.scaled i * scale - f.scaled e * scale - f.scaled a * scale := by
    linarith only [hc, h1, h2, h3, h4, h5]
  unfold scaled at h
  simp only [← add_mul, ← sub_mul, ← add_div, ← sub_div] at h
  exact (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^f.degree)).mp
    (lt_of_mul_lt_mul_right h scale_pos_real.le)

theorem strictValley (f : Family) (r : Request)
    (hm : 2 ≤ f.m) (hp : 0 < f.p) (hq : 0 < f.q)
    (ht : 2*(r.t+1) ≤ r.N) (hT : 0 < r.T) (check : 0 < f.margin r) :
    f.target.coeff r.j < min (f.target.coeff r.i) (f.target.coeff r.k) := by
  have hn : 0 < r.N := by omega
  have model := f.model hm hp hq ht
  have ha := arg_ge_one hT
  have hr : 1 ≤ (arg r.T)^2 := one_le_pow₀ ha
  have hs : 0 < (arg r.T)⁻¹^2 := by have := lt_of_lt_of_le zero_lt_one ha; positivity
  have hs' : (arg r.T)⁻¹^2 ≤ 1 := by
    rw [inv_pow]; exact inv_le_one_of_one_le₀ hr
  unfold margin at check
  dsimp only at check
  have both := lt_min_iff.mp (sub_pos.mp check)
  have hc (k : ℕ) (h : k = r.i ∨ k = r.k) : f.target.coeff r.j < f.target.coeff k := by
    apply model.tail.compare hn hr hs hs' (model.lower k) (model.upper r.j)
    apply f.compare_scaled (f.average_covers ht k) (f.average_covers ht r.j)
      (f.tailBall_covers hn (r.t+1) hq) (f.aliases_covers hT r.N k) f.lossBall_covers
    rcases h with rfl|rfl
    · exact both.1
    · exact both.2
  exact lt_min (hc _ (Or.inl rfl)) (hc _ (Or.inr rfl))

end DominationUnimodality.GridBall.Family
