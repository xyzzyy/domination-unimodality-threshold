module

public import DominationUnimodality.GridMatrix
public import DominationUnimodality.CyclicGrid
import Mathlib.Tactic.Ring

/-! Certified evaluations of the cyclic transfer polynomials. Factor the
normalization into each bundle before exponentiation. -/

@[expose] public section

namespace DominationUnimodality.GridBall

open Polynomial Finset

noncomputable def ev (z : ℂ) : ℕ[X] →+* ℂ := eval₂RingHom (Nat.castRingHom ℂ) z

@[simp] theorem ev_X (z : ℂ) : ev z X = z := by simp [ev]

noncomputable def nonemptyPoly (b : ℕ) : ℕ[X] :=
  rankPolynomial (fun s : Finset (Fin b) => s.Nonempty)

theorem ev_nonempty (z : ℂ) (b : ℕ) :
    ev z (nonemptyPoly b) = (1+z)^b - 1 := by
  have h := congrArg (ev z) (rankPolynomial_nonempty_add_one (α:=Fin b))
  rw [map_add, map_one, map_pow, map_add, map_one, ev_X, Fintype.card_fin] at h
  exact eq_sub_of_add_eq h

def nonemptyBall (x : GridBall) (b : ℕ) : GridBall :=
  (((integer 1).plus x).power b).minus (integer 1)

variable {x v : GridBall} {z u : ℂ}

theorem Covers.nonempty (hx : x.Covers z) (b : ℕ) :
    (nonemptyBall x b).Covers (ev z (nonemptyPoly b)) := by
  rw [ev_nonempty]
  exact ((one_covers.plus hx).power b).minus one_covers

def normalizeBundle (v : GridBall) (p b : ℕ) : GridBall :=
  (v.times (fraction 1 2)).power (2*p+b)

theorem Covers.normalizeBundle (hv : v.Covers u) (p b : ℕ) :
    (GridBall.normalizeBundle v p b).Covers ((u/2)^(2*p+b)) := by
  have h : (fraction 1 2).Covers ((1:ℂ)/2) := by
    simpa using fraction_covers 1 (show (0:ℤ) < 2 by decide)
  rw [← mul_one_div u 2]
  exact (hv.times h).power _

/-- The same trace computation applies to the Boolean and the integer states. -/
theorem trace_scaled {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {e : Fin d ≃ ι} {a : Rows d} {A : Matrix ι ι ℕ[X]} {c : ℂ} (m : ℕ)
    (h : ∀ i j, (read a i j).Covers (ev z (A (e i) (e j)) * c)) :
    (trace (mpower a m)).Covers (ev z (Matrix.trace (A ^ m)) * c^m) := by
  have mat : Encloses e a (c • A.map (ev z)) := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, mul_comm]
    exact h i j
  have he := (mat.mpower m).trace
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul, mul_comm] at he
  rw [AddMonoidHom.map_trace, Matrix.map_pow]
  exact he

def ordRows (x v : GridBall) (p q b : ℕ) : Rows (p+1) :=
  let common := (nonemptyBall x b).times (((integer 1).plus x).power (2*p))
  let factor := normalizeBundle v p b
  let row := Vector.ofFn fun i : Fin (p+1) =>
    (integer (p.choose i.val)).times (x.power (p-i.val))
  make fun i j =>
    let r := i.val+j.val
    let empty := (x.power r).times (((integer 1).plus x).power (2*p-r))
    row[i.val].times (((common.plus empty).times factor).power q)

theorem ordRows_covers (hx : x.Covers z) (hv : v.Covers u) (p q b : ℕ)
    (i j : Fin (p+1)) :
    (read (ordRows x v p q b) i j).Covers
      (ev z (cyclicOrdinaryMatrix p q b i j) * ((u/2)^(2*p+b))^q) := by
  have h1 := one_covers.plus hx
  have base := (hx.nonempty b).times (h1.power (2*p))
  have empty := (hx.power (i.val+j.val)).times (h1.power (2*p-(i.val+j.val)))
  have right := ((base.plus empty).times (hv.normalizeBundle p b)).power q
  have left := (integer_covers (p.choose i.val)).times (hx.power (p-i.val))
  have proof := left.times right
  rw [mul_pow, ← mul_assoc] at proof
  simpa only [ordRows, read_make, Vector.getElem_ofFn, Fin.eta, cyclicOrdinaryMatrix,
    Matrix.of_apply, cyclicOrdinaryBundlePolynomial, map_mul, map_add, map_pow,
    map_natCast, ev_X, map_one, Int.cast_natCast, nonemptyPoly] using proof

def normDegree (m p q b : ℕ) := m*q*(2*p+b)

def ordEval (x v : GridBall) (m p q b : ℕ) : GridBall :=
  trace (mpower (ordRows x v p q b) m)

theorem ordEval_covers (hx : x.Covers z) (hv : v.Covers u) (m p q b : ℕ) :
    (ordEval x v m p q b).Covers
      (ev z (Matrix.trace (cyclicOrdinaryMatrix p q b ^ m)) * (u/2)^normDegree m p q b) := by
  have h := trace_scaled (e:=Equiv.refl (Fin (p+1))) (A:=cyclicOrdinaryMatrix p q b)
    (z:=z) (c:=((u/2)^(2*p+b))^q) m (ordRows_covers hx hv p q b)
  rw [← pow_mul, ← pow_mul, show (2*p+b)*(q*m) = normDegree m p q b by unfold normDegree; ring] at h
  exact h

private theorem ev_left (z : ℂ) (p : ℕ) (a : Bool) :
    ev z (rankPolynomial fun s : Finset (Fin p) => leftSelectionState s = a) =
      if a then z^p else (1+z)^p - z^p := by
  classical
  cases a with
  | true =>
    rw [rankPolynomial_congr _ (fun s : Finset (Fin p) => s = univ) (by simp [leftSelectionState]),
      rankPolynomial_full, map_pow, ev_X]
    rfl
  | false =>
    have parts : rankPolynomial (fun s : Finset (Fin p) => s = univ)
        + rankPolynomial (fun s : Finset (Fin p) => leftSelectionState s = false)
        = rankPolynomial (fun _ : Finset (Fin p) => True) := by
      rw [rankPolynomial_congr (fun s : Finset (Fin p) => leftSelectionState s = false)
        (fun s : Finset (Fin p) => s ≠ univ) (by simp [leftSelectionState])]
      unfold rankPolynomial
      rw [sum_filter_add_sum_filter_not]
      simp
    rw [rankPolynomial_full, rankPolynomial_all, Fintype.card_fin] at parts
    have h := congrArg (ev z) parts
    simp only [map_add, map_pow, map_one, ev_X] at h
    exact eq_sub_of_add_eq' h

private theorem ev_total_bundle (z : ℂ) (b : ℕ) (a c : Bool) :
    ev z (cyclicTotalBundlePolynomial b a c) =
      if a = true ∧ c = true then (1+z)^b else ev z (nonemptyPoly b) := by
  unfold cyclicTotalBundlePolynomial
  split
  · next h =>
    rw [rankPolynomial_congr _ (fun _ : Finset (Fin b) => True) (by simp [h]),
      rankPolynomial_all, Fintype.card_fin, map_pow, map_add, map_one, ev_X]
  · next h =>
    rw [rankPolynomial_congr _ (fun s : Finset (Fin b) => s.Nonempty) (by simp [h])]
    rfl

def totalRows (x v : GridBall) (p q b : ℕ) : Rows 2 :=
  let h := (integer 1).plus x
  let factor := (h.power (2*p)).times (normalizeBundle v p b)
  let full := x.power p
  let part := (h.power p).minus full
  make fun i j =>
    let right := if finTwoEquiv i = true ∧ finTwoEquiv j = true then h.power b else nonemptyBall x b
    (if finTwoEquiv i then full else part).times ((right.times factor).power q)

theorem totalRows_covers (hx : x.Covers z) (hv : v.Covers u) (p q b : ℕ) (i j : Fin 2) :
    (read (totalRows x v p q b) i j).Covers
      (ev z (cyclicTotalMatrix p q b (finTwoEquiv i) (finTwoEquiv j)) *
        ((1+z)^(2*p) * (u/2)^(2*p+b))^q) := by
  have h1 := one_covers.plus hx
  simp only [totalRows, read_make, cyclicTotalMatrix, Matrix.of_apply, map_mul, map_pow,
    ev_left, ev_total_bundle, mul_assoc, ← mul_pow]
  apply Covers.times
  · split
    · exact hx.power p
    · exact (h1.power p).minus (hx.power p)
  · apply Covers.power
    refine Covers.times ?_ ((h1.power _).times (hv.normalizeBundle p b))
    split
    · exact h1.power b
    · exact hx.nonempty b

def totalEval (x v : GridBall) (m p q b : ℕ) : GridBall :=
  trace (mpower (totalRows x v p q b) m)

theorem totalEval_covers (hx : x.Covers z) (hv : v.Covers u) (m p q b : ℕ) :
    (totalEval x v m p q b).Covers
      (ev z (Matrix.trace (cyclicTotalMatrix p q b ^ m) * (1+X)^(2*m*p*q)) *
        (u/2)^normDegree m p q b) := by
  have h := trace_scaled (e:=finTwoEquiv) (A:=cyclicTotalMatrix p q b)
    (z:=z) (c:=((1+z)^(2*p)*(u/2)^(2*p+b))^q) m (totalRows_covers hx hv p q b)
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
    show (2*p+b)*(q*m) = normDegree m p q b by unfold normDegree; ring,
    show 2*p*(q*m) = 2*m*p*q by ring, ← mul_assoc] at h
  rw [map_mul, map_pow, map_add, map_one, ev_X]
  exact h

/-- Include the dummy and anchor polynomial before the two ordinary corrections. -/
def anchorEval (x : GridBall) (b : ℕ) (ordinary : Bool) : GridBall :=
  let h := ((integer 1).plus x).times (nonemptyBall x (b+1))
  if ordinary then h.plus x else h

noncomputable def anchorPoly (b : ℕ) (ordinary : Bool) : ℕ[X] :=
  let h := (1+X) * nonemptyPoly (b+1)
  if ordinary then h + X else h

theorem anchorEval_covers (hx : x.Covers z) (b : ℕ) (ordinary : Bool) :
    (anchorEval x b ordinary).Covers (ev z (anchorPoly b ordinary)) := by
  have h := (one_covers.plus hx).times (hx.nonempty (b+1))
  cases ordinary <;> simp only [anchorEval, anchorPoly, Bool.false_eq_true, ite_false,
    ite_true, map_add, map_mul, map_one, ev_X]
  · exact h
  · exact h.plus hx

structure Family where
  m : ℕ
  p : ℕ
  q : ℕ
  b : ℕ
  ordinary : Bool
  bipartite : Bool
  deriving Repr

namespace Family

def degree (f : Family) := normDegree f.m f.p f.q f.b

noncomputable def base (f : Family) : ℕ[X] :=
  if f.ordinary then Matrix.trace (cyclicOrdinaryMatrix f.p f.q f.b ^ f.m)
  else Matrix.trace (cyclicTotalMatrix f.p f.q f.b ^ f.m) * (1+X)^(2*f.m*f.p*f.q)

noncomputable def poly (f : Family) : ℕ[X] :=
  if f.bipartite then f.base * anchorPoly f.b f.ordinary else f.base

def evalBase (f : Family) (x v : GridBall) : GridBall :=
  if f.ordinary then ordEval x v f.m f.p f.q f.b else totalEval x v f.m f.p f.q f.b

def evaluate (f : Family) (x v : GridBall) : GridBall :=
  let a := f.evalBase x v
  if f.bipartite then a.times (anchorEval x f.b f.ordinary) else a

theorem evalBase_covers (f : Family) (hx : x.Covers z) (hv : v.Covers u) :
    (f.evalBase x v).Covers (ev z f.base * (u/2)^f.degree) := by
  unfold evalBase base
  split
  · exact ordEval_covers hx hv _ _ _ _
  · exact totalEval_covers hx hv _ _ _ _

theorem evaluate_covers (f : Family) (hx : x.Covers z) (hv : v.Covers u) :
    (f.evaluate x v).Covers (ev z f.poly * (u/2)^f.degree) := by
  unfold evaluate poly
  split
  · rw [map_mul, mul_right_comm]
    exact (f.evalBase_covers hx hv).times (anchorEval_covers hx _ _)
  · exact f.evalBase_covers hx hv

end Family
end DominationUnimodality.GridBall
