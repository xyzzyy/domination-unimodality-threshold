module

public import DominationUnimodality.IntegerCertificate
public import DominationUnimodality.FiniteBounds
public meta import DominationUnimodality.IntegerCertificate
public meta import Mathlib.Data.Nat.Choose.Basic

/-! Replay the independent exact-integer certificate for the split
total-domination witness of minimum degree three. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

def widthTwoPureCount (m p q free k : ℕ) : ℕ :=
  (free + 2*(m*q)).choose (k-m*p) + widthTwoCoefficient (free+m*p) (m*q) (k-m*q)

def widthTwoResidualCount (m p q : ℕ) : ℕ :=
  Matrix.trace (widthTwoCountMatrix p q ^ m) + 3^(m*q) - (4^(m*q) + 2^(m*p) * 3^(m*q))

theorem widthTwoPureCount_eq (m p q free k : ℕ) (leftLe : m*p ≤ k)
    (rightLe : 2*(m*q) ≤ k) (top : k-m*q ≤ free+m*p) :
    ((rankPolynomial (@cyclicPureLeft m p q 2)) * (1+X)^free).coeff k +
      ((rankPolynomial (@cyclicPureRight m p q 2)) * (1+X)^free).coeff k =
      widthTwoPureCount m p q free k := by
  have first : (X^(m*p) * (1+X)^(2*(m*q))) * (1+X)^free =
      (X^(m*p) * (1+X)^(free+2*(m*q)) : ℕ[X]) := by
    rw [mul_assoc, ← pow_add, Nat.add_comm (2*(m*q))]
  have second : ((1+X)^(m*p) * (X*(2+X))^(m*q)) * (1+X)^free =
      X^(m*q) * (((2 : ℕ[X])+X)^(m*q) * (1+X)^(free+m*p)) := by
    rw [mul_pow]
    calc
      _ = X^(m*q) * (((2 : ℕ[X])+X)^(m*q) * ((1+X)^(m*p) * (1+X)^free)) := by
        generalize (1+X : ℕ[X])^(m*p) = A, (X : ℕ[X])^(m*q) = B,
          (2+X : ℕ[X])^(m*q) = C, (1+X : ℕ[X])^free = D
        ring
      _ = _ := by rw [← pow_add, Nat.add_comm (m*p) free]
  rw [widthTwoPureCount, rankPolynomial_cyclicPureLeft_two, rankPolynomial_cyclicPureRight_two,
    first, second, coeff_X_pow_mul', coeff_X_pow_mul',
    ite_eq_left leftLe, ite_eq_left (show m*q ≤ k by omega), coeff_one_add_X_pow, Nat.cast_id,
    widthTwoCoefficient_eq_coeff (show m*q ≤ k-m*q by omega) top]

/-- An integer comparison of pure coefficients and total residual mass
certifies the strict valley in the full split cyclic graph of bundle width two. -/
theorem widthTwoCyclicSplit_certificate (n p q : ℕ)
    (blocks : 2 ≤ n+1) (leftBundles : 0 < p) (rightBundles : 0 < q) {i j k : ℕ}
    (orders : i < j ∧ j < k)
    (lower : (n+1)*p ≤ i ∧ 2*((n+1)*q) ≤ i)
    (upper : k - (n+1)*q ≤ 2*(n+1)*p*q + (n+1)*p)
    (checked : let m := n+1
      let free := 2*m*p*q
      widthTwoPureCount m p q free j +
        (3^(m*q) + widthTwoResidualCount m p q) * free.choose (free/2) <
        min (widthTwoPureCount m p q free i) (widthTwoPureCount m p q free k)) :
    let a := (dominationPolynomial (cyclicSplitGraph (n+1) p q 2) false).coeff
    a j < min (a i) (a k) := by
  let m := n+1
  let free := 2*m*p*q
  let V := CyclicVariable m p q 2
  let P : Finset V → Prop := satisfiesClauses cyclicNeighborhood
  let L : Finset V → Prop := cyclicPureLeft
  let R : Finset V → Prop := cyclicPureRight
  let main := rankPolynomial P
  let l := rankPolynomial L
  let r := rankPolynomial R
  let overlap := rankPolynomial (fun s => L s ∧ R s)
  let residual := rankPolynomial (fun s => P s ∧ ¬ L s ∧ ¬ R s)
  have partition : main + overlap = l + r + residual :=
    rankPolynomial_pure_partition P L R (fun _ => cyclicPureLeft_valid) (fun _ => cyclicPureRight_valid)
  have factor : dominationPolynomial (cyclicSplitGraph m p q 2) false = main * (1+X)^free := by
    change dominationPolynomial (splitClauseGraph
      (cyclicNeighborhood (m:=m) (p:=p) (q:=q) (b:=2))) false = _
    rw [totalDominationPolynomial_splitClauseGraph _ (cyclicNeighborhood_two_disjoint
      (m:=m) (p:=p) (q:=q) (b:=2) blocks leftBundles rightBundles)]
    rw [show Fintype.card (CyclicClause m p q) = free by
      simp [CyclicClause, Fintype.card_prod, free]; ring]
  have lPoly : l = X^(m*p) * (1+X)^(2*(m*q)) := rankPolynomial_cyclicPureLeft_two m p q
  have rPoly : r = (1+X)^(m*p) * (X*(2+X))^(m*q) := rankPolynomial_cyclicPureRight_two m p q
  have overlapPoly : overlap = X^(m*p) * (X*(2+X))^(m*q) :=
    rankPolynomial_cyclicPureOverlap_two m p q
  have evalLeft : l.eval 1 = 4^(m*q) := by
    rw [lPoly]
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, one_pow, one_mul, pow_mul]
    norm_num
  have evalRight : r.eval 1 = 2^(m*p) * 3^(m*q) := by
    rw [rPoly]
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_ofNat, one_mul]
  have evalOverlap : overlap.eval 1 = 3^(m*q) := by
    rw [overlapPoly]
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_ofNat, one_pow, one_mul]
  have evalMain : main.eval 1 = Matrix.trace (widthTwoCountMatrix p q ^ m) :=
    eval_rankPolynomial_cyclicClauses_two n p q
  have evalResidual : residual.eval 1 = widthTwoResidualCount m p q := by
    have mass := congrArg (Polynomial.eval 1) partition
    simp only [eval_add, evalLeft, evalRight, evalOverlap, evalMain] at mass
    exact Nat.eq_sub_of_add_eq' mass.symm
  have coeff (u : ℕ) (lowerU : i ≤ u) (upperU : u ≤ k) :
      (l * (1+X)^free).coeff u + (r * (1+X)^free).coeff u = widthTwoPureCount m p q free u := by
    have leftLe : m*p ≤ u := lower.1.trans lowerU
    have rightLe : 2*(m*q) ≤ u := lower.2.trans lowerU
    have top : u-m*q ≤ free+m*p := (Nat.sub_le_sub_right upperU _).trans upper
    exact widthTwoPureCount_eq m p q free u leftLe rightLe top
  change widthTwoPureCount m p q free j + _ < _ at checked
  have lo := (lt_min_iff.mp checked).1
  have hi := (lt_min_iff.mp checked).2
  have certified := strictValley_of_pure_binomial_bounds main l r overlap residual free partition orders
    (by
      rw [coeff j orders.1.le orders.2.le, coeff i le_rfl (orders.1.trans orders.2).le, evalOverlap, evalResidual]
      exact lo)
    (by
      rw [coeff j orders.1.le orders.2.le, coeff k (orders.1.trans orders.2).le le_rfl, evalOverlap, evalResidual]
      exact hi)
  dsimp only
  rw [factor]
  exact certified.2.2

theorem degreeThreeIntegerComparison :
    let m := 79+1
    let free := 2*m*22*53
    widthTwoPureCount m 22 53 free 99547 +
        (3^(m*53) + widthTwoResidualCount m 22 53) * free.choose (free/2) <
      min (widthTwoPureCount m 22 53 free 99280) (widthTwoPureCount m 22 53 free 99813) := by
  native_decide

/-- The split graph in the degree-three certificate has the strict valley
at the three published ranks. -/
theorem degreeThreeSplit_strictValley :
    let a := (dominationPolynomial (cyclicSplitGraph (79+1) 22 53 2) false).coeff
    a 99547 < min (a 99280) (a 99813) :=
  @widthTwoCyclicSplit_certificate 79 22 53 (by omega) (by omega) (by omega) 99280 99547 99813
    (by omega) (by omega) (by omega) degreeThreeIntegerComparison

theorem degreeThreeSplit_nonunimodal :
    ¬ UnimodalThrough (dominationPolynomial (cyclicSplitGraph (79+1) 22 53 2) false).coeff
      196800 :=
  not_unimodalThrough_of_strictValley (by omega) (by omega) (by omega)
    degreeThreeSplit_strictValley

theorem degreeThreeSplit_certificate :
    let G := cyclicSplitGraph (79+1) 22 53 2
    G.Connected ∧ HasMinimumDegree G 3 ∧
      Fintype.card (CyclicVariable (79+1) 22 53 2 ⊕ CyclicClause (79+1) 22 53) = 196800 ∧
      ¬ UnimodalThrough (dominationPolynomial G false).coeff 196800 :=
  ⟨cyclicSplit_connected (by omega) (by omega),
    cyclicSplit_minDegree (by omega) (by omega) (by omega),
    (cyclicSplit_order _ _ _ _).trans (by omega), degreeThreeSplit_nonunimodal⟩

end DominationUnimodality
