module

public import DominationUnimodality.DegreeThreeWitness
public meta import DominationUnimodality.DegreeThreeWitness
public meta import Mathlib.Data.Nat.Choose.Basic

/-! Exact-integer replay for the bipartite degree-three witness. -/

@[expose] public section

open Finset Polynomial
set_option synthInstance.maxSize 256

namespace DominationUnimodality

def widthTwoAnchoredPureCount (m p q free k : ℕ) : ℕ :=
  3 * widthTwoPureCount m p q free (k-1) + 3 * widthTwoPureCount m p q free (k-2) +
    widthTwoPureCount m p q free (k-3)

noncomputable def threeAnchors : ℕ[X] := rankPolynomial (fun S : Finset (Fin 3) => S.Nonempty)

private theorem threeAnchors_polynomial : threeAnchors = C 3 * X + C 3 * X^2 + X^3 := by
  apply add_right_cancel (b := (1 : ℕ[X]))
  rw [threeAnchors, rankPolynomial_nonempty_add_one, Fintype.card_fin]
  have c : C (3 : ℕ) = (3 : ℕ[X]) := by
    simpa only [Nat.cast_ofNat] using (C_eq_natCast (R := ℕ) 3)
  rw [c]
  ring

theorem coeff_mul_threeAnchors (p : ℕ[X]) {k : ℕ} (hk : 3 ≤ k) :
    (p * threeAnchors).coeff k = 3*p.coeff (k-1) + 3*p.coeff (k-2) + p.coeff (k-3) := by
  rw [threeAnchors_polynomial, mul_add, mul_add, coeff_add, coeff_add]
  have term (d : ℕ) (small : d ≤ k) :
      (p * (C 3 * X^d)).coeff k = 3 * p.coeff (k-d) := by
    rw [← mul_assoc, mul_comm p, coeff_mul_X_pow', ite_eq_left small, coeff_C_mul]
  have first := term 1 (by omega)
  rw [pow_one] at first
  rw [first, term 2 (by omega), coeff_mul_X_pow', ite_eq_left hk]

theorem widthTwoAnchoredPureCount_eq (m p q free k : ℕ)
    (leftLe : m*p+3 ≤ k) (rightLe : 2*(m*q)+3 ≤ k) (top : k-m*q ≤ free+m*p) :
    (((rankPolynomial (@cyclicPureLeft m p q 2)) * threeAnchors) * (1+X)^free).coeff k +
      (((rankPolynomial (@cyclicPureRight m p q 2)) * threeAnchors) * (1+X)^free).coeff k =
      widthTwoAnchoredPureCount m p q free k := by
  have exchange (p : ℕ[X]) : p * threeAnchors * (1+X)^free = p * (1+X)^free * threeAnchors := by
    rw [mul_assoc, mul_comm threeAnchors, ← mul_assoc]
  have P (d : ℕ) (hd : d ≤ 3) :
      ((rankPolynomial (@cyclicPureLeft m p q 2)) * (1+X)^free).coeff (k-d) +
        ((rankPolynomial (@cyclicPureRight m p q 2)) * (1+X)^free).coeff (k-d) =
        widthTwoPureCount m p q free (k-d) :=
    widthTwoPureCount_eq m p q free (k-d) (by omega) (by omega) (by omega)
  rw [widthTwoAnchoredPureCount, exchange, exchange, coeff_mul_threeAnchors _ (by omega),
    coeff_mul_threeAnchors _ (by omega), ← P 1 (by omega), ← P 2 (by omega), ← P 3 (by omega)]
  ring

/-- The same exact integer comparison handles the three anchors of the
bipartite width-two cyclic witness. -/
theorem widthTwoCyclicBipartite_certificate (n p q : ℕ)
    (leftBundles : 0 < p) (rightBundles : 0 < q) {i j k : ℕ}
    (orders : i < j ∧ j < k)
    (lower : (n+1)*p+3 ≤ i ∧ 2*((n+1)*q)+3 ≤ i)
    (upper : k - (n+1)*q ≤ 2*(n+1)*p*q + 1 + (n+1)*p)
    (checked : let m := n+1
      let free := 2*m*p*q+1
      widthTwoAnchoredPureCount m p q free j +
        (3^(m*q) + widthTwoResidualCount m p q)*7 * free.choose (free/2) <
        min (widthTwoAnchoredPureCount m p q free i) (widthTwoAnchoredPureCount m p q free k)) :
    let a := (dominationPolynomial (cyclicBipartiteGraph (n+1) p q 2) false).coeff
    a j < min (a i) (a k) := by
  let m := n+1
  let free := 2*m*p*q+1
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
  have anchored : main * threeAnchors + overlap * threeAnchors =
      l * threeAnchors + r * threeAnchors + residual * threeAnchors := by
    simpa only [add_mul] using congrArg (fun p : ℕ[X] => p * threeAnchors) partition
  have factor : dominationPolynomial (cyclicBipartiteGraph m p q 2) false =
      (main * threeAnchors) * (1+X)^free := by
    rw [totalDominationPolynomial_cyclicBipartite n p q 2 leftBundles rightBundles,
      ← rankPolynomial_cyclicClauses]
    change main * (1+X)^free * threeAnchors = _
    rw [mul_assoc, mul_comm ((1+X : ℕ[X])^free), ← mul_assoc]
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
  have evalAnchor : threeAnchors.eval 1 = 7 := by rw [threeAnchors_polynomial]; norm_num
  have coeff (u : ℕ) (lowerU : i ≤ u) (upperU : u ≤ k) :
      (l * threeAnchors * (1+X)^free).coeff u + (r * threeAnchors * (1+X)^free).coeff u =
        widthTwoAnchoredPureCount m p q free u :=
    widthTwoAnchoredPureCount_eq m p q free u (lower.1.trans lowerU) (lower.2.trans lowerU)
      ((Nat.sub_le_sub_right upperU _).trans upper)
  change widthTwoAnchoredPureCount m p q free j + _ < _ at checked
  have certified := strictValley_of_pure_binomial_bounds (main * threeAnchors) (l * threeAnchors)
    (r * threeAnchors) (overlap * threeAnchors) (residual * threeAnchors) free anchored orders
    (by
      rw [coeff j orders.1.le orders.2.le, coeff i le_rfl (orders.1.trans orders.2).le,
        eval_mul, eval_mul, evalAnchor, evalOverlap, evalResidual, ← add_mul]
      exact (lt_min_iff.mp checked).1)
    (by
      rw [coeff j orders.1.le orders.2.le, coeff k (orders.1.trans orders.2).le le_rfl,
        eval_mul, eval_mul, evalAnchor, evalOverlap, evalResidual, ← add_mul]
      exact (lt_min_iff.mp checked).2)
  dsimp only
  rw [factor]
  exact certified.2.2

theorem degreeThreeBipartiteIntegerComparison :
    let m := 79+1
    let free := 2*m*22*53+1
    widthTwoAnchoredPureCount m 22 53 free 99549 +
      (3^(m*53) + widthTwoResidualCount m 22 53)*7 * free.choose (free/2) <
      min (widthTwoAnchoredPureCount m 22 53 free 99282) (widthTwoAnchoredPureCount m 22 53 free 99816) := by
  native_decide

theorem degreeThreeBipartite_strictValley :
    let a := (dominationPolynomial (cyclicBipartiteGraph (79+1) 22 53 2) false).coeff
    a 99549 < min (a 99282) (a 99816) :=
  @widthTwoCyclicBipartite_certificate 79 22 53 (by omega) (by omega) 99282 99549 99816
    (by omega) (by omega) (by omega) degreeThreeBipartiteIntegerComparison

theorem degreeThreeBipartite_nonunimodal :
    ¬ UnimodalThrough (dominationPolynomial (cyclicBipartiteGraph (79+1) 22 53 2) false).coeff
      196804 :=
  not_unimodalThrough_of_strictValley (by omega) (by omega) (by omega)
    degreeThreeBipartite_strictValley

theorem degreeThreeBipartite_certificate :
    let G := cyclicBipartiteGraph (79+1) 22 53 2
    G.Connected ∧ HasMinimumDegree G 3 ∧
      Fintype.card ((CyclicVariable (79+1) 22 53 2 ⊕ Fin 1) ⊕
        (CyclicClause (79+1) 22 53 ⊕ Fin 3)) = 196804 ∧
      ¬ UnimodalThrough (dominationPolynomial G false).coeff 196804 :=
  ⟨cyclicBipartite_connected _ _ _ _, cyclicBipartite_minDegree (by omega) (by omega) (by omega),
    (cyclicBipartite_order _ _ _ _).trans (by omega), degreeThreeBipartite_nonunimodal⟩

end DominationUnimodality
