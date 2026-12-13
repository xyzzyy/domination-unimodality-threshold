module

public import DominationUnimodality.CyclicTransfer
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact coefficient extraction for width-two bundles. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

def widthTwoTerm (n b k j : ℕ) : ℕ := n.choose (k-j) * b.choose j * 2^(b-j)

/-- Move from one binomial convolution term to the next with one exact
integer division. -/
theorem widthTwoTerm_succ {n b k j : ℕ} (less : j < b) (within : b ≤ k) :
    widthTwoTerm n b k (j+1) =
      widthTwoTerm n b k j * (k-j) * (b-j) / (2 * (n-(k-j-1)) * (j+1)) ∨
      n < k-j := by
  by_cases h : k-j ≤ n
  · left
    have step : (k-j-1)+1 = k-j := by omega
    have down : n.choose (k-j) * (k-j) = n.choose (k-j-1) * (n-(k-j-1)) := by
      have eq := Nat.choose_succ_right_eq n (k-j-1)
      simpa only [step] using eq
    have up := Nat.choose_succ_right_eq b j
    have power : (2:ℕ)^(b-j) = 2^(b-(j+1))*2 := by
      rw [show b-j = b-(j+1)+1 by omega, pow_succ]
    have count : widthTwoTerm n b k (j+1) * (2 * (n-(k-j-1)) * (j+1)) =
        widthTwoTerm n b k j * (k-j) * (b-j) := by
      unfold widthTwoTerm
      rw [show k-(j+1) = k-j-1 by omega, power]
      calc
        _ = (n.choose (k-j-1) * (n-(k-j-1))) * (b.choose (j+1) * (j+1)) * (2^(b-(j+1))*2) := by ring
        _ = (n.choose (k-j) * (k-j)) * (b.choose j * (b-j)) * (2^(b-(j+1))*2) := by
          rw [down, ← up]
        _ = _ := by ring
    have pos : 0 < n-(k-j-1) := by omega
    rw [← count, Nat.mul_div_cancel _ (by positivity : 0 < 2 * (n-(k-j-1)) * (j+1))]
  · exact Or.inr (Nat.lt_of_not_ge h)

/-- The optimized recurrence includes the supplied starting term and then
adds the specified number of further terms. -/
def widthTwoTail (n b k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, term => term
  | steps+1, j, term => term +
      widthTwoTail n b k steps (j+1)
        (term * (k-j) * (b-j) / (2 * (n-(k-j-1)) * (j+1)))

theorem widthTwoTail_eq_sum {n b k : ℕ} (within : b ≤ k) (exponent : k ≤ n)
    (steps j : ℕ) (rangeEnds : j + steps ≤ b) :
    widthTwoTail n b k steps j (widthTwoTerm n b k j) =
      ∑ r ∈ range (steps+1), widthTwoTerm n b k (j+r) := by
  induction steps generalizing j with
  | zero => simp [widthTwoTail]
  | succ steps ih =>
    have recurrence := (widthTwoTerm_succ (show j < b by omega) within (n := n)).resolve_right (by omega)
    rw [widthTwoTail, ← recurrence, ih (j+1) (by omega),
      sum_range_succ' (fun r => widthTwoTerm n b k (j+r)) (steps+1)]
    simp only [Nat.add_zero, add_comm (widthTwoTerm n b k j)]
    apply congrArg (fun s : ℕ => s + widthTwoTerm n b k j)
    apply sum_congr rfl
    intro r _
    congr 1
    omega

/-- Extract one coefficient of the polynomial on free choices and
width-two nonempty choices after removing their mandatory selections. -/
def widthTwoCoefficient (n b k : ℕ) : ℕ :=
  widthTwoTail n b k b 0 (widthTwoTerm n b k 0)

theorem widthTwoCoefficient_eq_coeff {n b k : ℕ} (within : b ≤ k) (exponent : k ≤ n) :
    widthTwoCoefficient n b k = (((2 : ℕ[X]) + X)^b * (1+X)^n).coeff k := by
  rw [widthTwoCoefficient, widthTwoTail_eq_sum within exponent _ _ (by omega), coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Nat.zero_add]
  have two : ((2 : ℕ[X]) + X) = X + C (2 : ℕ) := by norm_num [add_comm]
  rw [two]
  simp only [coeff_X_add_C_pow, coeff_one_add_X_pow, Nat.cast_id, Nat.succ_eq_add_one]
  rw [← sum_subset (range_subset_range.mpr (show b+1 ≤ k+1 by omega)) (f := fun r =>
    2^(b-r) * b.choose r * n.choose (k-r))]
  · apply sum_congr rfl
    intro r _
    unfold widthTwoTerm
    ring
  · intro r _ hr
    rw [mem_range] at hr
    simp [Nat.choose_eq_zero_of_lt (show b < r by omega)]

/-- A full left block has just one selection. -/
theorem rankPolynomial_full (p : ℕ) :
    rankPolynomial (fun s : Finset (Fin p) => s = univ) = X^p := by
  unfold rankPolynomial
  have eq : (univ : Finset (Finset (Fin p))).filter (fun s => s = univ) = {univ} := by
    ext s
    simp
  simp [eq]

/-- The three nonempty subsets of a two-vertex bundle have sizes 1, 1, and 2. -/
theorem widthTwoBundlePolynomial :
    rankPolynomial (fun s : Finset (Fin 2) => s.Nonempty) = X * (2+X) := by
  apply add_right_cancel (b := (1 : ℕ[X]))
  rw [rankPolynomial_nonempty_add_one, Fintype.card_fin]
  ring

theorem rankPolynomial_cyclicPureLeft_two (m p q : ℕ) :
    rankPolynomial (@cyclicPureLeft m p q 2) = X^(m*p) * (1+X)^(2*(m*q)) := by
  rw [rankPolynomial_congr _ (fun s => (∀ i, (cyclicVariableChoicesEquiv m p q 2 s).1 i = univ) ∧
    (∀ _j : Fin m × Fin q, True)) (by simp [cyclicPureLeft]),
    rankPolynomial_cyclic_product m p q 2 (fun s => s = univ) (fun _ => True)]
  rw [rankPolynomial_full, rankPolynomial_all, Fintype.card_fin, ← pow_mul, ← pow_mul, Nat.mul_comm p m]

theorem rankPolynomial_cyclicPureRight_two (m p q : ℕ) :
    rankPolynomial (@cyclicPureRight m p q 2) = (1+X)^(m*p) * (X*(2+X))^(m*q) := by
  rw [rankPolynomial_congr _ (fun s => (∀ _i : Fin m, True) ∧
    (∀ j, ((cyclicVariableChoicesEquiv m p q 2 s).2 j).Nonempty)) (by simp [cyclicPureRight]),
    rankPolynomial_cyclic_product m p q 2 (fun _ => True) Finset.Nonempty,
    rankPolynomial_all, Fintype.card_fin, widthTwoBundlePolynomial,
    ← pow_mul, Nat.mul_comm p m]

theorem rankPolynomial_cyclicPureOverlap_two (m p q : ℕ) :
    rankPolynomial (fun s => @cyclicPureLeft m p q 2 s ∧ cyclicPureRight s) =
      X^(m*p) * (X*(2+X))^(m*q) := by
  change rankPolynomial (fun s : Finset (CyclicVariable m p q 2) =>
    (∀ i, (cyclicVariableChoicesEquiv m p q 2 s).1 i = univ) ∧
      (∀ j, ((cyclicVariableChoicesEquiv m p q 2 s).2 j).Nonempty)) = _
  rw [rankPolynomial_cyclic_product m p q 2 (fun s => s = univ) Finset.Nonempty,
    rankPolynomial_full, widthTwoBundlePolynomial,
    ← pow_mul, Nat.mul_comm p m]

/-- The integer matrix for counting cyclic selections at x = 1. -/
def widthTwoCountMatrix (p q : ℕ) : Matrix Bool Bool ℕ := Matrix.of fun a c =>
  if a then (if c then 4^q else 3^q) else (2^p-1)*3^q

private theorem leftSelectionState_eval_false (p : ℕ) :
    (rankPolynomial (fun s : Finset (Fin p) => leftSelectionState s = false)).eval 1 =
      2^p-1 := by
  have h := sum_filter_add_sum_filter_not (s := (univ : Finset (Finset (Fin p))))
    (fun s => s = univ) (fun s => (X : ℕ[X]) ^ s.card)
  have parts : rankPolynomial (fun s : Finset (Fin p) => s = univ) +
      rankPolynomial (fun s : Finset (Fin p) => leftSelectionState s = false) =
      rankPolynomial (fun _ : Finset (Fin p) => True) := by
    rw [rankPolynomial_congr (fun s : Finset (Fin p) => leftSelectionState s = false) (fun s => s ≠ univ)
      (by simp [leftSelectionState])]
    simpa [rankPolynomial] using h
  rw [rankPolynomial_full, rankPolynomial_all, Fintype.card_fin] at parts
  have evaluated := congrArg (Polynomial.eval 1) parts
  simp only [eval_add, eval_pow, eval_X, one_pow, eval_one] at evaluated
  norm_num at evaluated
  omega

theorem eval_cyclicTotalMatrix_two (p q : ℕ) :
    (cyclicTotalMatrix p q 2).map (Polynomial.eval 1) = widthTwoCountMatrix p q := by
  ext a c
  have full : rankPolynomial (fun s : Finset (Fin p) => leftSelectionState s = true) = X^p := by
    rw [rankPolynomial_congr _ (fun s : Finset (Fin p) => s = univ)
      (by simp [leftSelectionState]), rankPolynomial_full]
  have nonempty (a c : Bool) (missing : ¬ (a = true ∧ c = true)) :
      (cyclicTotalBundlePolynomial 2 a c).eval 1 = 3 := by
    unfold cyclicTotalBundlePolynomial
    rw [rankPolynomial_congr _ (fun s : Finset (Fin 2) => s.Nonempty) (by simp [missing]),
      widthTwoBundlePolynomial]
    norm_num
  have all : (cyclicTotalBundlePolynomial 2 true true).eval 1 = 4 := by
    unfold cyclicTotalBundlePolynomial
    rw [rankPolynomial_congr _ (fun _ : Finset (Fin 2) => True) (by simp),
      rankPolynomial_all, Fintype.card_fin]
    norm_num
  cases a <;> cases c <;> simp [cyclicTotalMatrix, widthTwoCountMatrix, eval_mul, eval_pow, all,
    full, leftSelectionState_eval_false, nonempty]

theorem eval_rankPolynomial_cyclicClauses_two (n p q : ℕ) :
    (rankPolynomial (satisfiesClauses
      (cyclicNeighborhood (m:=n+1) (p:=p) (q:=q) (b:=2)))).eval 1 =
      Matrix.trace (widthTwoCountMatrix p q ^ (n+1)) := by
  rw [rankPolynomial_cyclicClauses]
  change (evalRingHom 1) (Matrix.trace (cyclicTotalMatrix p q 2 ^ (n+1))) = _
  rw [AddMonoidHom.map_trace, Matrix.map_pow]
  exact congrArg (fun M => Matrix.trace (M^(n+1))) (eval_cyclicTotalMatrix_two p q)

end DominationUnimodality
