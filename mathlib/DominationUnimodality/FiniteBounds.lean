module

public import DominationUnimodality.GraphPolynomials
public import DominationUnimodality.Valley
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Basic

/-! Integer coefficient bounds for the pure families and mixed statuses. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- The two pure families and the residual count the valid sets, with the
intersection counted twice. The identity holds separately at each rank. -/
theorem rankPolynomial_pure_partition (P A B : Finset α → Prop)
    [DecidablePred P] [DecidablePred A] [DecidablePred B]
    (hA : ∀ s, A s → P s) (hB : ∀ s, B s → P s) :
    rankPolynomial P + rankPolynomial (fun s => A s ∧ B s) =
      rankPolynomial A + rankPolynomial B + rankPolynomial (fun s => P s ∧ ¬ A s ∧ ¬ B s) := by
  simp only [rankPolynomial, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases ha : A s
  · have hp := hA s ha
    by_cases hb : B s <;> simp [ha, hb, hp]
  · by_cases hb : B s
    · simp [ha, hb, hB s hb]
    · by_cases hp : P s <;> simp [ha, hb, hp]

/-- Free fair choices limit the contribution of any specified rank. -/
theorem coeff_mul_binomial_le (p : ℕ[X]) (free k : ℕ) :
    (p * (1+X)^free).coeff k ≤ p.eval 1 * free.choose (free/2) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_one_add_X_pow]
  calc
    _ ≤ ∑ i ∈ range (k+1), p.coeff i * free.choose (free/2) :=
      sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.choose_le_middle _ _)
    _ ≤ _ := by
      rw [← sum_mul, eval_eq_sum_range' (n := max k p.natDegree + 1) (by omega)]
      simp only [one_pow, mul_one]
      exact Nat.mul_le_mul_right _ (sum_le_sum_of_subset_of_nonneg
        (range_subset_range.mpr (by omega)) (fun _ _ _ => Nat.zero_le _))

/-- For two pure families of a cyclic witness, the intersection and the
residual need only total-mass bounds. The pure coefficients are evaluated
at the three certificate ranks. -/
theorem strictValley_of_pure_binomial_bounds
    (p A B overlap residual : ℕ[X]) (free : ℕ)
    (partition : p + overlap = A + B + residual) {i j k : ℕ}
    (orders : i < j ∧ j < k)
    (left : (A * (1+X)^free).coeff j + (B * (1+X)^free).coeff j +
        (overlap.eval 1 + residual.eval 1) * free.choose (free/2) <
      (A * (1+X)^free).coeff i + (B * (1+X)^free).coeff i)
    (right : (A * (1+X)^free).coeff j + (B * (1+X)^free).coeff j +
        (overlap.eval 1 + residual.eval 1) * free.choose (free/2) <
      (A * (1+X)^free).coeff k + (B * (1+X)^free).coeff k) :
    i < j ∧ j < k ∧ (p * (1+X)^free).coeff j <
      min ((p * (1+X)^free).coeff i) ((p * (1+X)^free).coeff k) := by
  have compare (u : ℕ) := congrArg (fun q : ℕ[X] => (q * (1+X)^free).coeff u) partition
  simp only [add_mul, coeff_add] at compare
  have middle := coeff_mul_binomial_le residual free j
  have first := coeff_mul_binomial_le overlap free i
  have last := coeff_mul_binomial_le overlap free k
  rw [Nat.add_mul] at left right
  refine ⟨orders.1, orders.2, lt_min ?_ ?_⟩
  · have hi := compare i
    have hj := compare j
    omega
  · have hj := compare j
    have hk := compare k
    omega

end DominationUnimodality
