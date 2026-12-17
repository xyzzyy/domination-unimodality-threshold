module

public import DominationUnimodality.Harris
public import DominationUnimodality.Thinning
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Ring

/-! The composition and derivative identities for independent thinning. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {α : Type*} [DecidableEq α]

private theorem sum_retained_and_deleted {M : Type*} [AddCommMonoid M]
    (ground : Finset α) (f : Finset α → Finset α → M) :
    ∑ s ∈ ground.powerset, ∑ d ∈ s.powerset, f (s \ d) d =
      ∑ t ∈ ground.powerset, ∑ d ∈ (ground \ t).powerset, f t d := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun sd => ⟨sd.1 \ sd.2, sd.2⟩) (fun td => ⟨td.1 ∪ td.2, td.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨s, d⟩ member
    obtain ⟨hs, hd⟩ := mem_sigma.mp member
    have hs' := mem_powerset.mp hs
    have hd' := mem_powerset.mp hd
    refine mem_sigma.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hs'), mem_powerset.mpr ?_⟩
    intro x hx
    exact mem_sdiff.mpr ⟨hs' (hd' hx), fun h => (mem_sdiff.mp h).2 hx⟩
  · rintro ⟨t, d⟩ member
    obtain ⟨ht, hd⟩ := mem_sigma.mp member
    have ht' := mem_powerset.mp ht
    have hd' := mem_powerset.mp hd
    exact mem_sigma.mpr ⟨mem_powerset.mpr (union_subset ht' (hd'.trans sdiff_subset)),
      mem_powerset.mpr subset_union_right⟩
  · rintro ⟨s, d⟩ member
    have hd := mem_powerset.mp (mem_sigma.mp member).2
    simp [sdiff_union_of_subset hd]
  · rintro ⟨t, d⟩ member
    have hd := mem_powerset.mp (mem_sigma.mp member).2
    have disjoint : Disjoint t d :=
      disjoint_left.mpr (fun _ ht hm => (mem_sdiff.mp (hd hm)).2 ht)
    simp [union_sdiff_cancel_right disjoint]

variable [Fintype α]

private theorem thinned_weight (p : ℝ) {s d : Finset α} (hd : d ⊆ s) :
    C (bernoulliWeight p s) * (X ^ d.card * (1 - X) ^ (s.card - d.card)) =
      (C p * (1 - X)) ^ (s \ d).card *
        ((C p * X) ^ d.card * C (1 - p) ^ ((univ \ (s \ d)).card - d.card)) := by
  have partition := card_sdiff_add_card_eq_card hd
  have complement :
      (univ \ (s \ d) : Finset α).card - d.card = Fintype.card α - s.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.sub_sub, partition]
  have selectedFactor : C p ^ s.card = C p ^ (s \ d).card * C p ^ d.card := by
    rw [← partition, pow_add]
  simp only [bernoulliWeight, map_mul, map_pow, complement, mul_pow, selectedFactor]
  rw [← card_sdiff_of_subset hd]
  ring

/-- The probability of validity, as a polynomial in the sampling rate. -/
noncomputable def selectionPolynomial (Valid : Finset α → Prop) [DecidablePred Valid] :
    Polynomial ℝ :=
  ∑ s ∈ univ with Valid s, X ^ s.card * (1 - X) ^ (Fintype.card α - s.card)

omit [DecidableEq α] in
theorem selectionPolynomial_eval (Valid : Finset α → Prop) [DecidablePred Valid] (p : ℝ) :
    (selectionPolynomial Valid).eval p = bernoulliMass p Valid := by
  rw [selectionPolynomial, Polynomial.eval_finsetSum, bernoulliMass, ← sum_filter]
  simp [bernoulliWeight]

/-- First sample at rate `p`, then delete each selected element at rate `X`. -/
noncomputable def sampledThinningPolynomial (Valid : Finset α → Prop) [DecidablePred Valid]
    (p : ℝ) : Polynomial ℝ :=
  ∑ s : Finset α, C (bernoulliWeight p s) * thinningPolynomial Valid s

/-- Independent thinning gives the same validity probability polynomial
as sampling directly at rate `p * (1 - X)`. -/
theorem sampledThinningPolynomial_eq_comp (Valid : Finset α → Prop) [DecidablePred Valid]
    (p : ℝ) :
    sampledThinningPolynomial Valid p = (selectionPolynomial Valid).comp (C p * (1 - X)) := by
  let keep : Polynomial ℝ := C p * (1 - X)
  let remove : Polynomial ℝ := C p * X
  let absent : Polynomial ℝ := C (1 - p)
  let joint (t d : Finset α) : Polynomial ℝ :=
    if Valid t then keep ^ t.card * (remove ^ d.card * absent ^ ((univ \ t).card - d.card))
    else 0
  have complement : remove + absent = 1 - keep := by
    dsimp only [remove, absent, keep]
    rw [map_sub, map_one]
    ring
  calc
    sampledThinningPolynomial Valid p =
        ∑ s ∈ (univ : Finset α).powerset, ∑ d ∈ s.powerset, joint (s \ d) d := by
      simp only [sampledThinningPolynomial, powerset_univ, thinningPolynomial_eq_sum_deletions,
        mul_sum, sum_filter]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro d hd
      by_cases h : Valid (s \ d)
      · simpa only [joint, ite_eq_left h] using thinned_weight p (mem_powerset.mp hd)
      · simp [joint, h]
    _ = ∑ t ∈ (univ : Finset α).powerset, ∑ d ∈ (univ \ t).powerset, joint t d :=
      sum_retained_and_deleted univ joint
    _ = (selectionPolynomial Valid).comp keep := by
      simp only [powerset_univ, selectionPolynomial, Polynomial.sum_comp, mul_comp, pow_comp,
        X_comp, sub_comp, one_comp]
      rw [sum_filter]
      apply sum_congr rfl
      intro t _
      by_cases h : Valid t
      · simp only [joint, ite_eq_left h, ← mul_sum]
        have choices : ∑ d ∈ (univ \ t).powerset,
            remove ^ d.card * absent ^ ((univ \ t).card - d.card) =
            (remove + absent) ^ (univ \ t).card := by
          have product := (Finset.prod_add (fun _ : α => remove) (fun _ : α => absent)
            (univ \ t)).symm
          simp only [prod_const] at product
          rw [← product]
          apply sum_congr rfl
          intro d hd
          rw [card_sdiff_of_subset (mem_powerset.mp hd)]
        rw [choices, complement, card_sdiff_of_subset (subset_univ t), card_univ]
      · simp [joint, h]

theorem sampledThinningPolynomial_coeff (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) (p : ℝ) (k : ℕ) :
    (sampledThinningPolynomial Valid p).coeff k =
      ∑ s ∈ univ with Valid s, bernoulliWeight p s * (thinningPolynomial Valid s).coeff k := by
  simp only [sampledThinningPolynomial, finsetSum_coeff, coeff_C_mul, sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases h : Valid s
  · simp [h]
  · simp [h, thinningPolynomial_of_invalid Valid upward h]

private theorem derivative_scaled_one_sub (p : ℝ) :
    (C p * (1 - X)).derivative = C (-p) := by
  simp [derivative_mul]

/-- The first derivative times the sampling rate equals the essential-element
count averaged with the unconditional weights of valid sets. -/
theorem selectionPolynomial_first_derivative (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) (p : ℝ) :
    p * (selectionPolynomial Valid).derivative.eval p =
      ∑ s ∈ univ with Valid s, bernoulliWeight p s * (essential Valid s).card := by
  have coefficient : (sampledThinningPolynomial Valid p).coeff 1 =
      (selectionPolynomial Valid).derivative.eval p * (-p) := by
    calc
      _ = (sampledThinningPolynomial Valid p).derivative.eval 0 := by
        rw [← coeff_zero_eq_eval_zero, coeff_derivative]
        simp
      _ = _ := by
        rw [sampledThinningPolynomial_eq_comp, derivative_comp, derivative_scaled_one_sub]
        simp [eval_comp, mul_comm]
  calc
    _ = -(sampledThinningPolynomial Valid p).coeff 1 := by rw [coefficient]; ring
    _ = _ := by
      rw [sampledThinningPolynomial_coeff Valid upward, ← sum_neg_distrib]
      apply sum_congr rfl
      intro s hs
      rw [thinning_coeff_one Valid (mem_filter.mp hs).2]
      ring

/-- The second derivative times the squared sampling rate is the weighted sum
of the ordered essential pairs minus twice the obstructing pairs. -/
theorem selectionPolynomial_second_derivative (Valid : Finset α → Prop) [DecidablePred Valid]
    (upward : Monotone Valid) (p : ℝ) :
    p ^ 2 * (selectionPolynomial Valid).derivative.derivative.eval p =
      ∑ s ∈ univ with Valid s, bernoulliWeight p s *
        (((essential Valid s).card : ℝ) * ((essential Valid s).card - (1 : ℝ)) -
          2 * (obstructingPairs Valid s).card) := by
  have coefficient : 2 * (sampledThinningPolynomial Valid p).coeff 2 =
      p ^ 2 * (selectionPolynomial Valid).derivative.derivative.eval p := by
    calc
      _ = (sampledThinningPolynomial Valid p).derivative.derivative.eval 0 := by
        rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative]
        norm_num
        ring
      _ = _ := by
        rw [sampledThinningPolynomial_eq_comp, derivative_comp, derivative_scaled_one_sub,
          derivative_mul, derivative_comp, derivative_scaled_one_sub]
        simp [eval_comp]
        ring
  rw [← coefficient, sampledThinningPolynomial_coeff Valid upward, mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [thinning_coeff_two Valid upward (mem_filter.mp hs).2, Nat.cast_choose_two]
  ring

end DominationUnimodality
