module

public import DominationUnimodality.ProductMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional means and variances over uniform finite selections. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {Ω : Type*}

/-- Uniform mean of a real observable over a finite family. -/
noncomputable def countMean (s : Finset Ω) (f : Ω → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

/-- Uniform mean squared distance from any assigned center. -/
noncomputable def countSecondMoment (s : Finset Ω) (f : Ω → ℝ) (center : ℝ) : ℝ :=
  countMean s (fun x => (f x - center)^2)

/-- Express a uniform mean using the finite type of members of the family. -/
theorem countMean_subtype (s : Finset Ω) (f : Ω → ℝ) :
    countMean s f = countMean (univ : Finset s) (fun x => f x.1) := by
  unfold countMean
  rw [card_univ, Fintype.card_coe, ← sum_attach]
  rfl

/-- A bijection preserves the means of uniform finite selections. -/
theorem countMean_equiv {Ξ : Type*} [Fintype Ω] [Fintype Ξ] (e : Ω ≃ Ξ) (f : Ξ → ℝ) :
    countMean univ (f ∘ e) = countMean univ f := by
  unfold countMean
  rw [card_univ, card_univ, Fintype.card_congr e]
  exact congrArg (fun x : ℝ => x / Fintype.card Ξ) (Fintype.sum_equiv e (f ∘ e) f (fun _ => rfl))

/-- An injective relabeling preserves the mean and all centered moments. -/
theorem countMean_map {Ξ : Type*} (s : Finset Ω) (e : Ω ↪ Ξ) (f : Ξ → ℝ) :
    countMean (s.map e) f = countMean s (f ∘ e) := by
  rw [countMean, countMean, card_map, sum_map]
  rfl

theorem countSecondMoment_map {Ξ : Type*} (s : Finset Ω) (e : Ω ↪ Ξ) (f : Ξ → ℝ) (μ : ℝ) :
    countSecondMoment (s.map e) f μ = countSecondMoment s (f ∘ e) μ :=
  countMean_map s e (fun x => (f x - μ)^2)

/-- The mean minimizes the second moment about any given center. -/
theorem countSecondMoment_shift (s : Finset Ω) (f : Ω → ℝ) (center : ℝ)
    (nonempty : s.Nonempty) :
    countSecondMoment s f center =
      countSecondMoment s f (countMean s f) + (countMean s f - center)^2 := by
  let μ := countMean s f
  have c0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr nonempty).ne'
  have eq : ∑ x ∈ s, f x = (s.card : ℝ) * μ := by
    dsimp only [μ, countMean]
    field_simp
  have zero : ∑ x ∈ s, (f x - μ) = 0 := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, eq, sub_self]
  change countSecondMoment s f center = countSecondMoment s f μ + (μ - center)^2
  simp only [countSecondMoment, countMean]
  have sum :
      ∑ x ∈ s, (f x - center)^2 =
        (∑ x ∈ s, (f x - μ)^2) + (2 * (μ-center)) * ∑ x ∈ s, (f x - μ) +
          (s.card : ℝ)*(μ-center)^2 := by
    have rest : (s.card : ℝ)*(μ-center)^2 = ∑ _x ∈ s, (μ-center)^2 := by simp
    rw [rest, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [sum, zero, mul_zero, add_zero, add_div, mul_div_cancel_left₀ _ c0]

/-- Restricting to a subfamily increases the variance by at most the
reciprocal of the relative size of the subfamily. -/
theorem countVariance_condition_le {s u : Finset Ω} (sub : u ⊆ s) (nonempty : u.Nonempty)
    (f : Ω → ℝ) (center : ℝ) :
    countSecondMoment u f (countMean u f) ≤
      (s.card : ℝ) / u.card * countSecondMoment s f center := by
  have u0 : (0 : ℝ) < u.card := by exact_mod_cast card_pos.mpr nonempty
  have s0 : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ((card_pos.mpr nonempty).trans_le (card_le_card sub)))
  have shift := countSecondMoment_shift u f center nonempty
  calc
    _ ≤ countSecondMoment u f center := by linarith only [shift, sq_nonneg (countMean u f - center)]
    _ ≤ (∑ x ∈ s, (f x - center)^2) / u.card := by
      unfold countSecondMoment countMean
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => sq_nonneg _)) u0.le
    _ = _ := by unfold countSecondMoment countMean; field_simp

/-- The unconditional mean is the mixture of its means on a family and
its complement. -/
theorem countMean_mixture {s u : Finset Ω} [DecidableEq Ω] (sub : u ⊆ s) (sNonempty : s.Nonempty)
    (uNonempty : u.Nonempty) (otherNonempty : (s\u).Nonempty) (f : Ω → ℝ) :
    (u.card : ℝ) / s.card * countMean u f + (1-(u.card : ℝ)/s.card) * countMean (s\u) f =
      countMean s f := by
  have s0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr sNonempty).ne'
  have u0 : (u.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr uNonempty).ne'
  have o0 : (((s\u).card : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr otherNonempty).ne'
  have part : (1 : ℝ) - (u.card : ℝ)/s.card = (((s\u).card : ℕ) : ℝ) / s.card := by
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), sub_div, div_self s0]
  rw [part]
  unfold countMean
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (s.card : ℝ) (u.card : ℝ),
    mul_comm (s.card : ℝ) (((s\u).card : ℕ) : ℝ),
    mul_div_mul_left _ _ u0, mul_div_mul_left _ _ o0, ← add_div,
    add_comm, sum_sdiff sub]

section UniformProducts

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {C : I → Type*} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]

/-- The variance of an independent sum of uniform finite selections is the
sum of the variances of the individual selections. The center is the sum
of the individual means. -/
theorem countSecondMoment_uniform_product (f : ∀ i, C i → ℝ) :
    let μ (i : I) := countMean univ (f i)
    countSecondMoment univ (fun s : (∀ i, C i) => ∑ i, f i (s i)) (∑ i, μ i) =
      ∑ i, countSecondMoment univ (f i) (μ i) := by
  let μ (i : I) := countMean univ (f i)
  let w (i : I) (_ : C i) : ℝ := (Fintype.card (C i) : ℝ)⁻¹
  let centered (i : I) (x : C i) := f i x - μ i
  have card0 (i : I) : (Fintype.card (C i) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (C i)).ne'
  have normalized (i : I) : ∑ x : C i, w i x = 1 := by
    simp [w, card0]
  have mean_zero (i : I) : ∑ x : C i, w i x * centered i x = 0 := by
    simp only [w, centered, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
    dsimp only [μ, countMean]
    rw [card_univ]
    field_simp
    ring
  have each (i : I) : countSecondMoment univ (f i) (μ i) =
      ∑ x : C i, w i x * (centered i x)^2 := by
    simp only [countSecondMoment, countMean, card_univ]
    rw [sum_div]
    exact sum_congr rfl (fun x _ => by simp only [div_eq_mul_inv, w, centered, mul_comm])
  have weight (s : ∀ i, C i) :
      productWeight w s = (Fintype.card (∀ i, C i) : ℝ)⁻¹ := by
    simp [productWeight, w, Fintype.card_pi, Nat.cast_prod]
  have sum (s : ∀ i, C i) : (∑ i, f i (s i)) - ∑ i, μ i = ∑ i, centered i (s i) := by
    rw [← sum_sub_distrib]
  change countSecondMoment univ (fun s : (∀ i, C i) => ∑ i, f i (s i)) (∑ i, μ i) = _
  calc
    _ = ∑ s : (∀ i, C i), productWeight w s * (∑ i, centered i (s i))^2 := by
      simp only [countSecondMoment, countMean, card_univ]
      rw [sum_div]
      apply sum_congr rfl
      intro s _
      rw [sum, weight, div_eq_mul_inv, mul_comm]
    _ = ∑ i, ∑ x : C i, w i x * (centered i x)^2 :=
      productWeight_centered_sum_sq w centered normalized mean_zero
    _ = _ := sum_congr rfl (fun i _ => (each i).symm)

/-- The mean of the sum of uniform finite selections is the sum of their means. -/
theorem countMean_uniform_product (f : ∀ i, C i → ℝ) :
    countMean univ (fun s : (∀ i, C i) => ∑ i, f i (s i)) =
      ∑ i, countMean univ (f i) := by
  let w (i : I) (_ : C i) : ℝ := (Fintype.card (C i) : ℝ)⁻¹
  have card0 (i : I) : (Fintype.card (C i) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (C i)).ne'
  have normalized (i : I) : ∑ x : C i, w i x = 1 := by simp [w, card0]
  have weight (s : ∀ i, C i) :
      productWeight w s = (Fintype.card (∀ i, C i) : ℝ)⁻¹ := by
    simp [productWeight, w, Fintype.card_pi, Nat.cast_prod]
  calc
    _ = ∑ s : (∀ i, C i), productWeight w s * ∑ i, f i (s i) := by
      unfold countMean
      rw [card_univ, sum_div]
      apply sum_congr rfl
      intro s _
      rw [weight, div_eq_mul_inv, mul_comm]
    _ = ∑ i, ∑ s : (∀ i, C i), productWeight w s * f i (s i) := by
      simp_rw [mul_sum]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [productWeight_single_mean w normalized i]
      unfold countMean
      rw [card_univ, sum_div]
      exact sum_congr rfl (fun x _ => by simp only [w, div_eq_mul_inv, mul_comm])

end UniformProducts

section RestrictedProducts

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {C : I → Type*}

/-- View independent restrictions as the product of the individual finite families. -/
def restrictedProductsEquiv (choices : ∀ i, Finset (C i)) :
    ↥(Fintype.piFinset choices) ≃ (∀ i, ↥(choices i)) where
  toFun x i := ⟨x.1 i, (Fintype.mem_piFinset.mp x.2) i⟩
  invFun x := ⟨fun i => (x i).1, Fintype.mem_piFinset.mpr (fun i => (x i).2)⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := funext fun _ => Subtype.ext rfl

theorem countMean_restricted_product (choices : ∀ i, Finset (C i))
    (present : ∀ i, (choices i).Nonempty) (f : ∀ i, C i → ℝ) :
    countMean (Fintype.piFinset choices) (fun x => ∑ i, f i (x i)) = ∑ i, countMean (choices i) (f i) := by
  classical
  let _ (i : I) : Nonempty ↥(choices i) :=
    let ⟨u, hu⟩ := present i
    ⟨⟨u, hu⟩⟩
  rw [countMean_subtype]
  change countMean univ ((fun x : ∀ i, ↥(choices i) => ∑ i, f i (x i).1) ∘
    restrictedProductsEquiv choices) = _
  rw [countMean_equiv, countMean_uniform_product (I:=I) (C:=fun i => ↥(choices i))
    (fun i x => f i x.1)]
  exact sum_congr rfl fun i _ => (countMean_subtype (choices i) (f i)).symm

theorem countSecondMoment_restricted_product (choices : ∀ i, Finset (C i))
    (present : ∀ i, (choices i).Nonempty) (f : ∀ i, C i → ℝ) :
    countSecondMoment (Fintype.piFinset choices) (fun x => ∑ i, f i (x i)) (∑ i, countMean (choices i) (f i)) =
      ∑ i, countSecondMoment (choices i) (f i) (countMean (choices i) (f i)) := by
  classical
  let _ (i : I) : Nonempty ↥(choices i) :=
    let ⟨u, hu⟩ := present i
    ⟨⟨u, hu⟩⟩
  let μ := ∑ i, countMean (choices i) (f i)
  change countSecondMoment (Fintype.piFinset choices) (fun x => ∑ i, f i (x i)) μ = _
  rw [countSecondMoment, countMean_subtype]
  change countMean univ ((fun x : ∀ i, ↥(choices i) => ((∑ i, f i (x i).1) - μ)^2) ∘
    restrictedProductsEquiv choices) = _
  rw [countMean_equiv]
  change countSecondMoment univ (fun x : ∀ i, ↥(choices i) => ∑ i, f i (x i).1) μ = _
  have eq : μ = ∑ i, countMean univ (fun x : ↥(choices i) => f i x.1) :=
    sum_congr rfl fun i _ => countMean_subtype _ _
  rw [eq, countSecondMoment_uniform_product (I:=I) (C:=fun i => ↥(choices i)) (fun i x => f i x.1)]
  apply sum_congr rfl
  intro i _
  rw [countSecondMoment, countSecondMoment,
    countMean_subtype (choices i) (f i), countMean_subtype (choices i)]

end RestrictedProducts

end DominationUnimodality
