module

public import DominationUnimodality.LowerWindows
public import DominationUnimodality.ConditionalCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Weighted outer-window mass, constant-fiber transport, and one-coordinate
factorization over product spaces. -/

@[expose] public section

open Finset

namespace DominationUnimodality

section WeightedWindow

variable {Ω : Type*} [Fintype Ω]

/-- The weighted analogue of `lowerWindow_mass_of_conditional`: a weighted
second-moment bound and a weighted perturbation bound put at least seven
eighths of the weight in the outer window. -/
theorem weighted_lowerWindow_mass (W : Ω → ℝ) (size : Ω → ℕ) (coupled : Ω → ℝ)
    (mean center gap : ℝ) (W0 : ∀ x, 0 ≤ W x) (large : 64 ≤ gap)
    (drift : |mean - center| ≤ gap / 32)
    (moment : ∑ x, W x * (coupled x - mean)^2 ≤ (gap / 32)^2 * (∑ x, W x) / 16)
    (change : ∑ x ∈ univ.filter (fun x => gap / 32 < |(size x : ℝ) - coupled x|), W x ≤
      (∑ x, W x) / 16) :
    7 * (∑ x, W x) ≤ 8 * ∑ x, W x * (if size x ∈ lowerWindow center gap then 1 else 0) := by
  classical
  set T : ℝ := ∑ x, W x with hT
  set win : ℝ := ∑ x, W x * (if size x ∈ lowerWindow center gap then 1 else 0) with hwin
  have far := weighted_mass_far_le W coupled W0 mean (gap / 32) (by linarith)
  have farBound : ∑ x ∈ univ.filter (fun x => gap / 32 ≤ |coupled x - mean|), W x ≤ T / 16 := by
    refine far.trans ?_
    have hpos : (0:ℝ) < (gap / 32)^2 := by positivity
    refine (div_le_iff₀ hpos).mpr ?_
    have hm := moment
    rw [hT] at hm ⊢
    calc
      _ ≤ (gap / 32)^2 * (∑ x, W x) / 16 := hm
      _ = (T / 16) * (gap / 32)^2 := by rw [hT]; ring
  have pointwise (x : Ω) :
      (if size x ∈ lowerWindow center gap then (0:ℝ) else W x) ≤
        (if gap / 32 ≤ |coupled x - mean| then W x else 0) +
          (if gap / 32 < |(size x : ℝ) - coupled x| then W x else 0) := by
    by_cases hwinx : size x ∈ lowerWindow center gap
    · rw [ite_eq_left hwinx]
      have : (0:ℝ) ≤ (if gap / 32 ≤ |coupled x - mean| then W x else 0) +
          (if gap / 32 < |(size x : ℝ) - coupled x| then W x else 0) := by
        apply add_nonneg <;> split <;> simp [W0 x]
      exact this
    · rw [ite_eq_right hwinx]
      by_cases hfar : gap / 32 ≤ |coupled x - mean|
      · rw [ite_eq_left hfar]
        exact le_add_of_nonneg_right (by split <;> simp [W0 x])
      · by_cases hmoved : gap / 32 < |(size x : ℝ) - coupled x|
        · rw [ite_eq_right hfar, ite_eq_left hmoved]
          simp
        · exfalso
          apply hwinx
          have hf : |coupled x - mean| < gap / 32 := lt_of_not_ge hfar
          have hc : |(size x : ℝ) - coupled x| ≤ gap / 32 := le_of_not_gt hmoved
          obtain ⟨hfl, hfr⟩ := abs_lt.mp hf
          obtain ⟨hcl, hcr⟩ := abs_le.mp hc
          obtain ⟨hdl, hdr⟩ := abs_le.mp drift
          exact mem_lowerWindow_of_abs_le large (abs_le.mpr ⟨by linarith, by linarith⟩)
  have sumPoint := sum_le_sum (s := (univ : Finset Ω)) (fun x _ => pointwise x)
  rw [sum_add_distrib] at sumPoint
  have outSum : ∑ x, (if size x ∈ lowerWindow center gap then (0:ℝ) else W x) = T - win := by
    have part : (∑ x ∈ univ.filter (fun x => size x ∈ lowerWindow center gap), W x) +
        (∑ x ∈ univ.filter (fun x => size x ∉ lowerWindow center gap), W x) = T := by
      rw [sum_filter_add_sum_filter_not, ← hT]
    have h1 : (∑ x ∈ univ.filter (fun x => size x ∈ lowerWindow center gap), W x) = win := by
      rw [hwin, sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : size x ∈ lowerWindow center gap <;> simp [hx]
    have h2 : (∑ x ∈ univ.filter (fun x => size x ∉ lowerWindow center gap), W x) =
        ∑ x, (if size x ∈ lowerWindow center gap then (0:ℝ) else W x) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : size x ∈ lowerWindow center gap <;> simp [hx]
    linarith only [part, h1, h2]
  have farSum : ∑ x, (if gap / 32 ≤ |coupled x - mean| then W x else (0:ℝ)) =
      ∑ x ∈ univ.filter (fun x => gap / 32 ≤ |coupled x - mean|), W x := by
    rw [sum_filter]
  have movedSum : ∑ x, (if gap / 32 < |(size x : ℝ) - coupled x| then W x else (0:ℝ)) =
      ∑ x ∈ univ.filter (fun x => gap / 32 < |(size x : ℝ) - coupled x|), W x := by
    rw [sum_filter]
  rw [outSum, farSum, movedSum] at sumPoint
  have hOut : T - win ≤ T / 16 + T / 16 := sumPoint.trans (add_le_add farBound change)
  linarith only [hOut]

end WeightedWindow

section FiberTransport

variable {α β : Type*} [DecidableEq β]

/-- A map with constant fiber size multiplies every pullback sum by that size. -/
theorem sum_fiber_const (s : Finset α) (t : Finset β) (F : α → β) (K : ℕ)
    (maps : ∀ x ∈ s, F x ∈ t)
    (fiber : ∀ y ∈ t, (s.filter (fun x => F x = y)).card = K) (g : β → ℝ) :
    ∑ x ∈ s, g (F x) = (K : ℝ) * ∑ y ∈ t, g y := by
  classical
  rw [← sum_fiberwise_of_maps_to maps (fun x => g (F x))]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y hy
  have inner : ∑ x ∈ s.filter (fun x => F x = y), g (F x) =
      ∑ _x ∈ s.filter (fun x => F x = y), g y := by
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  rw [inner, sum_const, nsmul_eq_mul, fiber y hy]

theorem card_eq_mul_of_fiber_const (s : Finset α) (t : Finset β) (F : α → β) (K : ℕ)
    (maps : ∀ x ∈ s, F x ∈ t)
    (fiber : ∀ y ∈ t, (s.filter (fun x => F x = y)).card = K) :
    s.card = K * t.card := by
  have h := sum_fiber_const s t F K maps fiber (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have h2 : ((s.card : ℝ)) = ((K * t.card : ℕ) : ℝ) := by
    push_cast
    linarith only [h]
  exact_mod_cast h2

theorem countMean_map_constFiber (s : Finset α) (t : Finset β) (F : α → β) (K : ℕ)
    (hK : 0 < K) (maps : ∀ x ∈ s, F x ∈ t)
    (fiber : ∀ y ∈ t, (s.filter (fun x => F x = y)).card = K) (g : β → ℝ) :
    countMean s (g ∘ F) = countMean t g := by
  unfold countMean
  simp only [Function.comp_apply]
  rw [sum_fiber_const s t F K maps fiber g, card_eq_mul_of_fiber_const s t F K maps fiber]
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast hK.ne' : ((K:ℝ)) ≠ 0)]

theorem countSecondMoment_map_constFiber (s : Finset α) (t : Finset β) (F : α → β) (K : ℕ)
    (hK : 0 < K) (maps : ∀ x ∈ s, F x ∈ t)
    (fiber : ∀ y ∈ t, (s.filter (fun x => F x = y)).card = K) (g : β → ℝ) (μ : ℝ) :
    countSecondMoment s (g ∘ F) μ = countSecondMoment t g μ := by
  unfold countSecondMoment
  have eq : (fun x => ((g ∘ F) x - μ)^2) = (fun y => (g y - μ)^2) ∘ F := rfl
  rw [eq]
  exact countMean_map_constFiber s t F K hK maps fiber _

end FiberTransport

section PiFactor

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

omit [Fintype I] [(i : I) → Fintype (A i)] [(i : I) → DecidableEq (A i)] in
theorem piSplitAt_symm_eq_update (j : I) (b a : A j) (z : ∀ i : {i // i ≠ j}, A i) :
    (Equiv.piSplitAt j A).symm (a, z) =
      Function.update ((Equiv.piSplitAt j A).symm (b, z)) j a := by
  funext i
  by_cases eq : i = j
  · subst i; simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, eq]

omit [(i : I) → DecidableEq (A i)] in
/-- If the conditional sum at one coordinate vanishes for every fixing of
the other coordinates, then the product with any observable of a different
coordinate also vanishes. -/
theorem pi_weighted_cross_eq_zero (wp : (∀ i, A i) → ℝ) (j k : I) (hjk : k ≠ j)
    [Nonempty (A j)] (ξj : A j → ℝ) (ξk : A k → ℝ)
    (vanish : ∀ x : (∀ i, A i), ∑ a : A j, wp (Function.update x j a) * ξj a = 0) :
    ∑ x : (∀ i, A i), wp x * ξk (x k) * ξj (x j) = 0 := by
  classical
  let e := Equiv.piSplitAt j A
  let base : A j := Classical.choice ‹Nonempty (A j)›
  have step := Fintype.sum_equiv e (fun x => wp x * ξk (x k) * ξj (x j))
    (fun az => wp (e.symm az) * ξk (az.2 ⟨k, hjk⟩) * ξj az.1) (by
      intro x
      have h1 : (e x).1 = x j := rfl
      have h2 : (e x).2 ⟨k, hjk⟩ = x k := rfl
      rw [e.symm_apply_apply, h1, h2])
  rw [step, Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro z _
  have inner : ∑ a : A j, wp (e.symm (a, z)) * ξj a = 0 := by
    have h := vanish (e.symm (base, z))
    have hupd : ∀ a : A j, Function.update (e.symm (base, z)) j a = e.symm (a, z) :=
      fun a => (piSplitAt_symm_eq_update j base a z).symm
    simp_rw [hupd] at h
    exact h
  calc
    _ = ∑ a : A j, ξk (z ⟨k, hjk⟩) * (wp (e.symm (a, z)) * ξj a) := by
      apply sum_congr rfl
      intro a _
      ring
    _ = ξk (z ⟨k, hjk⟩) * ∑ a : A j, wp (e.symm (a, z)) * ξj a := by
      rw [Finset.mul_sum]
    _ = 0 := by rw [inner, mul_zero]

/-- Group a weighted sum by the value at one coordinate. -/
theorem pi_fiber_weight_eq (wp : (∀ i, A i) → ℝ) (j : I) (F : A j → ℝ) :
    ∑ x : (∀ i, A i), wp x * F (x j) =
      ∑ a : A j, F a * (∑ x ∈ univ.filter (fun x => x j = a), wp x) := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (∀ i, A i))) (t := univ)
    (g := fun x => x j) (fun x _ => mem_univ _) (fun x => wp x * F (x j))]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2, mul_comm]

/-- The fiber weight at one coordinate as a sum over the remaining coordinates. -/
theorem pi_fiber_weight_eq_rest (wp : (∀ i, A i) → ℝ) (j : I) (a : A j) :
    (∑ x ∈ univ.filter (fun x => x j = a), wp x) =
      ∑ z : (∀ i : {i // i ≠ j}, A i), wp ((Equiv.piSplitAt j A).symm (a, z)) := by
  classical
  let e := Equiv.piSplitAt j A
  have hcoord (az : A j × (∀ i : {i // i ≠ j}, A i)) : (e.symm az) j = az.1 := by
    simp [e, Equiv.piSplitAt]
  calc
    _ = ∑ x : (∀ i, A i), (if x j = a then wp x else 0) := by rw [sum_filter]
    _ = ∑ az : A j × (∀ i : {i // i ≠ j}, A i),
          (if (e.symm az) j = a then wp (e.symm az) else 0) := by
      refine Fintype.sum_equiv e (fun x => if x j = a then wp x else 0)
        (fun az => if (e.symm az) j = a then wp (e.symm az) else 0) ?_
      intro x
      simp only [Equiv.symm_apply_apply]
    _ = ∑ z : (∀ i : {i // i ≠ j}, A i), wp (e.symm (a, z)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [hcoord]
      rw [Finset.sum_comm (s := (univ : Finset (A j)))
        (t := (univ : Finset (∀ i : {i // i ≠ j}, A i)))]
      apply sum_congr rfl
      intro z _
      rw [Finset.sum_ite_eq' univ a (fun a' => wp (e.symm (a', z)))]
      simp

end PiFactor

end DominationUnimodality
