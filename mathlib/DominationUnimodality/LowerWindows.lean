module

public import DominationUnimodality.WindowValley
public import DominationUnimodality.ProductMoments
public import DominationUnimodality.GraphPolynomials
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite conditional phase estimates give three ordered windows and a strict valley. -/

@[expose] public section

open Finset

namespace DominationUnimodality

/-- Start at the rounded lower endpoint and use a width independent of the center. -/
noncomputable def lowerWindow (center gap : ℝ) : Finset ℕ :=
  Ico ⌊center - gap / 8⌋₊ (⌊center - gap / 8⌋₊ + ⌊gap / 4⌋₊)

@[simp] theorem card_lowerWindow (center gap : ℝ) :
    (lowerWindow center gap).card = ⌊gap / 4⌋₊ := by
  simp [lowerWindow]

theorem mem_lowerWindow_of_abs_le {center gap : ℝ} {k : ℕ}
    (large : 64 ≤ gap) (near : |(k : ℝ) - center| ≤ 3 * (gap / 32)) :
    k ∈ lowerWindow center gap := by
  rw [lowerWindow, mem_Ico]
  obtain ⟨left, right⟩ := abs_le.mp near
  constructor
  · apply Nat.floor_le_of_le
    linarith
  · have h₁ := Nat.sub_one_lt_floor (center - gap / 8)
    have h₂ := Nat.sub_one_lt_floor (gap / 4)
    have h : (k : ℝ) < (⌊center - gap / 8⌋₊ : ℝ) + (⌊gap / 4⌋₊ : ℝ) := by
      linarith
    exact_mod_cast h

theorem lowerWindow_lt_of_gap {center next gap : ℝ} (center₀ : 0 ≤ center)
    (large : 64 ≤ gap) (shift : center + gap / 2 ≤ next)
    {i j : ℕ} (hi : i ∈ lowerWindow center gap) (hj : j ∈ lowerWindow next gap) : i < j := by
  rw [lowerWindow, mem_Ico] at hi hj
  have hwidth := Nat.floor_le (show 0 ≤ gap / 4 by linarith)
  have next_lower := Nat.sub_one_lt_floor (next - gap / 8)
  have order : (⌊center - gap / 8⌋₊ : ℝ) + (⌊gap / 4⌋₊ : ℝ) ≤
      (⌊next - gap / 8⌋₊ : ℝ) := by
    by_cases start : 0 ≤ center - gap / 8
    · have start_upper := Nat.floor_le start
      linarith
    · have zero : ⌊center - gap / 8⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [zero, Nat.cast_zero]
      linarith
  have orderNat : ⌊center - gap / 8⌋₊ + ⌊gap / 4⌋₊ ≤ ⌊next - gap / 8⌋₊ := by
    exact_mod_cast order
  exact hi.2.trans_le (orderNat.trans hj.1)

section Conditional

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

private theorem count_far_le_of_second_moment (s : Finset Ω) (f : Ω → ℝ)
    (mean : ℝ) {radius : ℝ} (positive : 0 < radius)
    (moment : ∑ x ∈ s, (f x - mean)^2 ≤ radius^2 * (s.card : ℝ) / 16) :
    16 * (s.filter fun x => radius ≤ |f x - mean|).card ≤ s.card := by
  let w (x : Ω) : ℝ := if x ∈ s then 1 else 0
  let outside := (univ : Finset Ω).filter fun x => radius ≤ |f x - mean|
  have count : (∑ x ∈ outside, w x) =
      ((s.filter fun x => radius ≤ |f x - mean|).card : ℝ) := by
    unfold w
    rw [← sum_filter]
    have eq : outside.filter (fun x => x ∈ s) =
        s.filter (fun x => radius ≤ |f x - mean|) := by
      ext x
      simp [outside, and_comm]
    rw [eq]
    simp
  have weighted : (∑ x, w x * (f x - mean)^2) = ∑ x ∈ s, (f x - mean)^2 := by
    simp_rw [w, ite_mul, one_mul, zero_mul, ← sum_filter]
    simp
  have cheb := weighted_mass_far_le w f (fun x => by dsimp [w]; positivity)
    mean radius positive
  change ∑ x ∈ outside, w x ≤ _ at cheb
  rw [count, weighted] at cheb
  have result : ((s.filter fun x => radius ≤ |f x - mean|).card : ℝ) ≤
      (s.card : ℝ) / 16 := by
    calc
      _ ≤ (radius^2 * (s.card : ℝ) / 16) / radius^2 :=
        cheb.trans (div_le_div_of_nonneg_right moment (sq_nonneg _))
      _ = _ := by field_simp
  have result' : 16 * ((s.filter fun x => radius ≤ |f x - mean|).card : ℝ) ≤ (s.card : ℝ) := by
    linarith
  exact_mod_cast result'

/-- The variance, the drift of the conditional mean, and the probability of
changing the measured size control the mass in one outer window. -/
theorem lowerWindow_mass_of_conditional (s : Finset Ω) (size : Ω → ℕ)
    (f : Ω → ℝ) (mean center gap : ℝ) (large : 64 ≤ gap)
    (drift : |mean - center| ≤ gap / 32)
    (moment : ∑ x ∈ s, (f x - mean)^2 ≤ (gap / 32)^2 * (s.card : ℝ) / 16)
    (change : 16 * (s.filter fun x => gap / 32 < |(size x : ℝ) - f x|).card ≤ s.card) :
    7 * s.card ≤ 8 * (s.filter fun x => size x ∈ lowerWindow center gap).card := by
  let outside := s.filter fun x => size x ∉ lowerWindow center gap
  let far := s.filter fun x => gap / 32 ≤ |f x - mean|
  let moved := s.filter fun x => gap / 32 < |(size x : ℝ) - f x|
  have cheb := count_far_le_of_second_moment s f mean (by linarith : 0 < gap / 32) moment
  have sub : outside ⊆ far ∪ moved := by
    intro x hx
    obtain ⟨hs, ho⟩ := mem_filter.mp hx
    by_contra hm
    obtain ⟨hf, hc⟩ : |f x - mean| < gap / 32 ∧ |(size x : ℝ) - f x| ≤ gap / 32 := by
      simpa [far, moved, hs, not_or] using hm
    apply ho (mem_lowerWindow_of_abs_le large _)
    obtain ⟨hfl, hfr⟩ := abs_lt.mp hf
    obtain ⟨hcl, hcr⟩ := abs_le.mp hc
    obtain ⟨hdl, hdr⟩ := abs_le.mp drift
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have compare := (card_le_card sub).trans (card_union_le far moved)
  have partition := card_filter_add_card_filter_not (s := s)
    (fun x => size x ∈ lowerWindow center gap)
  change 16 * moved.card ≤ s.card at change
  change 16 * far.card ≤ s.card at cheb
  change _ + outside.card = _ at partition
  omega

end Conditional

/-- If each phase occupies at least two fifths of all choices and seven
eighths of each phase is in its outer window, the rank counts have a valley. -/
theorem strictValley_of_phase_window_counts {Ω : Type*} (choices low high : Finset Ω)
    (present : choices.Nonempty) (size : Ω → ℕ) (μ ν : ℝ)
    (nonneg : 0 ≤ μ) (large : 64 ≤ ν - μ)
    (low_sub : low ⊆ choices) (high_sub : high ⊆ choices)
    (low_mass : 2 * choices.card ≤ 5 * low.card)
    (high_mass : 2 * choices.card ≤ 5 * high.card)
    (low_window : 7 * low.card ≤ 8 * (low.filter fun x => size x ∈ lowerWindow μ (ν-μ)).card)
    (high_window : 7 * high.card ≤ 8 * (high.filter fun x => size x ∈ lowerWindow ν (ν-μ)).card) :
    let a (k : ℕ) := (choices.filter fun s => size s = k).card
    ∃ i j k, i < j ∧ j < k ∧ a j < min (a i) (a k) := by
  let gap := ν - μ
  let mid := (μ + ν) / 2
  have card_pos' : (lowerWindow mid gap).Nonempty := by
    apply card_pos.mp
    rw [card_lowerWindow]
    apply Nat.le_floor
    dsimp only [gap]
    norm_num
    linarith
  have left_order : μ + gap / 2 ≤ mid := by dsimp [gap, mid]; linarith
  have right_order : mid + gap / 2 ≤ ν := by dsimp [gap, mid]; linarith
  have mid_pos : 0 ≤ mid := by dsimp [mid]; linarith
  have low_bound : 7 * choices.card ≤
      20 * (choices.filter fun x => size x ∈ lowerWindow μ gap).card := by
    have h := card_le_card (filter_subset_filter (fun x => size x ∈ lowerWindow μ gap) low_sub)
    dsimp only [gap] at h ⊢
    omega
  have high_bound : 7 * choices.card ≤
      20 * (choices.filter fun x => size x ∈ lowerWindow ν gap).card := by
    have h := card_le_card (filter_subset_filter (fun x => size x ∈ lowerWindow ν gap) high_sub)
    dsimp only [gap] at h ⊢
    omega
  exact strictValley_of_outer_window_counts choices present size
    (lowerWindow μ gap) (lowerWindow mid gap) (lowerWindow ν gap) card_pos'
    (by simp) (by simp)
    (fun _ hi _ hj => lowerWindow_lt_of_gap nonneg large left_order hi hj)
    (fun _ hj _ hk => lowerWindow_lt_of_gap mid_pos large right_order hj hk)
    low_bound high_bound

/-- Sum conditional window estimates over the statuses of a phase. -/
theorem phase_window_mass_of_statuses {Ω I : Type*} [DecidableEq I]
    (phase : Finset Ω) (status : Ω → I) (inside : Ω → Prop) [DecidablePred inside]
    (bound : ∀ i ∈ phase.image status,
      7 * (phase.filter fun s => status s = i).card ≤
        8 * (phase.filter fun s => status s = i ∧ inside s).card) :
    7 * phase.card ≤ 8 * (phase.filter inside).card := by
  classical
  let states := phase.image status
  have fibers : ∑ i ∈ states, (phase.filter fun s => status s = i).card = phase.card := by
    simpa using sum_fiberwise_of_maps_to (s := phase) (t := states) (g := status)
      (fun s hs => mem_image_of_mem status hs) (fun _ => (1 : ℕ))
  have window : ∑ i ∈ states, (phase.filter fun s => status s = i ∧ inside s).card =
      (phase.filter inside).card := by
    have sums := sum_fiberwise_of_maps_to (s := phase.filter inside) (t := states) (g := status)
      (fun s hs => mem_image_of_mem status (mem_filter.mp hs).1) (fun _ => (1 : ℕ))
    simpa [filter_filter, and_comm] using sums
  rw [← fibers, ← window, mul_sum, mul_sum]
  exact sum_le_sum bound

section

variable {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]

/-- Conditional moment and perturbation estimates within each status
imply the required mass in the phase window. -/
theorem phase_window_mass_of_conditional {gap : ℝ} (large : 64 ≤ gap)
    (phase : Finset Ω) (status : Ω → I) (size : Ω → ℕ) (coupled : Ω → ℝ)
    (mean : I → ℝ) (center : ℝ)
    (drift : ∀ i ∈ phase.image status, |mean i - center| ≤ gap/32)
    (moment : ∀ i ∈ phase.image status,
      ∑ x ∈ phase.filter (fun y => status y = i), (coupled x - mean i)^2 ≤
        (gap/32)^2 * ((phase.filter fun y => status y = i).card : ℝ)/16)
    (change : ∀ i ∈ phase.image status, 16 * ((phase.filter (fun y => status y = i)).filter
      (fun x => gap/32 < |(size x : ℝ) - coupled x|)).card ≤ (phase.filter fun y => status y = i).card) :
    7*phase.card ≤ 8*(phase.filter fun s => size s ∈ lowerWindow center gap).card := by
  apply phase_window_mass_of_statuses phase status
  intro i hi
  have estimate := lowerWindow_mass_of_conditional (phase.filter (fun x => status x = i))
    size coupled (mean i) center gap large (drift i hi) (moment i hi) (change i hi)
  simpa only [filter_filter] using estimate

end

/-- The three-window comparison for the actual ordinary or total domination
polynomial, once the two phases have the required counts. -/
theorem dominationPolynomial_valley_of_phase_counts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (closed : Bool) (low high : Finset (Finset V))
    (μ ν : ℝ) (nonneg : 0 ≤ μ) (large : 64 ≤ ν - μ)
    (lowValid : ∀ s ∈ low, hits (neighborhoodFamily G closed) s)
    (highValid : ∀ s ∈ high, hits (neighborhoodFamily G closed) s)
    (present : ∃ s, hits (neighborhoodFamily G closed) s)
    (low_mass : 2 * (univ.filter (hits (neighborhoodFamily G closed))).card ≤ 5 * low.card)
    (high_mass : 2 * (univ.filter (hits (neighborhoodFamily G closed))).card ≤ 5 * high.card)
    (low_window : 7 * low.card ≤ 8 * (low.filter fun s => s.card ∈ lowerWindow μ (ν-μ)).card)
    (high_window : 7 * high.card ≤ 8 * (high.filter fun s => s.card ∈ lowerWindow ν (ν-μ)).card) :
    ∃ i j k, i < j ∧ j < k ∧
      (dominationPolynomial G closed).coeff j <
        min ((dominationPolynomial G closed).coeff i) ((dominationPolynomial G closed).coeff k) := by
  let choices := univ.filter (hits (neighborhoodFamily G closed))
  obtain ⟨s, hs⟩ := present
  have valley := strictValley_of_phase_window_counts choices low high ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
    Finset.card μ ν nonneg large
    (fun r hr => mem_filter.mpr ⟨mem_univ _, lowValid r hr⟩)
    (fun r hr => mem_filter.mpr ⟨mem_univ _, highValid r hr⟩)
    low_mass high_mass low_window high_window
  have coeff (i : ℕ) : (dominationPolynomial G closed).coeff i =
      (choices.filter fun s => s.card = i).card := by
    rw [dominationPolynomial_coeff]
    unfold rankCount choices
    rw [filter_filter]
    congr 1
    ext s
    simp [rank, mem_powersetCard, and_comm]
  simp_rw [coeff]
  exact valley

end DominationUnimodality
