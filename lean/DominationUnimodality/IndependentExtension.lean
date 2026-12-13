module

public import DominationUnimodality.LowerWindows
public import DominationUnimodality.PairCounts
public import DominationUnimodality.GraphOperations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three-window certificates for a ranked family with independent added choices. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {V F I : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] [DecidableEq I]

omit [DecidableEq V] [DecidableEq F] in
theorem rankPolynomial_product_coeff_count (P : Finset V → Prop) (Q : Finset F → Prop)
    [DecidablePred P] [DecidablePred Q] (k : ℕ) :
    (rankPolynomial P * rankPolynomial Q).coeff k =
      (((univ.filter P) ×ˢ (univ.filter Q)).filter (fun x => x.1.card + x.2.card = k)).card := by
  rw [← rankPolynomial_sum_product, rankPolynomial_coeff, rankCount]
  rw [← card_map Finset.sumEquiv.toEquiv.toEmbedding]
  congr 1
  ext x
  rw [mem_map_equiv]
  simp [rank, mem_powersetCard, and_comm]

/-- Independent added choices keep a strict valley when their variance
fits the same squared-gap budget. -/
theorem strictValley_of_independent_extension (P : Finset V → Prop) (Q : Finset F → Prop)
    [DecidablePred P] [DecidablePred Q]
    (low high : Finset (Finset V)) (status : Finset V → I) (mean : I → ℝ) (lo hi : ℝ)
    (lo0 : 0 ≤ lo) (large : 64 ≤ hi-lo)
    (validPresent : (univ.filter P).Nonempty) (extraPresent : (univ.filter Q).Nonempty)
    (lowSub : low ⊆ univ.filter P) (highSub : high ⊆ univ.filter P)
    (lowMass : 2*(univ.filter P).card ≤ 5*low.card) (highMass : 2*(univ.filter P).card ≤ 5*high.card)
    (lowDrift : ∀ i ∈ low.image status, |mean i-lo| ≤ (hi-lo)/32)
    (highDrift : ∀ i ∈ high.image status, |mean i-hi| ≤ (hi-lo)/32)
    (correctMean : ∀ phase ∈ ({low, high} : Finset (Finset (Finset V))), ∀ i ∈ phase.image status,
      countMean (phase.filter (fun x => status x = i)) (fun x => (x.card : ℝ)) = mean i)
    (varianceBudget : ∀ phase ∈ ({low, high} : Finset (Finset (Finset V))), ∀ i ∈ phase.image status,
      countSecondMoment (phase.filter (fun x => status x = i)) (fun x => (x.card : ℝ)) (mean i) +
        countSecondMoment (univ.filter Q) (fun x => (x.card : ℝ))
          (countMean (univ.filter Q) (fun x => (x.card : ℝ))) ≤ ((hi-lo)/32)^2/16) :
    ∃ i j k, i < j ∧ j < k ∧ k ≤ Fintype.card V + Fintype.card F ∧
      (rankPolynomial P * rankPolynomial Q).coeff j <
        min ((rankPolynomial P * rankPolynomial Q).coeff i) ((rankPolynomial P * rankPolynomial Q).coeff k) := by
  let extra := univ.filter Q
  let choices := (univ.filter P) ×ˢ extra
  let loPhase := low ×ˢ extra
  let hiPhase := high ×ˢ extra
  let σ (x : Finset V × Finset F) := status x.1
  let size (x : Finset V × Finset F) := x.1.card + x.2.card
  let radius := hi-lo
  let μ := countMean extra (fun x => (x.card : ℝ))
  have μ0 : 0 ≤ μ := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have gapEq : (hi+μ)-(lo+μ) = radius := by dsimp [radius]; ring
  have castSize (x : Finset V × Finset F) : (size x : ℝ) = (x.1.card : ℝ) + x.2.card :=
    Nat.cast_add .. 
  have outer (phase : Finset (Finset V)) (center : ℝ) (p : phase ∈ ({low, high} : Finset (Finset (Finset V))))
      (drift : ∀ i ∈ phase.image status, |mean i-center| ≤ radius/32) :
      7*(phase ×ˢ extra).card ≤ 8*((phase ×ˢ extra).filter
        (fun x => size x ∈ lowerWindow (center+μ) radius)).card := by
    apply phase_window_mass_of_conditional large (phase ×ˢ extra) σ size (fun x => (size x : ℝ))
      (fun i => mean i+μ)
    · intro i hi'
      obtain ⟨x, hx, eq⟩ := mem_image.mp hi'
      simpa [add_sub_add_right_eq_sub] using drift i (mem_image.mpr ⟨x.1, (mem_product.mp hx).1, eq⟩)
    · intro i hi'
      obtain ⟨x, hx, eq⟩ := mem_image.mp hi'
      have orig : i ∈ phase.image status := mem_image.mpr ⟨x.1, (mem_product.mp hx).1, eq⟩
      let fiber := phase.filter fun y => status y = i
      have fiberPresent : fiber.Nonempty := ⟨x.1, mem_filter.mpr ⟨(mem_product.mp hx).1, eq⟩⟩
      have shape : ((phase ×ˢ extra).filter fun y => σ y = i) = fiber ×ˢ extra := by
        ext z
        simp [fiber, σ, and_assoc, and_comm]
      have measure := countSecondMoment_pair_sum fiber extra fiberPresent extraPresent
        (fun y => (y.card:ℝ)) (fun y => (y.card:ℝ))
      rw [correctMean phase p i orig] at measure
      change countSecondMoment (fiber ×ˢ extra) _ (mean i+μ) = _ at measure
      have bnd := measure.le.trans (varianceBudget phase p i orig)
      rw [shape]
      have c0 : (0:ℝ) < (fiber ×ˢ extra).card := by
        exact_mod_cast card_pos.mpr (fiberPresent.product extraPresent)
      unfold countSecondMoment countMean at bnd
      have mul := (div_le_iff₀ c0).mp bnd
      have estimate : (∑ x ∈ fiber ×ˢ extra, ((x.1.card : ℝ) + x.2.card - (mean i + μ))^2) ≤
          (radius/32)^2 * ((fiber ×ˢ extra).card : ℝ) / 16 :=
        mul.trans_eq (by ring)
      simpa only [castSize] using estimate
    · intro i _
      have notNeg : ¬ (hi-lo)/32 < 0 := by linarith
      simp [notNeg]
  have lowWin := outer low lo (by simp) lowDrift
  have highWin := outer high hi (by simp) highDrift
  have cmpLow : 2*choices.card ≤ 5*loPhase.card := by
    simpa [choices, loPhase, card_product, Nat.mul_assoc] using Nat.mul_le_mul_right extra.card lowMass
  have cmpHigh : 2*choices.card ≤ 5*hiPhase.card := by
    simpa [choices, hiPhase, card_product, Nat.mul_assoc] using Nat.mul_le_mul_right extra.card highMass
  have present : choices.Nonempty := validPresent.product extraPresent
  obtain ⟨i, j, k, ij, jk, val⟩ := strictValley_of_phase_window_counts choices loPhase hiPhase present size
    (lo+μ) (hi+μ) (by linarith) (gapEq.symm ▸ large)
    (product_subset_product lowSub (by rfl)) (product_subset_product highSub (by rfl))
    cmpLow cmpHigh (gapEq.symm ▸ lowWin) (gapEq.symm ▸ highWin)
  have kPos : 0 < (choices.filter fun s => size s = k).card :=
    (Nat.zero_le _).trans_lt (val.trans_le (min_le_right _ _))
  obtain ⟨x, hx⟩ := card_pos.mp kPos
  have kBound : k ≤ Fintype.card V + Fintype.card F := by
    rw [← (mem_filter.mp hx).2]
    exact Nat.add_le_add (card_le_univ _) (card_le_univ _)
  exact ⟨i, j, k, ij, jk, kBound, by simp only [rankPolynomial_product_coeff_count]; exact val⟩

end DominationUnimodality
