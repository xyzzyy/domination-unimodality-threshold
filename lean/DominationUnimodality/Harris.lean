module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-! Harris's inequality for one increasing event and one decreasing event. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The probability of a specific set under independent sampling at rate `p`. -/
def bernoulliWeight (p : ℝ) (s : Finset α) : ℝ :=
  p ^ s.card * (1 - p) ^ (Fintype.card α - s.card)

omit [DecidableEq α] in
theorem bernoulliWeight_nonneg {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (s : Finset α) :
    0 ≤ bernoulliWeight p s :=
  mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _)

theorem bernoulliWeight_sum (p : ℝ) :
    ∑ s : Finset α, bernoulliWeight p s = 1 := by
  simpa [bernoulliWeight, card_compl] using
    (Fintype.prod_add (fun _ : α => p) (fun _ : α => 1 - p)).symm

theorem bernoulliWeight_modular (p : ℝ) (s t : Finset α) :
    bernoulliWeight p s * bernoulliWeight p t =
      bernoulliWeight p (s ∩ t) * bernoulliWeight p (s ∪ t) := by
  have counts : (s ∩ t).card + (s ∪ t).card = s.card + t.card := by
    simpa [Nat.add_comm] using card_union_add_card_inter s t
  have hs := card_le_univ (s := s)
  have ht := card_le_univ (s := t)
  have hi := card_le_univ (s := s ∩ t)
  have hu := card_le_univ (s := s ∪ t)
  have complements :
      (Fintype.card α - (s ∩ t).card) + (Fintype.card α - (s ∪ t).card) =
      (Fintype.card α - s.card) + (Fintype.card α - t.card) := by omega
  unfold bernoulliWeight
  rw [mul_mul_mul_comm, mul_mul_mul_comm (p ^ (s ∩ t).card), ← pow_add, ← pow_add,
    ← pow_add, ← pow_add, counts, complements]

/-- Probability of an event in the product measure. -/
def bernoulliMass (p : ℝ) (Event : Finset α → Prop) [DecidablePred Event] : ℝ :=
  ∑ s : Finset α, if Event s then bernoulliWeight p s else 0

/-- Harris's inequality for events of opposite monotonicity. -/
theorem harris_opposite {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (A B : Finset α → Prop) [DecidablePred A] [DecidablePred B]
    (hA : Monotone A) (hB : Antitone B) :
    bernoulliMass p (fun s => A s ∧ B s) ≤ bernoulliMass p A * bernoulliMass p B := by
  let μ := bernoulliWeight (α := α) p
  let restrict (Event : Finset α → Prop) [DecidablePred Event] (s : Finset α) :=
    if Event s then μ s else 0
  have nonneg (Event : Finset α → Prop) [DecidablePred Event] : 0 ≤ restrict Event := by
    intro s
    change 0 ≤ if Event s then μ s else 0
    split
    · exact bernoulliWeight_nonneg h₀ h₁ s
    · exact le_rfl
  have comparison (s t : Finset α) :
      restrict (fun u => A u ∧ B u) s * μ t ≤ restrict B (s ⊓ t) * restrict A (s ⊔ t) := by
    by_cases events : A s ∧ B s
    · have inter : B (s ⊓ t) := hB inf_le_left events.2
      have union : A (s ⊔ t) := hA le_sup_left events.1
      simpa [restrict, μ, events, inter, union] using (bernoulliWeight_modular p s t).le
    · simpa [restrict, events] using mul_nonneg (nonneg B (s ⊓ t)) (nonneg A (s ⊔ t))
  have inequality := four_functions_theorem_univ (restrict (fun s => A s ∧ B s)) μ
    (restrict B) (restrict A) (nonneg (fun s => A s ∧ B s)) (bernoulliWeight_nonneg h₀ h₁)
    (nonneg B) (nonneg A) comparison
  simpa [restrict, μ, bernoulliMass, bernoulliWeight_sum, mul_comm] using inequality

/-- Conditioning on the increasing event can only reduce the probability
of the decreasing event, provided the conditioning event has positive probability. -/
theorem harris_conditional {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (A B : Finset α → Prop) [DecidablePred A] [DecidablePred B]
    (hA : Monotone A) (hB : Antitone B) (positive : 0 < bernoulliMass p A) :
    bernoulliMass p (fun s => A s ∧ B s) / bernoulliMass p A ≤ bernoulliMass p B := by
  apply (div_le_iff₀ positive).mpr
  simpa only [mul_comm] using harris_opposite h₀ h₁ A B hA hB

end DominationUnimodality
