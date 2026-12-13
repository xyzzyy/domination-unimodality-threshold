module

public import DominationUnimodality.BlowUps
public import DominationUnimodality.DegreeThreeWitness

/-! A finite central mode criterion and the tenfold blow-up example. -/

@[expose] public section

namespace DominationUnimodality

set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

open Finset

/-- Above the center each additional excluded element at least halves the count. -/
theorem twice_choose_pred_le {n k : ℕ} (hr : n + 1 ≤ 2 * k) :
    2 * n.choose k ≤ (n + 1).choose k := by
  apply Nat.le_of_mul_le_mul_right (c := n + 1) _ (by omega)
  calc
    _ = 2 * (n.choose k * (n + 1)) := by ac_rfl
    _ = (n + 1).choose k * (2 * (n + 1 - k)) := by
      rw [Nat.choose_mul_succ_eq]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Charge one miss and at most s repairs to a test of size s.
The resulting bound decreases with s, so it suffices to use the minimum size. -/
theorem central_repair_term {n k s l : ℕ} (hr : n ≤ 2 * k) (hs : s ≤ n) (hl : l ≤ s) :
    2 ^ l * ((s + 1) * (n - s).choose k) ≤ (l + 1) * n.choose k := by
  have step (u : ℕ) (hu : u < n) :
      2 * (n - (u + 1)).choose k ≤ (n - u).choose k := by
    have h := twice_choose_pred_le (n := n - (u + 1)) (k := k) (by omega)
    rwa [show n - (u + 1) + 1 = n - u by omega] at h
  have mono : (s + 1) * (n - s).choose k ≤ (l + 1) * (n - l).choose k := by
    induction s, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ u _ ih =>
      calc
        _ ≤ ((u + 1) * 2) * (n - (u + 1)).choose k := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (u + 1) * (n - u).choose k := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (step u hs)
        _ ≤ _ := ih (by omega)
  have miss (u : ℕ) (hu : u ≤ n) : 2 ^ u * (n - u).choose k ≤ n.choose k := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (step u hu)).trans (ih (by omega))
  refine (Nat.mul_le_mul_left _ mono).trans ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (miss l (hl.trans hs))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weak increase up to the upper middle rank and weak decrease thereafter. -/
def CentralMode (a : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ k < (n + 1) / 2, a k ≤ a (k + 1)) ∧
  (∀ k, (n + 1) / 2 ≤ k → k < n → a (k + 1) ≤ a k)

theorem CentralMode.unimodal {a : ℕ → ℕ} {n : ℕ} (h : CentralMode a n) :
    UnimodalThrough a n := ⟨(n + 1) / 2, by omega, h⟩

theorem centralMode_hits (family : Finset (Finset V)) {l : ℕ}
    (size : ∀ e ∈ family, l ≤ e.card) (budget : family.card * (l + 1) ≤ 2 ^ l) :
    CentralMode (rankPolynomial (hits family)).coeff (Fintype.card V) := by
  rw [show (rankPolynomial (hits family)).coeff = rankCount (hits family) from
    funext (rankPolynomial_coeff (hits family))]
  constructor
  · exact fun k hk => rankCount_le_succ_of_below_center _ (hits_monotone family) (by omega)
  intro k hk _
  have hr : Fintype.card V ≤ 2 * k := by omega
  apply rankCount_succ_le_of_repairCount_le _ (hits_monotone family) hr
  have h : repairCount (hits family) k + rankCount (fun s => ¬ hits family s) k ≤
      (Fintype.card V).choose k := by
    refine (repairCount_add_invalid_le family k).trans ?_
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ l) _ (by positivity)
    rw [mul_sum]
    calc
      _ ≤ ∑ _e ∈ family, (l + 1) * (Fintype.card V).choose k :=
        sum_le_sum fun e he => central_repair_term hr (card_le_univ e) (size e he)
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ budget
  have := rankCount_hits_add_invalid family k
  omega

theorem centralMode_dominationPolynomial (G : SimpleGraph V) [DecidableRel G.Adj]
    (closed : Bool) {l : ℕ} (degree : ∀ v, l ≤ degreeCount G v + if closed then 1 else 0)
    (budget : Fintype.card V * (l + 1) ≤ 2 ^ l) :
    CentralMode (dominationPolynomial G closed).coeff (Fintype.card V) := by
  apply centralMode_hits _ (l := l) _ ((Nat.mul_le_mul_right _
    (card_neighborhoodFamily_le G closed)).trans budget)
  intro e he
  obtain ⟨v, _, rfl⟩ := mem_image.mp he
  have h : v ∉ (univ : Finset V).filter (G.Adj v) := by simp
  cases closed <;> simpa [degreeCount, card_insert_of_notMem h] using degree v

theorem centralMode_independentBlowUp (G : SimpleGraph V) [DecidableRel G.Adj]
    {t d n : ℕ} (ht : 0 < t) (hdeg : HasMinimumDegree G d) (order : Fintype.card V = n)
    (budget : n * t * (d * t + 1) ≤ 2 ^ (d * t)) :
    CentralMode (dominationPolynomial (graphBlowUp G t false) false).coeff (n * t) := by
  have hc : Fintype.card (Sigma fun _ : V => Fin t) = n * t := by
    rw [Fintype.card_sigma]
    simp [order]
  rw [← hc] at budget ⊢
  exact centralMode_dominationPolynomial _ false (l := d * t)
    (fun v => (independentBlowUp_minDegree G ht hdeg).1 v) budget

/-- The certified split graph loses its strict valley under a tenfold blow-up. -/
theorem degreeThreeSplit_blowUp :
    ¬ UnimodalThrough (dominationPolynomial (cyclicSplitGraph (79+1) 22 53 2) false).coeff 196800 ∧
    CentralMode (dominationPolynomial (graphBlowUp (cyclicSplitGraph (79+1) 22 53 2) 10 false) false).coeff 1968000 := by
  exact ⟨degreeThreeSplit_nonunimodal, centralMode_independentBlowUp
    (cyclicSplitGraph (79+1) 22 53 2) (n := 196800) (t := 10) (d := 3) (by decide)
    degreeThreeSplit_certificate.2.1 degreeThreeSplit_certificate.2.2.1 (by decide)⟩

end DominationUnimodality
