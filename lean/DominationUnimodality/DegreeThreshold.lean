module

public import DominationUnimodality.TotalLowerBound
public import DominationUnimodality.OrdinaryLowerBound
public import DominationUnimodality.BlowUps
public import DominationUnimodality.Prism

/-! The least degree that forces unimodality, with its checked bounds. -/

@[expose] public section

open Finset

namespace DominationUnimodality
set_option synthInstance.maxSize 1024

/-- The degree requirement at a given order forces unimodality in all
graphs of that order. With closed neighborhoods this is ordinary domination. -/
def ForcesUnimodality (closed : Bool) (n d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → (∀ v, d ≤ degreeCount G v) →
      UnimodalThrough (dominationPolynomial G closed).coeff n

theorem forcesUnimodality_vacuous (closed : Bool) (n : ℕ) : ForcesUnimodality closed n (n+1) := by
  intro V _ _ G _ order degree
  by_cases positive : 0 < n
  · have cardPositive : 0 < Fintype.card V := by simpa only [order] using positive
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp cardPositive
    have cap : degreeCount G v ≤ n := by
      unfold degreeCount
      rw [← order]
      exact card_le_univ _
    exact False.elim (by have h := degree v; omega)
  · obtain rfl : n = 0 := by omega
    exact ⟨0, le_rfl, fun k h => False.elim (by omega), fun k _ h => False.elim (by omega)⟩

open Classical in
/-- The least degree requirement that forces unimodality. -/
noncomputable def minimumDegreeThreshold (closed : Bool) (n : ℕ) : ℕ :=
  Nat.find ⟨n+1, forcesUnimodality_vacuous closed n⟩

open Classical in
theorem minimumDegreeThreshold_spec (closed : Bool) (n : ℕ) :
    ForcesUnimodality closed n (minimumDegreeThreshold closed n) :=
  Nat.find_spec ⟨n+1, forcesUnimodality_vacuous closed n⟩

open Classical in
theorem minimumDegreeThreshold_le {closed : Bool} {n d : ℕ} (h : ForcesUnimodality closed n d) :
    minimumDegreeThreshold closed n ≤ d :=
  Nat.find_min' ⟨n+1, forcesUnimodality_vacuous closed n⟩ h

theorem minimumDegreeThreshold_upper (closed : Bool) (n : ℕ) (large : 2^65536 ≤ n) :
    minimumDegreeThreshold closed n ≤ logarithmicCutoff n - if closed then 1 else 0 := by
  apply minimumDegreeThreshold_le
  intro V _ _ G _ order degree
  rw [← order]
  apply unimodal_dominationPolynomial_of_logarithmicCutoff G
  · rw [order]
    exact large
  · intro v
    rw [order]
    have lower := degree v
    dsimp only [degreeCount] at lower
    omega

theorem TotalCounterexample.threshold_lt {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n d : ℕ} (h : TotalCounterexample G n d) :
    d < minimumDegreeThreshold false n := by
  by_contra! bound
  have valid := minimumDegreeThreshold_spec false n V G h.order
    (fun v => bound.trans (h.degree.1 v))
  exact h.nonunimodal valid

theorem OrdinaryCounterexample.threshold_lt {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n d : ℕ} (h : OrdinaryCounterexample G n d) :
    d < minimumDegreeThreshold true n := by
  by_contra! bound
  have valid := minimumDegreeThreshold_spec true n V G h.order
    (fun v => bound.trans (h.degree.1 v))
  exact h.nonunimodal valid

/-- The checked asymptotic lower and upper bounds for the ordinary-domination
threshold, stated for the least forcing degree. -/
theorem minimumDegreeThreshold_ordinary_bounds :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      1/2 * Real.logb 2 n + Real.logb 2 (Real.logb 2 n) - C < (minimumDegreeThreshold true n : ℝ) ∧
        minimumDegreeThreshold true n ≤ logarithmicCutoff n - 1 := by
  obtain ⟨C,N,existsWitness⟩ := exists_ordinaryDomination_lower_witnesses
  refine ⟨C,max N (2^65536), fun n hn => ?_⟩
  obtain ⟨d, _, _, _, _, _, _, lower, split, _⟩ := existsWitness n ((le_max_left _ _).trans hn)
  refine ⟨lower.trans (by exact_mod_cast split.threshold_lt), ?_⟩
  simpa using minimumDegreeThreshold_upper true n ((le_max_right _ _).trans hn)

/-- The checked asymptotic lower and upper bounds for the total-domination
threshold, stated for the least forcing degree. -/
theorem minimumDegreeThreshold_total_bounds :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      1/2 * Real.logb 2 n + Real.logb 2 (Real.logb 2 n) - C < (minimumDegreeThreshold false n : ℝ) ∧
        minimumDegreeThreshold false n ≤ logarithmicCutoff n := by
  obtain ⟨C,N,existsWitness⟩ := exists_totalDomination_lower_witnesses
  refine ⟨C,max N (2^65536), fun n hn => ?_⟩
  obtain ⟨d, _, _, _, _, _, _, lower, split, _⟩ := existsWitness n ((le_max_left _ _).trans hn)
  refine ⟨lower.trans (by exact_mod_cast split.threshold_lt), ?_⟩
  simpa using minimumDegreeThreshold_upper false n ((le_max_right _ _).trans hn)

/-- Any non-unimodal graph has minimum degree below the forcing threshold
at its order. -/
theorem minimumDegreeThreshold_lt_of_nonunimodal {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {closed : Bool} {d : ℕ}
    (hdeg : ∀ v, d ≤ degreeCount G v)
    (hnon : ¬ UnimodalThrough (dominationPolynomial G closed).coeff (Fintype.card V)) :
    d < minimumDegreeThreshold closed (Fintype.card V) := by
  by_contra! bound
  exact hnon (minimumDegreeThreshold_spec closed (Fintype.card V) V G rfl
    (fun v => bound.trans (hdeg v)))

/-- A non-unimodal independent blow-up has `d * t` below the total-domination
forcing threshold at the blown-up order. -/
theorem independentBlowUp_threshold_lt {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t d : ℕ} (ht : 0 < t)
    (hdeg : HasMinimumDegree G d)
    (hnon : ¬ UnimodalThrough
      (dominationPolynomial (graphBlowUp G t false) false).coeff
        (Fintype.card (Sigma fun _ : V => Fin t))) :
    d * t < minimumDegreeThreshold false (t * Fintype.card V) := by
  have hcard : Fintype.card (Sigma fun _ : V => Fin t) = t * Fintype.card V := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_comm _ _
  have h := minimumDegreeThreshold_lt_of_nonunimodal
    (independentBlowUp_minDegree G ht hdeg).1 hnon
  rwa [hcard] at h

/-- A non-unimodal bipartite prism has `d + 1` below the total-domination
forcing threshold at the prism order. -/
theorem prism_threshold_lt {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hdeg : HasMinimumDegree G d)
    (hnon : ¬ UnimodalThrough
      (dominationPolynomial (prismGraph G) false).coeff (Fintype.card (Bool × V))) :
    d + 1 < minimumDegreeThreshold false (2 * Fintype.card V) := by
  have hcard : Fintype.card (Bool × V) = 2 * Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_bool]
  have h := minimumDegreeThreshold_lt_of_nonunimodal (prism_minDegree G hdeg).1 hnon
  rwa [hcard] at h

end DominationUnimodality
