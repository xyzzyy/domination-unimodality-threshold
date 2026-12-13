module

public import DominationUnimodality.HittingSets
public import DominationUnimodality.Valley
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Domination polynomials as rank polynomials of finite hitting-set families. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The ordinary generating polynomial for the sizes of valid subsets. -/
noncomputable def rankPolynomial (Valid : Finset α → Prop) [DecidablePred Valid] : Polynomial ℕ :=
  ∑ s ∈ univ with Valid s, X ^ s.card

omit [DecidableEq α] in
theorem rankPolynomial_coeff (Valid : Finset α → Prop) [DecidablePred Valid] (k : ℕ) :
    (rankPolynomial Valid).coeff k = rankCount Valid k := by
  unfold rankPolynomial rankCount
  rw [finsetSum_coeff]
  simp_rw [coeff_X_pow]
  rw [← card_filter]
  congr 1
  ext s
  simp [rank, mem_powersetCard, eq_comm, and_comm]

/-- Open neighborhoods for total domination, or closed neighborhoods for
ordinary domination. Duplicate neighborhoods impose a single condition. -/
def neighborhoodFamily (G : SimpleGraph α) [DecidableRel G.Adj] (closed : Bool) :
    Finset (Finset α) :=
  univ.image fun v => if closed then insert v (univ.filter (G.Adj v)) else univ.filter (G.Adj v)

theorem card_neighborhoodFamily_le (G : SimpleGraph α) [DecidableRel G.Adj] (closed : Bool) :
    (neighborhoodFamily G closed).card ≤ Fintype.card α :=
  card_image_le.trans_eq card_univ

theorem hits_neighborhoodFamily_iff (G : SimpleGraph α) [DecidableRel G.Adj]
    (closed : Bool) (s : Finset α) :
    hits (neighborhoodFamily G closed) s ↔
      ∀ v, ∃ u ∈ s, G.Adj v u ∨ (closed = true ∧ u = v) := by
  simp only [hits, neighborhoodFamily, forall_mem_image, mem_univ, true_implies,
    not_disjoint_iff]
  cases closed <;> simp [or_comm]

/-- For a fixed graph and a choice of open or closed neighborhoods, count
the dominating sets of each size. -/
noncomputable def dominationPolynomial (G : SimpleGraph α) [DecidableRel G.Adj] (closed : Bool) :
    Polynomial ℕ :=
  rankPolynomial (hits (neighborhoodFamily G closed))

theorem dominationPolynomial_coeff (G : SimpleGraph α) [DecidableRel G.Adj]
    (closed : Bool) (k : ℕ) :
    (dominationPolynomial G closed).coeff k = rankCount (hits (neighborhoodFamily G closed)) k :=
  rankPolynomial_coeff _ _

/-- An isolated vertex makes the total domination polynomial zero. -/
theorem totalDominationPolynomial_eq_zero_of_isolated (G : SimpleGraph α) [DecidableRel G.Adj]
    (v : α) (isolated : ∀ u, ¬ G.Adj v u) : dominationPolynomial G false = 0 := by
  unfold dominationPolynomial rankPolynomial
  have empty : (univ.filter fun s => hits (neighborhoodFamily G false) s) = ∅ := by
    ext s
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    intro valid
    obtain ⟨u, _, huv⟩ := (hits_neighborhoodFamily_iff G false s).mp valid v
    simp [isolated u] at huv
  rw [empty, sum_empty]

/-- The finite combinatorial conditions for the upper bound on a hitting-set
polynomial. The remaining probabilistic input is the raw second moment
bound at its middle ranks. -/
theorem unimodal_hits_of_middle_moment (family : Finset (Finset α)) {ℓ : ℕ}
    (size : ∀ e ∈ family, ℓ ≤ e.card) (budget : family.card * (ℓ + 1) ≤ 4 ^ ℓ)
    (moment : ∀ k, Fintype.card α ≤ 2 * k → 4 * k ≤ 3 * Fintype.card α + 3 →
      meanEssentialSq (hits family) k ≤ (Fintype.card α : ℚ) / 8) :
    UnimodalThrough (rankPolynomial (hits family)).coeff (Fintype.card α) := by
  rw [show (rankPolynomial (hits family)).coeff = rankCount (hits family) from
    funext (rankPolynomial_coeff (hits family))]
  exact unimodalThrough_of_noStrictValley
    (noStrictValley_of_middle_moment (hits family) (hits_monotone family) moment
      (fun _ h => repairCount_hits_le_rankCount_of_minimum_size family h size budget)) _

end DominationUnimodality
