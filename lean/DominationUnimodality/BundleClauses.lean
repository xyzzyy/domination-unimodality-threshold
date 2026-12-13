module

public import DominationUnimodality.ClauseGraphs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The bundle construction turns clause hits into independent bad blocks.
The empty bundle counts determine the number of forced ordinary clauses. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {V Q B : Type*} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] [DecidableEq B]

/-- At least one selected variable lies in the bundle. -/
def bundleHit (bundle : V → Q) (s : Finset V) (q : Q) : Prop :=
  ∃ v ∈ s, bundle v = q

instance (bundle : V → Q) (s : Finset V) (q : Q) : Decidable (bundleHit bundle s q) :=
  inferInstanceAs (Decidable (∃ v ∈ s, bundle v = q))

/-- A block is good when each of its bundles contains a selected variable. -/
def goodBlock (block : Q → B) (bundle : V → Q) (s : Finset V) (i : B) : Prop :=
  ∀ q, block q = i → bundleHit bundle s q

/-- The tested set for a pair of bundles is their union. -/
def bundleClauseNeighborhood (bundle : V → Q) (q r : Q) : Finset V :=
  univ.filter fun v => bundle v = q ∨ bundle v = r

/-- One clause for each pair of bundles whose two blocks are adjacent. -/
def bundleClauses (edges : Finset (B × B)) (block : Q → B) : Finset (Q × Q) :=
  univ.filter fun p => (block p.1, block p.2) ∈ edges

omit [Fintype Q] [DecidableEq V] in
theorem hit_bundleClauseNeighborhood_iff (bundle : V → Q) (s : Finset V) (q r : Q) :
    (∃ v ∈ s, v ∈ bundleClauseNeighborhood bundle q r) ↔
      bundleHit bundle s q ∨ bundleHit bundle s r := by
  simp only [bundleClauseNeighborhood, mem_filter, mem_univ, true_and, bundleHit]
  constructor
  · rintro ⟨v, hv, h | h⟩
    · exact Or.inl ⟨v, hv, h⟩
    · exact Or.inr ⟨v, hv, h⟩
  · rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
    · exact ⟨v, hv, Or.inl h⟩
    · exact ⟨v, hv, Or.inr h⟩

omit [DecidableEq V] in
/-- All clauses are hit precisely when each block edge has a good endpoint. -/
theorem satisfies_bundleClauses_iff (edges : Finset (B × B)) (block : Q → B)
    (bundle : V → Q) (s : Finset V) :
    satisfiesClauses (fun p : bundleClauses edges block =>
      bundleClauseNeighborhood bundle p.1.1 p.1.2) s ↔
      ∀ i j, (i, j) ∈ edges → goodBlock block bundle s i ∨ goodBlock block bundle s j := by
  classical
  constructor
  · intro all i j edge
    by_contra! bad
    obtain ⟨q, hq, missedQ⟩ : ∃ q, block q = i ∧ ¬ bundleHit bundle s q := by
      simpa [goodBlock, not_forall, not_imp] using bad.1
    obtain ⟨r, hr, missedR⟩ : ∃ r, block r = j ∧ ¬ bundleHit bundle s r := by
      simpa [goodBlock, not_forall, not_imp] using bad.2
    have clause : (q, r) ∈ bundleClauses edges block := by simp [bundleClauses, hq, hr, edge]
    exact (hit_bundleClauseNeighborhood_iff bundle s q r).mp (all ⟨(q, r), clause⟩) |>.elim
      missedQ missedR
  · intro all p
    have edge : (block p.1.1, block p.1.2) ∈ edges := (mem_filter.mp p.2).2
    apply (hit_bundleClauseNeighborhood_iff bundle s p.1.1 p.1.2).mpr
    exact (all _ _ edge).imp (fun h => h _ rfl) (fun h => h _ rfl)

/-- Empty bundles in a block. -/
def emptyBundles (block : Q → B) (bundle : V → Q) (s : Finset V) (i : B) : Finset Q :=
  univ.filter fun q => block q = i ∧ ¬ bundleHit bundle s q

/-- The number of unhit clauses is the sum, over edges, of the product of the
empty bundle counts at the edge's two endpoints. -/
theorem card_unhit_bundleClauses (edges : Finset (B × B)) (block : Q → B)
    (bundle : V → Q) (s : Finset V) :
    ((bundleClauses edges block).filter fun p : Q × Q =>
      ¬ ∃ v ∈ s, v ∈ bundleClauseNeighborhood bundle p.1 p.2).card =
      ∑ e ∈ edges, (emptyBundles block bundle s e.1).card *
        (emptyBundles block bundle s e.2).card := by
  let unhit := (bundleClauses edges block).filter fun p : Q × Q =>
    ¬ ∃ v ∈ s, v ∈ bundleClauseNeighborhood bundle p.1 p.2
  let edgeOf : Q × Q → B × B := fun p => (block p.1, block p.2)
  have maps : ∀ p ∈ unhit, edgeOf p ∈ edges := by
    intro p hp
    have hmem : p ∈ bundleClauses edges block := (mem_filter.mp hp).1
    exact (mem_filter.mp hmem).2
  have fiber (e : B × B) (he : e ∈ edges) :
      (unhit.filter fun p => edgeOf p = e) =
        (emptyBundles block bundle s e.1) ×ˢ (emptyBundles block bundle s e.2) := by
    ext p
    simp only [unhit, mem_filter, bundleClauses, mem_univ, true_and, edgeOf,
      hit_bundleClauseNeighborhood_iff, not_or, mem_product, emptyBundles]
    aesop
  have sum := (sum_fiberwise_of_maps_to (s := unhit) (t := edges) (g := edgeOf) maps
    (fun _ => (1 : ℕ))).symm
  change unhit.card = _
  calc
    _ = ∑ _p ∈ unhit, (1 : ℕ) := by simp
    _ = ∑ e ∈ edges, ∑ _p ∈ unhit.filter (fun p => edgeOf p = e), (1 : ℕ) := sum
    _ = _ := by
      apply sum_congr rfl
      intro e he
      rw [fiber e he]
      simp

end DominationUnimodality
