module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import DominationUnimodality.CyclicWitness
public import DominationUnimodality.FiberSelections
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic

/-! Matrix powers sum the weights of closed walks in the finite state space. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {S R : Type*}

private theorem snoc_cons_succ {n : ℕ} (s : Fin n → S) (a b : S) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => S) (Fin.cons a s) b i.succ =
      Fin.snoc (α := fun _ => S) s b i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl, Fin.snoc_last,
      Fin.snoc_last]
  · rw [show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc,
      Fin.cons_succ, Fin.snoc_castSucc]

variable [Fintype S] [DecidableEq S] [CommSemiring R]

/-- The entry of a power is the sum over the intermediate states in the path. -/
theorem matrix_pow_succ_eq_path_sum (M : Matrix S S R) (n : ℕ) (a b : S) :
    (M ^ (n + 1)) a b =
      ∑ s : Fin n → S, ∏ i : Fin (n + 1), M (Fin.cons (α := fun _ => S) a s i)
        (Fin.snoc (α := fun _ => S) s b i) := by
  induction n generalizing a with
  | zero => simp [Fin.snoc_zero]
  | succ n ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [ih, Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => S) _ _ ?_
      intro s
      rw [Fin.consEquiv_apply]
      conv_rhs => rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.snoc_apply_zero, Fin.cons_succ, snoc_cons_succ]

/-- The trace is the sum over all cyclic state assignments of a product of
transition weights, one per position on the cycle. -/
theorem matrix_trace_pow_succ_eq_cycle_sum (M : Matrix S S R) (n : ℕ) :
    Matrix.trace (M ^ (n + 1)) =
      ∑ s : Fin (n + 1) → S, ∏ i : Fin (n + 1), M (s i) (s (i + 1)) := by
  simp_rw [Matrix.trace, Matrix.diag, matrix_pow_succ_eq_path_sum]
  rw [← Finset.sum_product']
  refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => S) _ _ ?_
  intro s
  rw [Fin.consEquiv_apply]
  apply prod_congr rfl
  intro i _
  congr 1
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have wrap : Fin.last n + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_last, Fin.val_one', Fin.val_zero, Nat.add_mod_mod, Nat.mod_self]
    rw [wrap, Fin.cons_zero, Fin.snoc_last]
  · have next : j.castSucc + 1 = j.succ := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_castSucc, Fin.val_one', Fin.val_succ, Nat.add_mod_mod,
        Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)]
    rw [next, Fin.cons_succ, Fin.snoc_castSucc]

/-- A transfer matrix can keep only the state of each left selection. Its
entry sums the left weights of that state and multiplies by the weight of
all admissible right selections for the two consecutive states. -/
theorem matrix_trace_pow_succ_eq_transfer_sum {L : Type*} [Fintype L] (n : ℕ)
    (state : L → S) (left : L → R) (right : S → S → R) :
    Matrix.trace
      ((Matrix.of fun a b => (∑ l, if state l = a then left l else 0) * right a b) ^
        (n + 1)) =
      ∑ l : Fin (n + 1) → L, ∏ i : Fin (n + 1),
        left (l i) * right (state (l i)) (state (l (i + 1))) := by
  classical
  rw [matrix_trace_pow_succ_eq_cycle_sum]
  simp only [Matrix.of_apply, sum_mul, ite_mul, zero_mul]
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single (state ∘ l)]
  · simp
  · intro s _ different
    obtain ⟨i, hi⟩ := Function.ne_iff.mp different
    exact prod_eq_zero (mem_univ i) (ite_eq_right fun eq => hi eq.symm)
  · simp

open Polynomial

def cyclicVariableChoicesEquiv (m p q b : ℕ) :
    Finset (CyclicVariable m p q b) ≃
      (Fin m → Finset (Fin p)) × (Fin m × Fin q → Finset (Fin b)) :=
  Finset.sumEquiv.toEquiv.trans <| Equiv.prodCongr
    ((Equiv.finsetCongr (Equiv.sigmaEquivProd _ _).symm).trans selectionEquiv)
    ((Equiv.finsetCongr (Equiv.sigmaEquivProd _ _).symm).trans selectionEquiv)

theorem cyclicVariableChoices_left_mem {m p q b : ℕ}
    (s : Finset (CyclicVariable m p q b)) (i : Fin m) (a : Fin p) :
    a ∈ (cyclicVariableChoicesEquiv m p q b s).1 i ↔ Sum.inl (i, a) ∈ s := by
  change a ∈ selectionFiber (s.toLeft.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding) i ↔ _
  rw [mem_selectionFiber, mem_map_equiv, mem_toLeft]
  rfl

theorem cyclicVariableChoices_right_mem {m p q b : ℕ}
    (s : Finset (CyclicVariable m p q b)) (ij : Fin m × Fin q) (a : Fin b) :
    a ∈ (cyclicVariableChoicesEquiv m p q b s).2 ij ↔ Sum.inr (ij, a) ∈ s := by
  change a ∈ selectionFiber (s.toRight.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding) ij ↔ _
  rw [mem_selectionFiber, mem_map_equiv, mem_toRight]
  rfl

theorem cyclicVariableChoices_card {m p q b : ℕ}
    (s : Finset (CyclicVariable m p q b)) :
    s.card = (∑ i, ((cyclicVariableChoicesEquiv m p q b s).1 i).card) +
      ∑ ij, ((cyclicVariableChoicesEquiv m p q b s).2 ij).card := by
  have left := selectionFiber_card (s.toLeft.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding)
  have right := selectionFiber_card (s.toRight.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding)
  change s.card = (∑ i, (selectionFiber
    (s.toLeft.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding) i).card) +
    ∑ ij, (selectionFiber (s.toRight.map (Equiv.sigmaEquivProd _ _).symm.toEmbedding) ij).card
  rw [← left, ← right, card_map, card_map, card_toLeft_add_card_toRight]

private theorem cyclicVariableChoices_satisfies {m p q b : ℕ}
    (s : Finset (CyclicVariable m p q b)) :
    satisfiesClauses cyclicNeighborhood s ↔
      ∀ ij : Fin m × Fin q, ((cyclicVariableChoicesEquiv m p q b s).2 ij).Nonempty ∨
        ((cyclicVariableChoicesEquiv m p q b s).1 ij.1 = univ ∧
          (cyclicVariableChoicesEquiv m p q b s).1 (cyclicNext ij.1) = univ) := by
  let z := cyclicVariableChoicesEquiv m p q b s
  have oneClause (ij : Fin m × Fin q) (side : Bool) (a : Fin p) :
      (∃ v ∈ s, v ∈ cyclicNeighborhood (b := b) (ij, side, a)) ↔
        (z.2 ij).Nonempty ∨ a ∈ z.1 (if side then cyclicNext ij.1 else ij.1) := by
    constructor
    · rintro ⟨⟨i, a'⟩ | ⟨k, v⟩, h, yes⟩
      · right
        simp only [cyclicNeighborhood, mem_insert, Sum.inl.injEq, Prod.mk.injEq, mem_map,
          rightBundleEmbedding, reduceCtorEq, and_false,
          exists_false, or_false] at yes
        rcases yes with ⟨rfl, rfl⟩
        exact (cyclicVariableChoices_left_mem _ _ _).mpr h
      · left
        simp [cyclicNeighborhood, mem_map, rightBundleEmbedding] at yes
        obtain ⟨_, rfl, rfl⟩ := yes
        exact ⟨_, (cyclicVariableChoices_right_mem _ _ _).mpr h⟩
    · intro yes
      obtain ⟨k, hk⟩ | h := yes
      · exact ⟨Sum.inr (ij, k), (cyclicVariableChoices_right_mem _ _ _).mp hk,
          mem_insert_of_mem (mem_map.mpr ⟨k, mem_univ _, rfl⟩)⟩
      · exact ⟨Sum.inl (_, a), (cyclicVariableChoices_left_mem _ _ _).mp h, mem_insert_self ..⟩
  constructor
  · intro h ij
    by_cases bundle : (z.2 ij).Nonempty
    · exact Or.inl bundle
    · right
      constructor
      · apply eq_univ_of_forall
        intro a
        exact ((oneClause ij false a).mp (h (ij, false, a))).resolve_left bundle
      · apply eq_univ_of_forall
        intro a
        exact ((oneClause ij true a).mp (h (ij, true, a))).resolve_left bundle
  · rintro h ⟨ij, side, a⟩
    apply (oneClause ij side a).mpr
    obtain bundle | ⟨own, next⟩ := h ij
    · exact Or.inl bundle
    · right
      change z.1 ij.1 = univ at own
      change z.1 (cyclicNext ij.1) = univ at next
      cases side
      · change a ∈ z.1 ij.1
        rw [own]
        exact mem_univ _
      · change a ∈ z.1 (cyclicNext ij.1)
        rw [next]
        exact mem_univ _

theorem cyclicNext_eq_add_one {m : ℕ} [NeZero m] (i : Fin m) :
    cyclicNext i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rfl

def leftSelectionState {p : ℕ} (s : Finset (Fin p)) : Bool := decide (s = univ)

/-- A right bundle is unconstrained when the two adjacent left blocks are full.
Otherwise it must be nonempty. -/
noncomputable def cyclicTotalBundlePolynomial (b : ℕ) (a c : Bool) : ℕ[X] :=
  rankPolynomial fun s : Finset (Fin b) => s.Nonempty ∨ (a = true ∧ c = true)

/-- Transfer matrix for valid variable selections in a cyclic total-domination
witness. Each entry includes one left block and q right bundles. -/
noncomputable def cyclicTotalMatrix (p q b : ℕ) : Matrix Bool Bool ℕ[X] :=
  Matrix.of fun a c =>
    (rankPolynomial fun s : Finset (Fin p) => leftSelectionState s = a) *
      cyclicTotalBundlePolynomial b a c ^ q

/-- The variable selection polynomial of the cyclic graph is a trace of
the corresponding two-state transfer matrix. -/
theorem rankPolynomial_cyclicClauses (n p q b : ℕ) :
    rankPolynomial (satisfiesClauses (cyclicNeighborhood (m := n + 1) (p := p) (q := q) (b := b))) =
      Matrix.trace (cyclicTotalMatrix p q b ^ (n + 1)) := by
  classical
  let W := Fin (n + 1) × Fin q
  let good (l : Fin (n + 1) → Finset (Fin p)) (ij : W) (s : Finset (Fin b)) :=
    s.Nonempty ∨ (leftSelectionState (l ij.1) = true ∧
      leftSelectionState (l (ij.1 + 1)) = true)
  let rightWeight l ij (s : Finset (Fin b)) := if good l ij s then (X : ℕ[X]) ^ s.card else 0
  unfold cyclicTotalMatrix
  simp only [rankPolynomial, sum_filter]
  rw [matrix_trace_pow_succ_eq_transfer_sum]
  have rearranged := Fintype.sum_equiv (cyclicVariableChoicesEquiv (n + 1) p q b)
    (fun s => if satisfiesClauses cyclicNeighborhood s then (X : ℕ[X]) ^ s.card else 0)
    (fun z => (∏ i, (X : ℕ[X]) ^ (z.1 i).card) * ∏ ij, rightWeight z.1 ij (z.2 ij)) (by
      intro s
      let z := cyclicVariableChoicesEquiv (n + 1) p q b s
      have hs : satisfiesClauses cyclicNeighborhood s ↔ ∀ ij, good z.1 ij (z.2 ij) := by
        simp only [good, leftSelectionState, decide_eq_true_eq, z, W]
        rw [cyclicVariableChoices_satisfies]
        simp only [cyclicNext_eq_add_one]
      change (if satisfiesClauses cyclicNeighborhood s then X ^ s.card else 0) =
        (∏ i, X ^ (z.1 i).card) * ∏ ij, rightWeight z.1 ij (z.2 ij)
      by_cases valid : satisfiesClauses cyclicNeighborhood s
      · have all := hs.mp valid
        have weight (ij) : rightWeight z.1 ij (z.2 ij) = X ^ (z.2 ij).card := ite_eq_left (all ij)
        simp_rw [weight]
        rw [ite_eq_left valid, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← pow_add,
          cyclicVariableChoices_card]
      · rw [ite_eq_right valid]
        obtain ⟨ij, h⟩ := not_forall.mp fun h => valid (hs.mpr h)
        rw [show (∏ k, rightWeight z.1 k (z.2 k)) = 0 from
          prod_eq_zero (mem_univ ij) (ite_eq_right h), mul_zero])
  rw [rearranged, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  dsimp only
  rw [← mul_sum, ← Fintype.prod_sum, prod_mul_distrib]
  congr 1
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  simp [rightWeight, good, cyclicTotalBundlePolynomial, rankPolynomial, sum_filter]
  let weight : ℕ[X] := ∑ a : Finset (Fin b),
    if a.Nonempty ∨ leftSelectionState (l i) = true ∧ leftSelectionState (l (i+1)) = true
      then X ^ a.card else 0
  change (∏ _ : Fin q, weight) = weight^q
  simp

/-- The pure left family fills every left block. -/
def cyclicPureLeft {m p q b : ℕ} (s : Finset (CyclicVariable m p q b)) : Prop :=
  ∀ i, (cyclicVariableChoicesEquiv m p q b s).1 i = univ

/-- The pure right family hits every right bundle. -/
def cyclicPureRight {m p q b : ℕ} (s : Finset (CyclicVariable m p q b)) : Prop :=
  ∀ ij, ((cyclicVariableChoicesEquiv m p q b s).2 ij).Nonempty

instance {m p q b : ℕ} : DecidablePred (@cyclicPureLeft m p q b) :=
  fun _ => inferInstanceAs (Decidable (∀ _ : Fin m, _ = (_ : Finset (Fin p))))

instance {m p q b : ℕ} : DecidablePred (@cyclicPureRight m p q b) :=
  fun _ => inferInstanceAs (Decidable (∀ _ : Fin m × Fin q, (_ : Finset (Fin b)).Nonempty))

theorem cyclicPureLeft_valid {m p q b : ℕ} {s : Finset (CyclicVariable m p q b)}
    (h : cyclicPureLeft s) : satisfiesClauses cyclicNeighborhood s :=
  (cyclicVariableChoices_satisfies s).mpr fun ij => Or.inr ⟨h ij.1, h (cyclicNext ij.1)⟩

theorem cyclicPureRight_valid {m p q b : ℕ} {s : Finset (CyclicVariable m p q b)}
    (h : cyclicPureRight s) : satisfiesClauses cyclicNeighborhood s :=
  (cyclicVariableChoices_satisfies s).mpr fun ij => Or.inl (h ij)

/-- Independent requirements on all left blocks and right bundles factor
their rank polynomial. -/
theorem rankPolynomial_cyclic_product (m p q b : ℕ)
    (L : Finset (Fin p) → Prop) (R : Finset (Fin b) → Prop)
    [DecidablePred L] [DecidablePred R] :
    rankPolynomial (fun s : Finset (CyclicVariable m p q b) =>
      (∀ i, L ((cyclicVariableChoicesEquiv m p q b s).1 i)) ∧
      (∀ j, R ((cyclicVariableChoicesEquiv m p q b s).2 j))) =
      (rankPolynomial L)^m * (rankPolynomial R)^(m*q) := by
  let wL (s : Finset (Fin p)) : ℕ[X] := if L s then X ^ s.card else 0
  let wR (s : Finset (Fin b)) : ℕ[X] := if R s then X ^ s.card else 0
  unfold rankPolynomial
  simp only [sum_filter]
  let e := cyclicVariableChoicesEquiv m p q b
  have rearrange := Fintype.sum_equiv e
    (fun s => if (∀ i, L ((e s).1 i)) ∧ (∀ j, R ((e s).2 j)) then X ^ s.card else 0)
    (fun z => (∏ i, wL (z.1 i)) * (∏ j, wR (z.2 j))) (by
      intro s
      by_cases hL : ∀ i, L ((e s).1 i)
      · by_cases hR : ∀ j, R ((e s).2 j)
        · have wl (i) : wL ((e s).1 i) = X ^ ((e s).1 i).card := ite_eq_left (hL i)
          have wr (j) : wR ((e s).2 j) = X ^ ((e s).2 j).card := ite_eq_left (hR j)
          simp_rw [wl, wr]
          rw [ite_eq_left ⟨hL, hR⟩, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← pow_add]
          exact congrArg (fun k : ℕ => (X : ℕ[X])^k) (cyclicVariableChoices_card s)
        · obtain ⟨j, hj⟩ := not_forall.mp hR
          rw [ite_eq_right (fun h => hR h.2), prod_eq_zero (mem_univ j) (ite_eq_right hj), mul_zero]
      · obtain ⟨i, hi⟩ := not_forall.mp hL
        rw [ite_eq_right (fun h => hL h.1), prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_mul])
  change _ = (∑ s, wL s)^m * (∑ s, wR s)^(m*q)
  rw [rearrange, Fintype.sum_prod_type]
  dsimp only
  simp_rw [← mul_sum]
  rw [← sum_mul, ← Fintype.prod_sum, ← Fintype.prod_sum, prod_const, prod_const,
    card_univ, card_univ, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The split cyclic witness adds a free choice for every clause. -/
theorem totalDominationPolynomial_cyclicSplit (n p q b : ℕ)
    (blocks : 2 ≤ n+1) (leftBundles : 0 < p) (rightBundles : 0 < q) :
    dominationPolynomial (cyclicSplitGraph (n+1) p q b) false =
      Matrix.trace (cyclicTotalMatrix p q b ^ (n+1)) * (1+X)^(2*(n+1)*p*q) := by
  change dominationPolynomial (splitClauseGraph
    (cyclicNeighborhood (m:=n+1) (p:=p) (q:=q) (b:=b))) false = _
  rw [totalDominationPolynomial_splitClauseGraph _
    (cyclicNeighborhood_two_disjoint blocks leftBundles rightBundles), rankPolynomial_cyclicClauses]
  congr 2
  simp [CyclicClause, Fintype.card_prod]
  ring

set_option synthInstance.maxSize 256 in
/-- The bipartite cyclic witness adds a free dummy and a nonempty anchor choice. -/
theorem totalDominationPolynomial_cyclicBipartite (n p q b : ℕ)
    (leftBundles : 0 < p) (rightBundles : 0 < q) :
    dominationPolynomial (cyclicBipartiteGraph (n+1) p q b) false =
      Matrix.trace (cyclicTotalMatrix p q b ^ (n+1)) * (1+X)^(2*(n+1)*p*q+1) *
        rankPolynomial (fun s : Finset (Fin (b+1)) => s.Nonempty) := by
  let : Nonempty (CyclicClause (n+1) p q) :=
    ⟨((⟨0, Nat.succ_pos _⟩, ⟨0, rightBundles⟩), (false, ⟨0, leftBundles⟩))⟩
  change dominationPolynomial (anchoredClauseGraph (A:=Fin (b+1)) (P:=Fin 1)
    (cyclicNeighborhood (m:=n+1) (p:=p) (q:=q) (b:=b))) false = _
  rw [totalDominationPolynomial_anchoredClauseGraph, rankPolynomial_cyclicClauses,
    Fintype.card_fin, pow_add]
  have clauses : Fintype.card (CyclicClause (n+1) p q) = 2*(n+1)*p*q := by
    simp [CyclicClause, Fintype.card_prod]
    ring
  rw [clauses]
  ring

end DominationUnimodality
