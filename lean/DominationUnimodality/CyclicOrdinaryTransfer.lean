module

public import DominationUnimodality.CyclicTransfer
public import DominationUnimodality.AnchorCorrection
public import DominationUnimodality.DegreeThreeWitness
public import DominationUnimodality.FiniteCertificate
public meta import DominationUnimodality.DegreeThreeWitness
public meta import DominationUnimodality.IntegerCertificate
public meta import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact ordinary-domination transfer for a cyclic split graph. -/

@[expose] public section

open Finset Polynomial
set_option synthInstance.maxSize 512

namespace DominationUnimodality

private theorem cyclicClause_hit_iff {m p q b : ℕ}
    (s : Finset (CyclicVariable m p q b)) (ij : Fin m × Fin q) (side : Bool) (a : Fin p) :
    (∃ v ∈ s, v ∈ cyclicNeighborhood (b := b) (ij, side, a)) ↔
      ((cyclicVariableChoicesEquiv m p q b s).2 ij).Nonempty ∨
        a ∈ (cyclicVariableChoicesEquiv m p q b s).1
          (if side then cyclicNext ij.1 else ij.1) := by
  constructor
  · rintro ⟨⟨i, a'⟩ | ⟨k, v⟩, h, yes⟩
    · right
      simp only [cyclicNeighborhood, mem_insert, Sum.inl.injEq, Prod.mk.injEq, mem_map,
        rightBundleEmbedding, reduceCtorEq, and_false, exists_false, or_false] at yes
      rcases yes with ⟨rfl, rfl⟩
      exact (cyclicVariableChoices_left_mem _ _ _).mpr h
    · left
      simp [cyclicNeighborhood, mem_map, rightBundleEmbedding] at yes
      obtain ⟨_, rfl, rfl⟩ := yes
      exact ⟨_, (cyclicVariableChoices_right_mem _ _ _).mpr h⟩
  · rintro (⟨k, hk⟩ | h)
    · exact ⟨Sum.inr (ij, k), (cyclicVariableChoices_right_mem _ _ _).mp hk,
        mem_insert_of_mem (mem_map.mpr ⟨k, mem_univ _, rfl⟩)⟩
    · exact ⟨Sum.inl (_, a), (cyclicVariableChoices_left_mem _ _ _).mp h, mem_insert_self ..⟩

/-- A clause is forced exactly when its right bundle is empty and its
left singleton is absent. -/
theorem cyclicClause_forced_iff {m p q b : ℕ} (s : Finset (CyclicVariable m p q b))
    (ij : Fin m × Fin q) (side : Bool) (a : Fin p) :
    (ij, side, a) ∈ forcedClauses cyclicNeighborhood s ↔
      (cyclicVariableChoicesEquiv m p q b s).2 ij = ∅ ∧
        a ∉ (cyclicVariableChoicesEquiv m p q b s).1
          (if side then cyclicNext ij.1 else ij.1) := by
  simp only [forcedClauses, mem_filter, mem_univ, true_and]
  rw [← not_iff_not, not_disjoint_iff, cyclicClause_hit_iff, not_and_or]
  simp [nonempty_iff_ne_empty]

/-- Each left block is represented by the number of absent singleton vertices. -/
def cyclicOrdinaryState {p : ℕ} (s : Finset (Fin p)) : Fin (p + 1) :=
  ⟨p - s.card, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

/-- The number of clauses forced by one right bundle. -/
def cyclicOrdinaryForced {p b : ℕ} (u v : Fin (p + 1)) (s : Finset (Fin b)) : ℕ :=
  if s.Nonempty then 0 else u.val + v.val

/-- The total forced-clause count is the sum over right bundles. -/
theorem card_cyclicForcedClauses {m p q b : ℕ} (s : Finset (CyclicVariable m p q b)) :
    (forcedClauses cyclicNeighborhood s).card =
      ∑ ij : Fin m × Fin q, cyclicOrdinaryForced
        (cyclicOrdinaryState ((cyclicVariableChoicesEquiv m p q b s).1 ij.1))
        (cyclicOrdinaryState ((cyclicVariableChoicesEquiv m p q b s).1 (cyclicNext ij.1)))
        ((cyclicVariableChoicesEquiv m p q b s).2 ij) := by
  classical
  let z := cyclicVariableChoicesEquiv m p q b s
  let F := forcedClauses cyclicNeighborhood s
  have group := sum_fiberwise_of_maps_to (s := F) (t := (univ : Finset (Fin m × Fin q)))
    (g := Prod.fst) (fun e _ => mem_univ e.1) (fun _ => (1 : ℕ))
  have groupCard : (∑ ij : Fin m × Fin q, (F.filter fun e => e.1 = ij).card) = F.card := by
    simpa using group
  rw [← groupCard]
  refine sum_congr rfl fun ij _ => ?_
  let localForced := (univ : Finset (Bool × Fin p)).filter
    (fun w => z.2 ij = ∅ ∧ w.2 ∉ z.1 (if w.1 then cyclicNext ij.1 else ij.1))
  let embed : Bool × Fin p ↪ CyclicClause m p q := ⟨fun w => (ij, w), fun _ _ h => (Prod.mk.inj h).2⟩
  have fiber : (F.filter fun e => e.1 = ij) = localForced.map embed := by
    ext e
    rcases e with ⟨e, side, a⟩
    constructor
    · intro hx
      obtain ⟨hc, heq⟩ := mem_filter.mp hx
      change e = ij at heq
      subst e
      exact mem_map.mpr ⟨(side, a), mem_filter.mpr
        ⟨mem_univ _, (cyclicClause_forced_iff s ij side a).mp hc⟩, rfl⟩
    · intro hx
      obtain ⟨⟨side', a'⟩, hc, heq⟩ := mem_map.mp hx
      change (ij, side', a') = (e, side, a) at heq
      cases heq
      exact mem_filter.mpr ⟨(cyclicClause_forced_iff s ij _ _).mpr (mem_filter.mp hc).2, rfl⟩
  rw [fiber, card_map]
  change localForced.card = cyclicOrdinaryForced (cyclicOrdinaryState (z.1 ij.1))
    (cyclicOrdinaryState (z.1 (cyclicNext ij.1))) (z.2 ij)
  by_cases h : (z.2 ij).Nonempty
  · have empty : localForced = ∅ := by ext w; simp [localForced, h.ne_empty]
    simp [empty, cyclicOrdinaryForced, h]
  · have eq := not_nonempty_iff_eq_empty.mp h
    have shape : localForced = (univ.filter
        (fun w : Bool × Fin p => w.2 ∉ z.1 (if w.1 then cyclicNext ij.1 else ij.1))) := by
      ext w
      simp [localForced, eq]
    rw [shape, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type, Fintype.univ_bool,
      sum_insert (by decide), sum_singleton]
    simp only [Bool.false_eq_true, ite_true, ite_false, sum_boole, cyclicOrdinaryForced, h,
      cyclicOrdinaryState]
    have comp (l : Finset (Fin p)) :
        ((univ : Finset (Fin p)).filter (fun a => a ∉ l)).card = p - l.card := by
      have eq' : ((univ : Finset (Fin p)).filter (fun a => a ∉ l)) = univ \ l := by ext a; simp
      rw [eq', card_sdiff_of_subset (subset_univ _)]
      simp
    rw [comp, comp]
    exact Nat.add_comm _ _

/-- The weight of a fully specified right-bundle selection, including the
clauses attached to that bundle. -/
noncomputable def cyclicOrdinaryRightWeight {p b : ℕ}
    (u v : Fin (p+1)) (s : Finset (Fin b)) : ℕ[X] :=
  X^s.card * X^(cyclicOrdinaryForced u v s) * (1+X)^(2*p-cyclicOrdinaryForced u v s)

/-- Summing the right-bundle weight distinguishes the empty bundle from all
nonempty bundles. -/
noncomputable def cyclicOrdinaryBundlePolynomial (p b : ℕ) (u v : Fin (p+1)) : ℕ[X] :=
  rankPolynomial (fun s : Finset (Fin b) => s.Nonempty) * (1+X)^(2*p) +
    X^(u.val+v.val) * (1+X)^(2*p-(u.val+v.val))

private theorem cyclicOrdinaryRightWeight_sum {p b : ℕ} (u v : Fin (p+1)) :
    (∑ s : Finset (Fin b), cyclicOrdinaryRightWeight u v s) =
      cyclicOrdinaryBundlePolynomial p b u v := by
  classical
  have h := sum_filter_add_sum_filter_not (s := (univ : Finset (Finset (Fin b))))
    Finset.Nonempty (cyclicOrdinaryRightWeight u v)
  rw [← h, cyclicOrdinaryBundlePolynomial, rankPolynomial, sum_mul]
  congr 1
  · refine sum_congr rfl fun s hs => ?_
    simp [cyclicOrdinaryRightWeight, cyclicOrdinaryForced, (mem_filter.mp hs).2]
  · have shape : ((univ : Finset (Finset (Fin b))).filter (fun s => ¬s.Nonempty)) = {∅} := by
      ext s
      simp [not_nonempty_iff_eq_empty]
    rw [shape, sum_singleton]
    simp [cyclicOrdinaryRightWeight, cyclicOrdinaryForced]

private theorem cyclicOrdinaryState_weight {p : ℕ} (u : Fin (p+1)) :
    (∑ s : Finset (Fin p), if cyclicOrdinaryState s = u then (X : ℕ[X])^s.card else 0) =
      (p.choose u.val : ℕ[X]) * X^(p-u.val) := by
  have ub : u.val ≤ p := Nat.le_of_lt_succ u.isLt
  have shape : ((univ : Finset (Finset (Fin p))).filter (fun s => cyclicOrdinaryState s = u)) =
      (univ : Finset (Fin p)).powersetCard (p-u.val) := by
    ext s
    have sb : s.card ≤ p := by simpa using card_le_univ s
    simp only [mem_filter, mem_powersetCard, mem_univ, true_and, subset_univ]
    rw [Fin.ext_iff]
    change p-s.card = u.val ↔ s.card = p-u.val
    omega
  rw [← sum_filter, shape]
  calc
    _ = ∑ _ ∈ (univ : Finset (Fin p)).powersetCard (p-u.val), (X : ℕ[X])^(p-u.val) := by
      refine sum_congr rfl fun s hs => ?_
      rw [(mem_powersetCard.mp hs).2]
    _ = _ := by simp [card_powersetCard, nsmul_eq_mul, Nat.choose_symm ub]

/-- Row u records how many left singleton vertices are absent. Its weight
is the number of such selections times their size weight. -/
noncomputable def cyclicOrdinaryMatrix (p q b : ℕ) : Matrix (Fin (p+1)) (Fin (p+1)) ℕ[X] :=
  Matrix.of fun u v =>
    (p.choose u.val : ℕ[X]) * X^(p-u.val) * (cyclicOrdinaryBundlePolynomial p b u v)^q

/-- The ordinary domination polynomial of a cyclic split graph is the
trace of its exact transfer matrix to the number of blocks. -/
theorem ordinaryDominationPolynomial_cyclicSplit (n p q b : ℕ)
    (leftBundles : 0 < p) (rightBundles : 0 < q) :
    dominationPolynomial (cyclicSplitGraph (n+1) p q b) true =
      Matrix.trace (cyclicOrdinaryMatrix p q b ^ (n+1)) := by
  classical
  let W := Fin (n+1) × Fin q
  let e := cyclicVariableChoicesEquiv (n+1) p q b
  let rightWeight (l : Fin (n+1) → Finset (Fin p)) (ij : W) (s : Finset (Fin b)) :=
    cyclicOrdinaryRightWeight (cyclicOrdinaryState (l ij.1))
      (cyclicOrdinaryState (l (ij.1+1))) s
  let force (l : Fin (n+1) → Finset (Fin p)) (ij : W) (s : Finset (Fin b)) :=
    cyclicOrdinaryForced (cyclicOrdinaryState (l ij.1))
      (cyclicOrdinaryState (l (ij.1+1))) s
  let C := Fintype.card (CyclicClause (n+1) p q)
  let ordinaryWeight (s : Finset (CyclicVariable (n+1) p q b)) : ℕ[X] :=
    X^(s.card + (forcedClauses cyclicNeighborhood s).card) *
      (1+X)^(C-(forcedClauses cyclicNeighborhood s).card)
  change dominationPolynomial (splitClauseGraph
    (cyclicNeighborhood (m:=n+1) (p:=p) (q:=q) (b:=b))) true = _
  rw [ordinaryDominationPolynomial_splitClauseGraph _
    (cyclicNeighborhood_covers leftBundles rightBundles)]
  change (∑ s, ordinaryWeight s) = _
  unfold cyclicOrdinaryMatrix
  simp_rw [← cyclicOrdinaryState_weight]
  rw [matrix_trace_pow_succ_eq_transfer_sum]
  have blockCounts : C = ∑ _ : W, 2*p := by
    simp [C, W, Fintype.card_prod]
  have rearranged := Fintype.sum_equiv e ordinaryWeight
    (fun z => (∏ i, (X : ℕ[X])^(z.1 i).card) * ∏ ij : W, rightWeight z.1 ij (z.2 ij)) (by
      intro s
      let z := e s
      have forceCard : (forcedClauses cyclicNeighborhood s).card =
          ∑ ij : W, force z.1 ij (z.2 ij) := by
        simpa only [force, z, e, W, cyclicNext_eq_add_one] using card_cyclicForcedClauses s
      have bound (ij : W) : force z.1 ij (z.2 ij) ≤ 2*p := by
        unfold force cyclicOrdinaryForced
        split
        · omega
        · have h₁ := (cyclicOrdinaryState (z.1 ij.1)).isLt
          have h₂ := (cyclicOrdinaryState (z.1 (ij.1+1))).isLt
          omega
      have free : C - (forcedClauses cyclicNeighborhood s).card =
          ∑ ij : W, (2*p - force z.1 ij (z.2 ij)) := by
        rw [blockCounts, forceCard]
        exact (sum_tsub_distrib _ (fun ij _ => bound ij)).symm
      change ordinaryWeight s =
        (∏ i, X^(z.1 i).card) * ∏ ij : W, rightWeight z.1 ij (z.2 ij)
      unfold ordinaryWeight rightWeight cyclicOrdinaryRightWeight
      rw [free, pow_add, forceCard, cyclicVariableChoices_card]
      change X^((∑ i, (z.1 i).card) + ∑ ij : W, (z.2 ij).card) *
          X^(∑ ij : W, force z.1 ij (z.2 ij)) *
          (1+X)^(∑ ij : W, (2*p - force z.1 ij (z.2 ij))) =
        (∏ i, X^(z.1 i).card) *
          ∏ ij : W, X^(z.2 ij).card * X^(force z.1 ij (z.2 ij)) *
            (1+X)^(2*p-force z.1 ij (z.2 ij))
      simp only [prod_mul_distrib, prod_pow_eq_pow_sum, pow_add]
      ring)
  rw [rearranged, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  dsimp only
  rw [← mul_sum, ← Fintype.prod_sum, Fintype.prod_prod_type, prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [rightWeight, cyclicOrdinaryRightWeight_sum]
  change (∏ _ : Fin q, cyclicOrdinaryBundlePolynomial p b (cyclicOrdinaryState (l i))
    (cyclicOrdinaryState (l (i+1)))) = _
  simp

private theorem rankPolynomial_anchorReorder {V C P A : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype A]
    (Q : Finset (V ⊕ C) → Prop) [DecidablePred Q]
    (R : Finset (P ⊕ A) → Prop) [DecidablePred R] :
    rankPolynomial (fun s : Finset ((V ⊕ P) ⊕ (C ⊕ A)) =>
      Q (s.toLeft.toLeft.disjSum s.toRight.toLeft) ∧ R (s.toLeft.toRight.disjSum s.toRight.toRight)) =
      rankPolynomial Q * rankPolynomial R := by
  let e : Finset ((V ⊕ P) ⊕ (C ⊕ A)) ≃ Finset ((V ⊕ C) ⊕ (P ⊕ A)) :=
    Finset.sumEquiv.toEquiv.trans
      ((Equiv.prodCongr Finset.sumEquiv.toEquiv Finset.sumEquiv.toEquiv).trans
        ((Equiv.prodProdProdComm _ _ _ _).trans
          ((Equiv.prodCongr Finset.sumEquiv.toEquiv.symm Finset.sumEquiv.toEquiv.symm).trans
            Finset.sumEquiv.toEquiv.symm)))
  have card (s : Finset ((V ⊕ P) ⊕ (C ⊕ A))) : (e s).card = s.card := by
    calc
      (e s).card =
          s.toLeft.toLeft.card + s.toRight.toLeft.card +
            (s.toLeft.toRight.card + s.toRight.toRight.card) := by
        change ((s.toLeft.toLeft.disjSum s.toRight.toLeft).disjSum
          (s.toLeft.toRight.disjSum s.toRight.toRight)).card = _
        simp only [card_disjSum]
      _ = s.toLeft.card + s.toRight.card := by
        rw [← card_toLeft_add_card_toRight (u:=s.toLeft), ← card_toLeft_add_card_toRight (u:=s.toRight)]
        ac_rfl
      _ = s.card := card_toLeft_add_card_toRight
  rw [← rankPolynomial_sum_product Q R]
  simp only [rankPolynomial, sum_filter]
  apply Fintype.sum_equiv e
  intro s
  have left : (e s).toLeft = s.toLeft.toLeft.disjSum s.toRight.toLeft := by
    change ((s.toLeft.toLeft.disjSum s.toRight.toLeft).disjSum
      (s.toLeft.toRight.disjSum s.toRight.toRight)).toLeft = _
    simp
  have right : (e s).toRight = s.toLeft.toRight.disjSum s.toRight.toRight := by
    change ((s.toLeft.toLeft.disjSum s.toRight.toLeft).disjSum
      (s.toLeft.toRight.disjSum s.toRight.toRight)).toRight = _
    simp
  rw [card s, left, right]

private theorem ordinaryAnchorReference_factor {V C P A : Type*}
    [Fintype V] [Fintype C] [Fintype P] [Fintype A]
    [DecidableEq V] [DecidableEq C] [DecidableEq P] [DecidableEq A]
    (N : C → Finset V) (covered : ∀ v, ∃ c, v ∈ N c) :
    rankPolynomial (ordinaryAnchorReference (P:=P) (A:=A) N) =
      dominationPolynomial (splitClauseGraph N) true *
        ((1+X)^Fintype.card P * rankPolynomial (fun s : Finset A => s.Nonempty)) := by
  let Q (s : Finset (V ⊕ C)) := hits (neighborhoodFamily (splitClauseGraph N) true) s
  let R (s : Finset (P ⊕ A)) := True ∧ s.toRight.Nonempty
  rw [rankPolynomial_congr _ _ (fun s => show _ ↔ Q (s.toLeft.toLeft.disjSum s.toRight.toLeft) ∧
    R (s.toLeft.toRight.disjSum s.toRight.toRight) by
      dsimp only [Q]
      rw [ordinary_splitClause_iff_superset N covered]
      simp [R, ordinaryAnchorReference]), rankPolynomial_anchorReorder Q R,
    rankPolynomial_sum_product (fun _ : Finset P => True) (fun s : Finset A => s.Nonempty),
    rankPolynomial_all]
  rfl

/-- The bipartite ordinary polynomial has the same transfer term as the
split polynomial, an explicit discarded term, and the anchor-free term. -/
theorem ordinaryDominationPolynomial_cyclicBipartite (n p q b : ℕ)
    (leftBundles : 0 < p) (rightBundles : 0 < q) :
    dominationPolynomial (cyclicBipartiteGraph (n+1) p q b) true +
      X^(2*(n+1)*p*q) *
        rankPolynomial (fun s : Finset (Fin (b+1)) => s.Nonempty ∧ s ≠ univ) =
    Matrix.trace (cyclicOrdinaryMatrix p q b ^ (n+1)) *
      ((1+X) * rankPolynomial (fun s : Finset (Fin (b+1)) => s.Nonempty)) +
        rankPolynomial (ordinaryAnchorFree (P:=Fin 1) (A:=Fin (b+1))
          (cyclicNeighborhood (m:=n+1) (p:=p) (q:=q) (b:=b))) := by
  let N := cyclicNeighborhood (m:=n+1) (p:=p) (q:=q) (b:=b)
  have factor := ordinaryAnchorReference_factor (P:=Fin 1) (A:=Fin (b+1)) N
    (cyclicNeighborhood_covers leftBundles rightBundles)
  change rankPolynomial _ = dominationPolynomial (cyclicSplitGraph (n+1) p q b) true * _ at factor
  rw [ordinaryDominationPolynomial_cyclicSplit n p q b leftBundles rightBundles,
    Fintype.card_fin, pow_one] at factor
  have result := ordinaryDominationPolynomial_anchorCorrections (P:=Fin 1) (A:=Fin (b+1)) N
  rw [rankPolynomial_ordinaryAnchorDiscard, factor] at result
  have count : Fintype.card (CyclicClause (n+1) p q) = 2*(n+1)*p*q := by
    simp [CyclicClause, Fintype.card_prod]
    ring
  rwa [count] at result

/-- Each original variable is selected or has a selected clause neighbor. -/
def ordinarySplitClauseCoverage {V C : Type*} (N : C → Finset V) (s : Finset (V ⊕ C)) : Prop :=
  ∀ v, v ∈ s.toLeft ∨ ∃ c ∈ s.toRight, v ∈ N c

instance {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (N : C → Finset V) : DecidablePred (ordinarySplitClauseCoverage N) :=
  fun s => inferInstanceAs (Decidable (∀ v, v ∈ s.toLeft ∨ ∃ c ∈ s.toRight, v ∈ N c))

/-- Ordinary split selections that require the clique to cover a variable. -/
noncomputable def ordinarySplitUncoveredPolynomial {V C : Type*}
    [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] (N : C → Finset V) : ℕ[X] :=
  rankPolynomial (fun s : Finset (V ⊕ C) =>
    hits (neighborhoodFamily (splitClauseGraph N) true) s ∧ ¬ ordinarySplitClauseCoverage N s)

private theorem ordinaryAnchorFree_add_splitUncovered {V C A : Type*}
    [Fintype V] [Fintype C] [Fintype A] [DecidableEq V] [DecidableEq C] [DecidableEq A]
    (N : C → Finset V) (covered : ∀ v, ∃ c, v ∈ N c) :
    rankPolynomial (ordinaryAnchorFree (P:=Fin 1) (A:=A) N) + ordinarySplitUncoveredPolynomial N * X =
      dominationPolynomial (splitClauseGraph N) true * X := by
  let valid := hits (neighborhoodFamily (splitClauseGraph N) true)
  let Q (s : Finset (V ⊕ C)) := valid s ∧ ordinarySplitClauseCoverage N s
  let R (s : Finset (Fin 1 ⊕ A)) := s.toLeft = univ ∧ s.toRight = ∅
  have onlyEmpty : rankPolynomial (fun s : Finset A => s = ∅) = 1 := by
    have family : ((univ : Finset (Finset A)).filter (fun s => s = ∅)) = {∅} := by ext s; simp
    rw [rankPolynomial, family, sum_singleton, card_empty, pow_zero]
  have factor : rankPolynomial (ordinaryAnchorFree (P:=Fin 1) (A:=A) N) = rankPolynomial Q * X := by
    rw [rankPolynomial_congr _ _ (fun s => show _ ↔ Q (s.toLeft.toLeft.disjSum s.toRight.toLeft) ∧
      R (s.toLeft.toRight.disjSum s.toRight.toRight) by
        dsimp only [Q, valid]
        rw [ordinary_splitClause_iff_superset N covered]
        simp [R, ordinaryAnchorFree, ordinarySplitClauseCoverage]
        tauto),
      rankPolynomial_anchorReorder Q R,
      rankPolynomial_sum_product (fun s : Finset (Fin 1) => s = univ) (fun s : Finset A => s = ∅),
      rankPolynomial_full, pow_one, onlyEmpty, mul_one]
  have part : rankPolynomial Q + ordinarySplitUncoveredPolynomial N = rankPolynomial valid := by
    unfold ordinarySplitUncoveredPolynomial
    simp only [rankPolynomial, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    change (if Q s then X^s.card else 0) +
      (if valid s ∧ ¬ordinarySplitClauseCoverage N s then X^s.card else 0) =
        (if valid s then X^s.card else 0)
    by_cases hv : valid s <;> by_cases hc : ordinarySplitClauseCoverage N s <;> simp [Q, hv, hc]
  rw [factor, ← add_mul, part]
  rfl

/-- The anchor-free correction is the loss of split selections that need
the clique. The reference factor counts all nonempty dummy and anchor choices. -/
theorem ordinaryDominationPolynomial_cyclicBipartiteWithUncovered (n p q b : ℕ)
    (leftBundles : 0 < p) (rightBundles : 0 < q) :
    dominationPolynomial (cyclicBipartiteGraph (n+1) p q b) true +
      X^(2*(n+1)*p*q) *
        rankPolynomial (fun s : Finset (Fin (b+1)) => s.Nonempty ∧ s ≠ univ) +
      ordinarySplitUncoveredPolynomial (cyclicNeighborhood (m:=n+1) (p:=p) (q:=q) (b:=b)) * X =
    dominationPolynomial (cyclicSplitGraph (n+1) p q b) true *
      ((1+X) * rankPolynomial (fun s : Finset (Fin (b+1)) => s.Nonempty) + X) := by
  rw [ordinaryDominationPolynomial_cyclicBipartite n p q b leftBundles rightBundles,
    add_assoc, ordinaryAnchorFree_add_splitUncovered
      (A:=Fin (b+1)) _ (cyclicNeighborhood_covers leftBundles rightBundles),
    ← ordinaryDominationPolynomial_cyclicSplit n p q b leftBundles rightBundles, mul_add]
  rfl

/-- If every variable has at least `d` incident clauses, at most
`card V / 2^d` of the ordinary split choices leave a variable unselected
and with no selected incident clause. These are the choices lost when
the clique is removed and no anchor is selected. -/
theorem card_ordinarySplitUncovered_le {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (N : C → Finset V) (d : ℕ)
    (enough : ∀ v, d ≤ ((univ : Finset C).filter fun c => v ∈ N c).card) :
    2^d * (univ.filter (fun s : Finset (V ⊕ C) =>
      hits (neighborhoodFamily (splitClauseGraph N) true) s ∧
        ∃ v, v ∉ s.toLeft ∧ ∀ c ∈ s.toRight, v ∉ N c)).card ≤
      Fintype.card V * (univ.filter (hits (neighborhoodFamily (splitClauseGraph N) true))).card := by
  classical
  let valid := hits (neighborhoodFamily (splitClauseGraph N) true)
  let inc (v : V) : Finset (V ⊕ C) :=
    ((univ : Finset C).filter fun c => v ∈ N c).map Function.Embedding.inr
  let miss (v : V) := (univ : Finset (Finset (V ⊕ C))).filter fun s => valid s ∧ Disjoint s (inc v)
  have one (v : V) : 2^d * (miss v).card ≤ (univ.filter valid).card := by
    have size : d ≤ (inc v).card := by
      dsimp only [inc]
      rw [card_map]
      exact enough v
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) size)).trans ?_
    exact card_anchorFree_le (inc v) valid (hits_monotone _)
  have subset : (univ.filter (fun s : Finset (V ⊕ C) =>
      valid s ∧ ∃ v, v ∉ s.toLeft ∧ ∀ c ∈ s.toRight, v ∉ N c)) ⊆ univ.biUnion miss := by
    intro s hs
    obtain ⟨h, v, _, missed⟩ := (mem_filter.mp hs).2
    refine mem_biUnion.mpr ⟨v, mem_univ v, mem_filter.mpr ⟨mem_univ s, h, ?_⟩⟩
    refine disjoint_left.mpr fun x hx near => ?_
    obtain ⟨c, hc, rfl⟩ := mem_map.mp near
    exact missed c (mem_toRight.mpr hx) (mem_filter.mp hc).2
  refine (Nat.mul_le_mul_left _ ((card_le_card subset).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _ : V, (univ.filter valid).card := sum_le_sum fun v _ => one v
    _ = _ := by simp [valid]

/-- Every variable of the cyclic construction meets at least twice the
smaller of the left and right block parameters in distinct clauses. -/
theorem cyclicIncidentClauses_card_ge {n p q b : ℕ} (v : CyclicVariable (n+1) p q b) :
     2 * min p q ≤ ((univ : Finset (CyclicClause (n+1) p q)).filter
       fun c => v ∈ cyclicNeighborhood c).card := by
  rcases v with ⟨i, a⟩ | ⟨ij, w⟩
  · let e : Bool × Fin q ↪ CyclicClause (n+1) p q :=
      ⟨fun t => ((if t.1 then i-1 else i, t.2), t.1, a),
        fun _ _ h => Prod.ext (congrArg (fun c => c.2.1) h) (congrArg (fun c => c.1.2) h)⟩
    have sub : univ.map e ⊆ univ.filter
        (fun c => Sum.inl (i, a) ∈ cyclicNeighborhood (b:=b) c) := by
      intro c hc
      obtain ⟨⟨side, j⟩, _, rfl⟩ := mem_map.mp hc
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change Sum.inl (i, a) ∈ cyclicNeighborhood (b:=b)
        ((if side then i-1 else i, j), side, a)
      cases side <;> simp [cyclicNeighborhood, cyclicNext_eq_add_one]
    have size := card_le_card sub
    rw [card_map, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at size
    exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans size
  · let e : Bool × Fin p ↪ CyclicClause (n+1) p q :=
      ⟨fun t => (ij, t), fun _ _ h => (Prod.mk.inj h).2⟩
    have sub : univ.map e ⊆ univ.filter
        (fun c => Sum.inr (ij, w) ∈ cyclicNeighborhood c) := by
      intro c hc
      obtain ⟨⟨side, a⟩, _, rfl⟩ := mem_map.mp hc
      exact mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem (mem_map.mpr ⟨w, mem_univ _, rfl⟩)⟩
    have size := card_le_card sub
    rw [card_map, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at size
    exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans size

/-- The ordinary anchor-free correction is bounded at every rank by the
split count scaled by the variable count and the incidence bound. -/
theorem coeff_ordinarySplitUncovered_le {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (N : C → Finset V) (d k : ℕ)
    (enough : ∀ v, d ≤ ((univ : Finset C).filter fun c => v ∈ N c).card) :
    2^d * (ordinarySplitUncoveredPolynomial N * X).coeff k ≤
      Fintype.card V * (dominationPolynomial (splitClauseGraph N) true).eval 1 := by
  have point (s : Finset (V ⊕ C)) : (¬ ordinarySplitClauseCoverage N s) ↔
      ∃ v, v ∉ s.toLeft ∧ ∀ c ∈ s.toRight, v ∉ N c := by
    simp only [ordinarySplitClauseCoverage, not_forall, not_or, not_exists, not_and]
  have mass : 2^d * (ordinarySplitUncoveredPolynomial N).eval 1 ≤
      Fintype.card V * (dominationPolynomial (splitClauseGraph N) true).eval 1 := by
    simp only [ordinarySplitUncoveredPolynomial, dominationPolynomial, rankPolynomial, eval_finsetSum,
      eval_pow, eval_X, one_pow, sum_const, nsmul_eq_mul, mul_one, point]
    exact card_ordinarySplitUncovered_le N d enough
  have peak := coeff_mul_binomial_le (ordinarySplitUncoveredPolynomial N * X) 0 k
  simp only [pow_zero, mul_one, Nat.zero_div, Nat.choose_zero_right, eval_mul, eval_X] at peak
  exact (Nat.mul_le_mul_left _ peak).trans mass

/-- The integer transfer matrix at x = 1 counts all ordinary dominating sets. -/
def cyclicOrdinaryCountMatrix (p q b : ℕ) : Matrix (Fin (p+1)) (Fin (p+1)) ℕ :=
  Matrix.of fun u v => p.choose u.val *
    ((2^b-1)*2^(2*p) + 2^(2*p-(u.val+v.val)))^q

theorem eval_cyclicOrdinaryMatrix (p q b : ℕ) :
    (cyclicOrdinaryMatrix p q b).map (Polynomial.eval 1) = cyclicOrdinaryCountMatrix p q b := by
  have nonempty : (rankPolynomial (fun s : Finset (Fin b) => s.Nonempty)).eval 1 = 2^b-1 := by
    have part := congrArg (Polynomial.eval 1) (rankPolynomial_nonempty_add_one (α:=Fin b))
    simp only [eval_add, eval_one, eval_X, eval_pow, Fintype.card_fin,
      show (1 : ℕ) + 1 = 2 from rfl] at part
    omega
  ext u v
  simp [cyclicOrdinaryMatrix, cyclicOrdinaryCountMatrix, cyclicOrdinaryBundlePolynomial,
    nonempty, eval_mul, eval_add, eval_pow, eval_natCast]

private abbrev StoredNatMatrix (d : ℕ) := Vector (Vector ℕ d) d

private def storeNatMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) : StoredNatMatrix d :=
  Vector.ofFn (fun i => Vector.ofFn (M i))

private def readNatMatrix {d : ℕ} (rows : StoredNatMatrix d) : Matrix (Fin d) (Fin d) ℕ :=
  fun i j => rows[i.val][j.val]

private theorem readNatMatrix_store {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) :
    readNatMatrix (storeNatMatrix M) = M := by
  ext i j
  simp [readNatMatrix, storeNatMatrix]

@[noinline] private def mulStoredNatMatrix {d : ℕ} (A B : StoredNatMatrix d) : StoredNatMatrix d :=
  storeNatMatrix (readNatMatrix A * readNatMatrix B)

private def cachedNatMatrixPow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (m : ℕ) :
    Matrix (Fin d) (Fin d) ℕ :=
  let base := storeNatMatrix M
  readNatMatrix (Nat.rec (storeNatMatrix 1) (fun _ result => mulStoredNatMatrix result base) m)

private theorem cachedNatMatrixPow_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (m : ℕ) :
    cachedNatMatrixPow M m = M^m := by
  induction m with
  | zero => exact readNatMatrix_store 1
  | succ m ih =>
    change readNatMatrix (storeNatMatrix (cachedNatMatrixPow M m * readNatMatrix (storeNatMatrix M))) =
      M^(m+1)
    rw [readNatMatrix_store, readNatMatrix_store, ih, pow_succ]

/-- Count all ordinary dominating sets with the integer matrix. -/
theorem eval_ordinaryDominationPolynomial_cyclicSplit (n p q b : ℕ)
    (leftBundles : 0 < p) (rightBundles : 0 < q) :
    (dominationPolynomial (cyclicSplitGraph (n+1) p q b) true).eval 1 =
      Matrix.trace (cyclicOrdinaryCountMatrix p q b ^ (n+1)) := by
  rw [ordinaryDominationPolynomial_cyclicSplit n p q b leftBundles rightBundles]
  change (evalRingHom 1) (Matrix.trace (cyclicOrdinaryMatrix p q b ^ (n+1))) = _
  rw [AddMonoidHom.map_trace, Matrix.map_pow]
  exact congrArg (fun M => Matrix.trace (M^(n+1))) (eval_cyclicOrdinaryMatrix p q b)

/-- A sum with varying numbers of free choices has a pointwise bound.
Terms with at least `free` choices contribute at most the binomial peak
times their mass. Each other term contributes at most `2^free`. -/
private theorem coeff_variable_binomial_le {α : Type*} (S : Finset α)
    (degree choices : α → ℕ) (free k : ℕ) :
    let P := ∑ s ∈ S, (X : ℕ[X])^(degree s) * (1+X)^(choices s)
    2^free * P.coeff k ≤ free.choose (free/2) * P.eval 1 + S.card * (2^free * 2^free) := by
  let term (s : α) : ℕ[X] := X^(degree s) * (1+X)^(choices s)
  change 2^free * (∑ s ∈ S, term s).coeff k ≤
    free.choose (free/2) * (∑ s ∈ S, term s).eval 1 + S.card * (2^free * 2^free)
  calc
    _ = ∑ s ∈ S, 2^free * (term s).coeff k := by rw [finsetSum_coeff, mul_sum]
    _ ≤ ∑ s ∈ S, (free.choose (free/2) * (term s).eval 1 + 2^free * 2^free) := by
      refine sum_le_sum fun s _ => ?_
      have mass : (term s).eval 1 = 2^(choices s) := by simp [term, eval_mul, eval_add, eval_pow]
      by_cases enough : free ≤ choices s
      · let base : ℕ[X] := X^(degree s) * (1+X)^(choices s-free)
        have factor : term s = base * (1+X)^free := by
          dsimp only [term, base]
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel enough]
        have scaled := Nat.mul_le_mul_left (2^free) (coeff_mul_binomial_le base free k)
        rw [← factor] at scaled
        have scaledMass : 2^free * base.eval 1 = (term s).eval 1 := by
          rw [factor]
          simp [eval_mul, eval_pow, eval_add, mul_comm]
        calc
          _ ≤ 2^free * (base.eval 1 * free.choose (free/2)) := scaled
          _ = free.choose (free/2) * (term s).eval 1 := by rw [← scaledMass]; ring
          _ ≤ _ := Nat.le_add_right _ _
      · have point := coeff_mul_binomial_le (term s) 0 k
        simp only [pow_zero, mul_one, Nat.zero_div, Nat.choose_zero_right] at point
        have bound : (term s).coeff k ≤ 2^free := by
          refine point.trans ?_
          rw [mass]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact (Nat.mul_le_mul_left _ bound).trans (Nat.le_add_left _ _)
    _ = _ := by simp [sum_add_distrib, ← mul_sum, eval_finsetSum]

/-- Exact weight outside the two pure families in the ordinary split graph. -/
def widthTwoOrdinaryResidualCount (m p q : ℕ) : ℕ :=
  let C := 2*m*p*q
  Matrix.trace (cyclicOrdinaryCountMatrix p q 2 ^ m) + 3^(m*q) * 2^C -
    (4^(m*q) + 2^(m*p) * 3^(m*q)) * 2^C

/-- An integer comparison of the two outer ranks against the middle rank. -/
def widthTwoOrdinarySplitComparison (m p q i j k residual : ℕ) : Prop :=
  let C := 2*m*p*q
  let free := C/2
  2^free * widthTwoPureCount m p q C j + free.choose (free/2) * residual +
    2^(m*(p+2*q)) * (2^free * 2^free) + 2^free * (3^(m*q) * C.choose (C/2)) <
      2^free * min (widthTwoPureCount m p q C i) (widthTwoPureCount m p q C k)

theorem widthTwoCyclicOrdinarySplit_certificate (n p q : ℕ)
    (leftBundles : 0 < p) (rightBundles : 0 < q) {i j k : ℕ}
    (orders : i < j ∧ j < k)
    (lower : (n+1)*p ≤ i ∧ 2*((n+1)*q) ≤ i)
    (upper : k - (n+1)*q ≤ 2*(n+1)*p*q + (n+1)*p)
    (checked : widthTwoOrdinarySplitComparison (n+1) p q i j k
      (widthTwoOrdinaryResidualCount (n+1) p q)) :
    let a := (dominationPolynomial (cyclicSplitGraph (n+1) p q 2) true).coeff
    a j < min (a i) (a k) := by
  let m := n+1
  let C := 2*m*p*q
  let free := C/2
  let V := CyclicVariable m p q 2
  let G := cyclicSplitGraph m p q 2
  let L : Finset V → Prop := cyclicPureLeft
  let R : Finset V → Prop := cyclicPureRight
  let extra := (univ : Finset (Finset V)).filter (fun s => ¬ L s ∧ ¬ R s)
  let f (s : Finset V) := (forcedClauses cyclicNeighborhood s).card
  let weight (s : Finset V) : ℕ[X] := X^(s.card + f s) * (1+X)^(C-f s)
  let residual := ∑ s ∈ extra, weight s
  let l := rankPolynomial L
  let r := rankPolynomial R
  let overlap := rankPolynomial (fun s => L s ∧ R s)
  let bin : ℕ[X] := (1+X)^C
  have mainWeight : dominationPolynomial G true = ∑ s : Finset V, weight s := by
    change dominationPolynomial (splitClauseGraph
      (cyclicNeighborhood (m:=m) (p:=p) (q:=q) (b:=2))) true = _
    rw [ordinaryDominationPolynomial_splitClauseGraph _ (cyclicNeighborhood_covers leftBundles rightBundles)]
    have count : Fintype.card (CyclicClause m p q) = C := by
      simp [C, CyclicClause, Fintype.card_prod]
      ring
    rw [count]
  have clear_weight (U : Finset V → Prop) [DecidablePred U]
      (valid : ∀ s, U s → satisfiesClauses cyclicNeighborhood s) :
      (∑ s ∈ univ.filter U, weight s) = rankPolynomial U * bin := by
    rw [rankPolynomial, sum_mul]
    refine sum_congr rfl fun s hs => ?_
    have none : forcedClauses cyclicNeighborhood s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨v, hv, hn⟩ := valid s (mem_filter.mp hs).2 c
      exact disjoint_left.mp (mem_filter.mp hc).2 hv hn
    simp [weight, f, none, bin]
  have part : dominationPolynomial G true + overlap * bin = l*bin + r*bin + residual := by
    rw [mainWeight, ← clear_weight (fun s => L s ∧ R s) (fun _ h => cyclicPureLeft_valid h.1),
      ← clear_weight L (fun _ h => cyclicPureLeft_valid h),
      ← clear_weight R (fun _ h => cyclicPureRight_valid h)]
    simp only [residual, extra, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases hL : L s <;> by_cases hR : R s <;> simp [hL, hR]
  have evalL : l.eval 1 = 4^(m*q) := by
    rw [show l = _ from rankPolynomial_cyclicPureLeft_two m p q]
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, one_pow, one_mul, pow_mul]
    norm_num
  have evalR : r.eval 1 = 2^(m*p) * 3^(m*q) := by
    rw [show r = _ from rankPolynomial_cyclicPureRight_two m p q]
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_ofNat, one_mul]
  have evalOverlap : overlap.eval 1 = 3^(m*q) := by
    rw [show overlap = _ from rankPolynomial_cyclicPureOverlap_two m p q]
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_ofNat, one_pow, one_mul]
  have evalBin : bin.eval 1 = 2^C := by simp [bin, eval_pow, eval_add]
  have evalResidual : residual.eval 1 = widthTwoOrdinaryResidualCount m p q := by
    have mass := congrArg (Polynomial.eval 1) part
    simp only [eval_add, eval_mul, evalL, evalR, evalBin, evalOverlap] at mass
    change (dominationPolynomial (cyclicSplitGraph (n+1) p q 2) true).eval 1 + _ = _ at mass
    rw [eval_ordinaryDominationPolynomial_cyclicSplit n p q 2 leftBundles rightBundles] at mass
    dsimp only [widthTwoOrdinaryResidualCount]
    rw [Nat.add_mul (4^(m*q)) (2^(m*p) * 3^(m*q)) (2^C)]
    exact Nat.eq_sub_of_add_eq' mass.symm
  have countExtra : extra.card ≤ 2^(m*(p+2*q)) := by
    have count : Fintype.card V = m*(p+2*q) := by
      simp [V, CyclicVariable, Fintype.card_sum, Fintype.card_prod]; ring
    have bound := card_le_univ extra
    rwa [Fintype.card_finset, count] at bound
  have middle := coeff_variable_binomial_le extra (fun s => s.card+f s) (fun s => C-f s) free j
  change 2^free * residual.coeff j ≤ _ at middle
  rw [evalResidual] at middle
  have middle' := middle.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (2^free * 2^free) countExtra) _)
  have compare (u : ℕ) (lo : i ≤ u) (hi : u ≤ k) :
      2^free * (dominationPolynomial G true).coeff u + 2^free * (overlap*bin).coeff u =
      2^free * widthTwoPureCount m p q C u + 2^free * residual.coeff u := by
    have rank := congrArg (fun P : ℕ[X] => P.coeff u) part
    simp only [coeff_add] at rank
    have pure := widthTwoPureCount_eq m p q C u (lower.1.trans lo) (lower.2.trans lo)
      ((Nat.sub_le_sub_right hi (m*q)).trans upper)
    change (l * bin).coeff u + (r * bin).coeff u = widthTwoPureCount m p q C u at pure
    have scaled := congrArg (fun x => 2^free * x) rank
    rwa [pure, Nat.mul_add, Nat.mul_add] at scaled
  have overlap_bound (u : ℕ) := coeff_mul_binomial_le overlap C u
  change 2^free * widthTwoPureCount m p q C j +
      free.choose (free/2) * widthTwoOrdinaryResidualCount m p q +
      2^(m*(p+2*q)) * (2^free * 2^free) + 2^free * (3^(m*q) * C.choose (C/2)) <
    2^free * min (widthTwoPureCount m p q C i) (widthTwoPureCount m p q C k) at checked
  rw [mul_min] at checked
  obtain ⟨left, right⟩ := lt_min_iff.mp checked
  have midpoint := compare j orders.1.le orders.2.le
  change (dominationPolynomial G true).coeff j < min
    ((dominationPolynomial G true).coeff i) ((dominationPolynomial G true).coeff k)
  refine lt_min ?_ ?_
  · have first := compare i le_rfl (orders.1.trans orders.2).le
    have overlapFirst := Nat.mul_le_mul_left (2^free) (overlap_bound i)
    change 2^free * (overlap*bin).coeff i ≤ _ at overlapFirst
    rw [evalOverlap] at overlapFirst
    exact (Nat.mul_lt_mul_left (by positivity : 0 < 2^free)).mp (by omega)
  · have last := compare k (orders.1.trans orders.2).le le_rfl
    have overlapLast := Nat.mul_le_mul_left (2^free) (overlap_bound k)
    change 2^free * (overlap*bin).coeff k ≤ _ at overlapLast
    rw [evalOverlap] at overlapLast
    exact (Nat.mul_lt_mul_left (by positivity : 0 < 2^free)).mp (by omega)

/-- Residual ordinary count for general bundle width, from the integer
transfer matrix. -/
def generalOrdinaryResidualCount (m p q b : ℕ) : ℕ :=
  Matrix.trace (cyclicOrdinaryCountMatrix p q b ^ m) + (2 ^ b - 1) ^ (m * q) * 2 ^ (2 * m * p * q)
    - (2 ^ (b * (m * q)) + 2 ^ (m * p) * (2 ^ b - 1) ^ (m * q)) * 2 ^ (2 * m * p * q)

/-- The general-width ordinary comparison: pure counts scaled by `2 ^ (C/2)`,
with the residual and overlap bounds. -/
def generalOrdinarySplitComparison (m p q b i j k : ℕ) : Prop :=
  2 ^ ((2 * m * p * q) / 2) * generalPureCount m p q b (2 * m * p * q) j +
    ((2 * m * p * q) / 2).choose (((2 * m * p * q) / 2) / 2)
      * generalOrdinaryResidualCount m p q b +
    2 ^ (m * (p + b * q)) * (2 ^ ((2 * m * p * q) / 2) * 2 ^ ((2 * m * p * q) / 2)) +
    2 ^ ((2 * m * p * q) / 2) * ((2 ^ b - 1) ^ (m * q) * (2 * m * p * q).choose ((2 * m * p * q) / 2)) <
  2 ^ ((2 * m * p * q) / 2)
    * min (generalPureCount m p q b (2 * m * p * q) i) (generalPureCount m p q b (2 * m * p * q) k)

/-- The general-width ordinary certificate for the split cyclic witness. -/
theorem generalCyclicOrdinarySplit_certificate (n p q b : ℕ)
    (leftBundles : 0 < p) (rightBundles : 0 < q) {i j k : ℕ}
    (orders : i < j ∧ j < k)
    (lower : (n + 1) * p ≤ i ∧ b * ((n + 1) * q) ≤ i)
    (upper : k ≤ (n + 1) * p + 2 * (n + 1) * p * q)
    (checked : generalOrdinarySplitComparison (n + 1) p q b i j k) :
    let a := (dominationPolynomial (cyclicSplitGraph (n + 1) p q b) true).coeff
    a j < min (a i) (a k) := by
  classical
  let m := n + 1
  let C := 2 * m * p * q
  let free := C / 2
  let V := CyclicVariable m p q b
  let G := cyclicSplitGraph m p q b
  let L : Finset V → Prop := cyclicPureLeft
  let R : Finset V → Prop := cyclicPureRight
  let extra := (univ : Finset (Finset V)).filter (fun s => ¬ L s ∧ ¬ R s)
  let f (s : Finset V) := (forcedClauses cyclicNeighborhood s).card
  let weight (s : Finset V) : ℕ[X] := X ^ (s.card + f s) * (1 + X) ^ (C - f s)
  let residual := ∑ s ∈ extra, weight s
  let l := rankPolynomial L
  let r := rankPolynomial R
  let overlap := rankPolynomial (fun s => L s ∧ R s)
  let bin : ℕ[X] := (1 + X) ^ C
  have mainWeight : dominationPolynomial G true = ∑ s : Finset V, weight s := by
    change dominationPolynomial (splitClauseGraph
      (cyclicNeighborhood (m := m) (p := p) (q := q) (b := b))) true = _
    rw [ordinaryDominationPolynomial_splitClauseGraph _
      (cyclicNeighborhood_covers leftBundles rightBundles)]
    have count : Fintype.card (CyclicClause m p q) = C := by
      simp [C, CyclicClause, Fintype.card_prod]
      ring
    rw [count]
  have clear_weight (U : Finset V → Prop) [DecidablePred U]
      (valid : ∀ s, U s → satisfiesClauses cyclicNeighborhood s) :
      (∑ s ∈ univ.filter U, weight s) = rankPolynomial U * bin := by
    rw [rankPolynomial, sum_mul]
    refine sum_congr rfl fun s hs => ?_
    have none : forcedClauses cyclicNeighborhood s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨v, hv, hn⟩ := valid s (mem_filter.mp hs).2 c
      exact disjoint_left.mp (mem_filter.mp hc).2 hv hn
    simp [weight, f, none, bin]
  have part : dominationPolynomial G true + overlap * bin = l * bin + r * bin + residual := by
    rw [mainWeight, ← clear_weight (fun s => L s ∧ R s) (fun _ h => cyclicPureLeft_valid h.1),
      ← clear_weight L (fun _ h => cyclicPureLeft_valid h),
      ← clear_weight R (fun _ h => cyclicPureRight_valid h)]
    simp only [residual, extra, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases hL : L s <;> by_cases hR : R s <;> simp [hL, hR]
  have evalL : l.eval 1 = 2 ^ (b * (m * q)) := by
    rw [show l = _ from rankPolynomial_cyclicPureLeft_general m p q b]
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, one_pow, one_mul]
  have evalR : r.eval 1 = 2 ^ (m * p) * (2 ^ b - 1) ^ (m * q) := by
    rw [show r = _ from rankPolynomial_cyclicPureRight_general m p q b]
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, one_mul,
      eval_rankPolynomial_nonempty_fin]
  have evalOverlap : overlap.eval 1 = (2 ^ b - 1) ^ (m * q) := by
    rw [show overlap = _ from rankPolynomial_cyclicPureOverlap_general m p q b]
    simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, one_pow, one_mul,
      eval_rankPolynomial_nonempty_fin]
  have evalBin : bin.eval 1 = 2 ^ C := by simp [bin, eval_pow, eval_add]
  have evalResidual : residual.eval 1 = generalOrdinaryResidualCount m p q b := by
    have mass := congrArg (Polynomial.eval 1) part
    simp only [eval_add, eval_mul, evalL, evalR, evalBin, evalOverlap] at mass
    change (dominationPolynomial (cyclicSplitGraph (n + 1) p q b) true).eval 1 + _ = _ at mass
    rw [eval_ordinaryDominationPolynomial_cyclicSplit n p q b leftBundles rightBundles] at mass
    dsimp only [generalOrdinaryResidualCount]
    rw [Nat.add_mul (2 ^ (b * (m * q))) (2 ^ (m * p) * (2 ^ b - 1) ^ (m * q)) (2 ^ C)]
    exact Nat.eq_sub_of_add_eq' mass.symm
  have countExtra : extra.card ≤ 2 ^ (m * (p + b * q)) := by
    have count : Fintype.card V = m * (p + b * q) := by
      simp [V, CyclicVariable, Fintype.card_sum, Fintype.card_prod]
      ring
    have bound := card_le_univ extra
    rwa [Fintype.card_finset, count] at bound
  have middle := coeff_variable_binomial_le extra (fun s => s.card + f s) (fun s => C - f s) free j
  change 2 ^ free * residual.coeff j ≤ _ at middle
  rw [evalResidual] at middle
  have middle' := middle.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (2 ^ free * 2 ^ free)
    countExtra) _)
  have compare (u : ℕ) (lo : i ≤ u) (hi : u ≤ k) :
      2 ^ free * (dominationPolynomial G true).coeff u + 2 ^ free * (overlap * bin).coeff u =
      2 ^ free * generalPureCount m p q b C u + 2 ^ free * residual.coeff u := by
    have rank := congrArg (fun P : ℕ[X] => P.coeff u) part
    simp only [coeff_add] at rank
    have pure : (l * bin).coeff u + (r * bin).coeff u = generalPureCount m p q b C u := by
      rw [generalPureCount_eq m p q b C u (lower.1.trans lo) (hi.trans upper),
        show l = _ from rankPolynomial_cyclicPureLeft_general m p q b,
        show r = _ from rankPolynomial_cyclicPureRight_general m p q b,
        show ((1 + X : ℕ[X]) ^ (m * p)
            * (rankPolynomial (fun s : Finset (Fin b) => s.Nonempty)) ^ (m * q)) * bin
          = ((rankPolynomial (fun s : Finset (Fin b) => s.Nonempty)) ^ (m * q))
            * (1 + X) ^ (m * p) * bin from by ring]
    have scaled := congrArg (fun x => 2 ^ free * x) rank
    rwa [pure, Nat.mul_add, Nat.mul_add] at scaled
  have overlap_bound (u : ℕ) := coeff_mul_binomial_le overlap C u
  change 2 ^ free * generalPureCount m p q b C j +
      free.choose (free / 2) * generalOrdinaryResidualCount m p q b +
      2 ^ (m * (p + b * q)) * (2 ^ free * 2 ^ free)
        + 2 ^ free * ((2 ^ b - 1) ^ (m * q) * C.choose (C / 2)) <
    2 ^ free * min (generalPureCount m p q b C i) (generalPureCount m p q b C k) at checked
  rw [mul_min] at checked
  obtain ⟨left, right⟩ := lt_min_iff.mp checked
  have midpoint := compare j orders.1.le orders.2.le
  change (dominationPolynomial G true).coeff j < min
    ((dominationPolynomial G true).coeff i) ((dominationPolynomial G true).coeff k)
  refine lt_min ?_ ?_
  · have first := compare i le_rfl (orders.1.trans orders.2).le
    have overlapFirst := Nat.mul_le_mul_left (2 ^ free) (overlap_bound i)
    change 2 ^ free * (overlap * bin).coeff i ≤ _ at overlapFirst
    rw [evalOverlap] at overlapFirst
    exact (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ free)).mp (by omega)
  · have last := compare k (orders.1.trans orders.2).le le_rfl
    have overlapLast := Nat.mul_le_mul_left (2 ^ free) (overlap_bound k)
    change 2 ^ free * (overlap * bin).coeff k ≤ _ at overlapLast
    rw [evalOverlap] at overlapLast
    exact (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ free)).mp (by omega)

private theorem trace_pow_le_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℕ) (scale : ℕ)
    (bound : ∀ i j, A i j ≤ scale * B i j) (m : ℕ) :
    Matrix.trace (A^m) ≤ scale^m * Matrix.trace (B^m) := by
  have powers (r : ℕ) (i j : Fin d) : (A^r) i j ≤ scale^r * (B^r) i j := by
    induction r generalizing i j with
    | zero => simp
    | succ r ih =>
      rw [pow_succ A, pow_succ B, Matrix.mul_apply, Matrix.mul_apply, mul_sum]
      apply sum_le_sum
      intro k _
      calc
        _ ≤ (scale^r * (B^r) i k) * (scale * B k j) := Nat.mul_le_mul (ih i k) (bound k j)
        _ = _ := by rw [pow_succ scale]; ring
  unfold Matrix.trace
  rw [mul_sum]
  exact sum_le_sum fun i _ => powers m i i

private def widthTwoOrdinaryRoundedMatrix (p q shift : ℕ) : Matrix (Fin (p+1)) (Fin (p+1)) ℕ :=
  fun i j => cyclicOrdinaryCountMatrix p q 2 i j / 2^shift + 1

private def widthTwoOrdinaryResidualUpper (m p q shift : ℕ) : ℕ :=
  let C := 2*m*p*q
  2^(shift*m) * Matrix.trace (cachedNatMatrixPow (widthTwoOrdinaryRoundedMatrix p q shift) m) +
      3^(m*q) * 2^C - (4^(m*q) + 2^(m*p) * 3^(m*q)) * 2^C

private theorem widthTwoOrdinaryResidualCount_le (m p q shift : ℕ) :
    widthTwoOrdinaryResidualCount m p q ≤ widthTwoOrdinaryResidualUpper m p q shift := by
  dsimp only [widthTwoOrdinaryResidualUpper, widthTwoOrdinaryResidualCount]
  rw [cachedNatMatrixPow_eq, pow_mul (2 : ℕ) shift m]
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  exact trace_pow_le_mul _ _ _ (fun i j => (Nat.lt_mul_div_succ
    (cyclicOrdinaryCountMatrix p q 2 i j) (by positivity : 0 < 2^shift)).le) _

private theorem widthTwoOrdinarySplitComparison_mono {m p q i j k u v : ℕ} (le : u ≤ v)
    (checked : widthTwoOrdinarySplitComparison m p q i j k v) :
    widthTwoOrdinarySplitComparison m p q i j k u := by
  dsimp only [widthTwoOrdinarySplitComparison] at checked ⊢
  have order := Nat.mul_le_mul_left ((2*m*p*q/2).choose (2*m*p*q/2/2)) le
  omega

private theorem degreeThreeOrdinaryIntegerComparisonUpper :
    widthTwoOrdinarySplitComparison 80 22 53 99300 99493 99790
      (widthTwoOrdinaryResidualUpper 80 22 53 2310) := by
  unfold widthTwoOrdinarySplitComparison
  native_decide

/-- The integer check uses the transfer matrix with each entry rounded up. -/
theorem degreeThreeOrdinaryIntegerComparison :
    widthTwoOrdinarySplitComparison 80 22 53 99300 99493 99790
      (widthTwoOrdinaryResidualCount 80 22 53) :=
  widthTwoOrdinarySplitComparison_mono (widthTwoOrdinaryResidualCount_le 80 22 53 2310)
    degreeThreeOrdinaryIntegerComparisonUpper

/-- The split ordinary witness has the strict valley at the published ranks. -/
theorem degreeThreeOrdinarySplit_strictValley :
    let a := (dominationPolynomial (cyclicSplitGraph (79+1) 22 53 2) true).coeff
    a 99493 < min (a 99300) (a 99790) :=
  @widthTwoCyclicOrdinarySplit_certificate 79 22 53 (by omega) (by omega) 99300 99493 99790
    (by omega) (by omega) (by omega) degreeThreeOrdinaryIntegerComparison

theorem degreeThreeOrdinarySplit_nonunimodal :
    ¬ UnimodalThrough (dominationPolynomial (cyclicSplitGraph (79+1) 22 53 2) true).coeff
      196800 :=
  not_unimodalThrough_of_strictValley (by omega) (by omega) (by omega)
    degreeThreeOrdinarySplit_strictValley

theorem degreeThreeOrdinarySplit_certificate :
    let G := cyclicSplitGraph (79+1) 22 53 2
    G.Connected ∧ HasMinimumDegree G 3 ∧
      Fintype.card (CyclicVariable (79+1) 22 53 2 ⊕ CyclicClause (79+1) 22 53) = 196800 ∧
      ¬ UnimodalThrough (dominationPolynomial G true).coeff 196800 :=
  ⟨cyclicSplit_connected (by omega) (by omega),
    cyclicSplit_minDegree (by omega) (by omega) (by omega),
    (cyclicSplit_order _ _ _ _).trans (by omega), degreeThreeOrdinarySplit_nonunimodal⟩

end DominationUnimodality
