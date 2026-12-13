module

public import DominationUnimodality.ClauseCounts

/-! Exact ordinary-domination corrections at the two anchor cases. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

variable {V C A P : Type*} [Fintype V] [Fintype C] [Fintype A] [Fintype P]
variable [DecidableEq V] [DecidableEq C] [DecidableEq A] [DecidableEq P]

/-- The reference choices select an anchor and every unhit clause. -/
def ordinaryAnchorReference (N : C → Finset V) (s : Finset ((V ⊕ P) ⊕ (C ⊕ A))) : Prop :=
  forcedClauses N s.toLeft.toLeft ⊆ s.toRight.toLeft ∧ s.toRight.toRight.Nonempty

/-- With no variable or dummy selected, a proper anchor subset leaves an
unselected anchor undominated. -/
def ordinaryAnchorDiscard (N : C → Finset V) (s : Finset ((V ⊕ P) ⊕ (C ⊕ A))) : Prop :=
  ordinaryAnchorReference N s ∧ s.toRight.toRight ≠ univ ∧ s.toLeft = ∅

/-- Without an anchor, the dummies are forced, and all unselected variables
must have a selected clause neighbor. -/
def ordinaryAnchorFree (N : C → Finset V) (s : Finset ((V ⊕ P) ⊕ (C ⊕ A))) : Prop :=
  forcedClauses N s.toLeft.toLeft ⊆ s.toRight.toLeft ∧
    s.toRight.toRight = ∅ ∧ s.toLeft.toRight = univ ∧
      ∀ v, v ∈ s.toLeft.toLeft ∨ ∃ c ∈ s.toRight.toLeft, v ∈ N c

instance (N : C → Finset V) : DecidablePred (ordinaryAnchorReference (P:=P) (A:=A) N) :=
  fun s => inferInstanceAs (Decidable
    (forcedClauses N s.toLeft.toLeft ⊆ s.toRight.toLeft ∧ s.toRight.toRight.Nonempty))

instance (N : C → Finset V) : DecidablePred (ordinaryAnchorDiscard (P:=P) (A:=A) N) :=
  fun s => inferInstanceAs (Decidable (ordinaryAnchorReference N s ∧ s.toRight.toRight ≠ univ ∧ s.toLeft = ∅))

instance (N : C → Finset V) : DecidablePred (ordinaryAnchorFree (P:=P) (A:=A) N) :=
  fun s => inferInstanceAs (Decidable (forcedClauses N s.toLeft.toLeft ⊆ s.toRight.toLeft ∧
    s.toRight.toRight = ∅ ∧ s.toLeft.toRight = univ ∧
      ∀ v, v ∈ s.toLeft.toLeft ∨ ∃ c ∈ s.toRight.toLeft, v ∈ N c))

omit [Fintype V] [DecidableEq C] in
theorem forcedClauses_subset_iff (N : C → Finset V) (S : Finset V) (T : Finset C) :
    forcedClauses N S ⊆ T ↔ ∀ c, c ∈ T ∨ ∃ v ∈ S, v ∈ N c := by
  constructor
  · intro sub c
    by_cases empty : Disjoint S (N c)
    · exact Or.inl (sub (mem_filter.mpr ⟨mem_univ c, empty⟩))
    · exact Or.inr (not_disjoint_iff.mp empty)
  · intro rule c hc
    exact (rule c).resolve_right (fun ⟨v, hv, hvc⟩ => disjoint_left.mp (mem_filter.mp hc).2 hv hvc)

/-- A subtraction-free identity for the ordinary bipartite realization.
The exact discarded and anchor-free contributions are counted at every rank. -/
theorem ordinaryDominationPolynomial_anchorCorrections [Nonempty P] (N : C → Finset V) :
    dominationPolynomial (anchoredClauseGraph (P:=P) (A:=A) N) true +
        rankPolynomial (ordinaryAnchorDiscard (P:=P) (A:=A) N) =
      rankPolynomial (ordinaryAnchorReference (P:=P) (A:=A) N) +
        rankPolynomial (ordinaryAnchorFree (P:=P) (A:=A) N) := by
  classical
  unfold dominationPolynomial
  simp only [rankPolynomial, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  have eq := (ordinary_anchoredClause_iff N s).trans
    (and_congr (forcedClauses_subset_iff N s.toLeft.toLeft s.toRight.toLeft).symm Iff.rfl)
  rw [if_congr eq rfl rfl]
  by_cases clause : forcedClauses N s.toLeft.toLeft ⊆ s.toRight.toLeft
  · by_cases anchor : s.toRight.toRight.Nonempty
    · have emptyFalse : s.toRight.toRight ≠ ∅ := nonempty_iff_ne_empty.mp anchor
      by_cases all : s.toRight.toRight = univ
      · have nonempty : (univ : Finset A).Nonempty := all ▸ anchor
        have nonempty' := nonempty_iff_ne_empty.mp nonempty
        simp [ordinaryAnchorDiscard, ordinaryAnchorReference, ordinaryAnchorFree, clause,
          all, nonempty, nonempty']
      · by_cases left : s.toLeft = ∅
        · simp [ordinaryAnchorDiscard, ordinaryAnchorReference, ordinaryAnchorFree, anchor,
            all, emptyFalse, left]
        · simp [ordinaryAnchorDiscard, ordinaryAnchorReference, ordinaryAnchorFree, clause, anchor,
            all, emptyFalse, left, nonempty_iff_ne_empty]
    · simp [ordinaryAnchorDiscard, ordinaryAnchorReference, ordinaryAnchorFree, clause,
        not_nonempty_iff_eq_empty.mp anchor]
  · simp [ordinaryAnchorDiscard, ordinaryAnchorReference, ordinaryAnchorFree, clause]

omit [Fintype V] [Fintype P] [DecidableEq C] [DecidableEq A] in
/-- With an empty left part, all clauses are forced and the discarded
anchor set may be any proper nonempty subset. -/
theorem ordinaryAnchorDiscard_iff (N : C → Finset V) (s : Finset ((V ⊕ P) ⊕ (C ⊕ A))) :
    ordinaryAnchorDiscard N s ↔ s.toLeft = ∅ ∧ s.toRight.toLeft = univ ∧
      s.toRight.toRight.Nonempty ∧ s.toRight.toRight ≠ univ := by
  have forces (h : s.toLeft = ∅) : forcedClauses N s.toLeft.toLeft = univ := by
    have empty : s.toLeft.toLeft = ∅ := by
      rw [h]
      ext v
      simp [mem_toLeft]
    simp [empty, forcedClauses]
  by_cases h : s.toLeft = ∅
  · rw [ordinaryAnchorDiscard, ordinaryAnchorReference, forces h]
    simp [h, and_comm, and_left_comm, and_assoc]
  · simp [ordinaryAnchorDiscard, h]

private theorem rankPolynomial_only_empty {α : Type*} [Fintype α] [DecidableEq α] :
    rankPolynomial (fun s : Finset α => s = ∅) = 1 := by
  unfold rankPolynomial
  have only : (univ : Finset (Finset α)).filter (fun s => s = ∅) = {∅} := by
    ext s
    simp
  simp [only]

private theorem rankPolynomial_only_full {α : Type*} [Fintype α] [DecidableEq α] :
    rankPolynomial (fun s : Finset α => s = univ) = X^(Fintype.card α) := by
  unfold rankPolynomial
  have only : (univ : Finset (Finset α)).filter (fun s => s = univ) = {univ} := by
    ext s
    simp
  simp [only]

theorem rankPolynomial_ordinaryAnchorDiscard (N : C → Finset V) :
    rankPolynomial (ordinaryAnchorDiscard (P:=P) (A:=A) N) =
      X^(Fintype.card C) * rankPolynomial (fun s : Finset A => s.Nonempty ∧ s ≠ univ) := by
  rw [rankPolynomial_congr _ _ (ordinaryAnchorDiscard_iff N),
    rankPolynomial_sum_product (fun s : Finset (V ⊕ P) => s = ∅)
      (fun t : Finset (C ⊕ A) => t.toLeft = univ ∧ t.toRight.Nonempty ∧ t.toRight ≠ univ),
    rankPolynomial_sum_product (fun s : Finset C => s = univ)
      (fun t : Finset A => t.Nonempty ∧ t ≠ univ),
    rankPolynomial_only_empty, rankPolynomial_only_full, one_mul]

/-- The proper nonempty anchor choices, the empty choice, and the full
choice have the complete anchor-set polynomial. -/
theorem rankPolynomial_anchor_proper_add [Nonempty A] :
    rankPolynomial (fun s : Finset A => s.Nonempty ∧ s ≠ univ) + 1 + X^(Fintype.card A) =
      (1+X : ℕ[X])^(Fintype.card A) := by
  have factor :
      rankPolynomial (fun s : Finset A => s.Nonempty ∧ s ≠ univ) +
        rankPolynomial (fun s : Finset A => s = ∅) +
        rankPolynomial (fun s : Finset A => s = univ) = rankPolynomial (fun _ : Finset A => True) := by
    classical
    simp only [rankPolynomial, sum_filter, ← sum_add_distrib, ite_true]
    apply sum_congr rfl
    intro s _
    by_cases full : s = univ
    · subst s
      simp [univ_nonempty.ne_empty]
    · have notFull := Ne.symm (univ_nonempty.ne_empty (s := (univ : Finset A)))
      by_cases empty : s = ∅ <;> simp [full, empty, nonempty_iff_ne_empty, notFull]
  rwa [rankPolynomial_only_empty, rankPolynomial_only_full, rankPolynomial_all] at factor

end DominationUnimodality
