module

public import DominationUnimodality.AnchorCorrection
public import DominationUnimodality.LowerWindows
public import DominationUnimodality.ExpanderHardValley
public import DominationUnimodality.SoftPhases

/-! Comparison of the reference phases with the ordinary domination counts. -/

@[expose] public section

open Finset Polynomial

namespace DominationUnimodality

/-- If two phases survive a correction, it suffices that each was at least
five twelfths of the reference family and that the correction grows its size
by a factor of at most 32/31. -/
theorem dominationPolynomial_valley_of_reference_phase_counts
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reference low high : Finset (Finset V))
    (μ ν : ℝ) (nonneg : 0 ≤ μ) (large : 64 ≤ ν - μ)
    (lowValid : ∀ s ∈ low, hits (neighborhoodFamily G true) s)
    (highValid : ∀ s ∈ high, hits (neighborhoodFamily G true) s)
    (inflation : 31 * (univ.filter (hits (neighborhoodFamily G true))).card ≤
      32 * reference.card)
    (low_mass : 5 * reference.card ≤ 12 * low.card)
    (high_mass : 5 * reference.card ≤ 12 * high.card)
    (low_window : 7 * low.card ≤ 8 * (low.filter fun s => s.card ∈ lowerWindow μ (ν-μ)).card)
    (high_window : 7 * high.card ≤ 8 * (high.filter fun s => s.card ∈ lowerWindow ν (ν-μ)).card) :
    ∃ i j k, i < j ∧ j < k ∧
      (dominationPolynomial G true).coeff j <
        min ((dominationPolynomial G true).coeff i) ((dominationPolynomial G true).coeff k) := by
  have present : ∃ s, hits (neighborhoodFamily G true) s := by
    refine ⟨univ, (hits_neighborhoodFamily_iff G true univ).mpr ?_⟩
    intro v
    exact ⟨v, mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
  exact dominationPolynomial_valley_of_phase_counts G true low high μ ν nonneg large
    lowValid highValid present (by omega) (by omega) low_window high_window

variable {V C P A : Type*} [Fintype V] [Fintype C] [Fintype P] [Fintype A]
  [DecidableEq V] [DecidableEq C] [DecidableEq P] [DecidableEq A]

/-- Put the original variable vertices into the clique, with the padding
vertices outside every clause neighborhood. -/
def splitPaddingNeighborhood (N : C → Finset V) (c : C) : Finset (V ⊕ P) :=
  (N c).map Function.Embedding.inl

/-- Select each clause whose neighborhood has no selected original variable. -/
def ordinarySplitReference (N : C → Finset V) (s : Finset ((V ⊕ P) ⊕ C)) : Prop :=
  forcedClauses N s.toLeft.toLeft ⊆ s.toRight

instance (N : C → Finset V) : DecidablePred (ordinarySplitReference (P := P) N) :=
  fun s => inferInstanceAs (Decidable (forcedClauses N s.toLeft.toLeft ⊆ s.toRight))

theorem ordinarySplitReference_of_hits (N : C → Finset V) (s : Finset ((V ⊕ P) ⊕ C))
    (valid : hits (neighborhoodFamily (splitClauseGraph (splitPaddingNeighborhood (P := P) N)) true)
      s) :
    ordinarySplitReference N s := by
  apply (forcedClauses_subset_iff N s.toLeft.toLeft s.toRight).mpr
  intro c
  obtain ⟨w, chosen, edge⟩ := (hits_neighborhoodFamily_iff _ true s).mp valid (Sum.inr c)
  cases w with
  | inl w =>
    have mem : w ∈ splitPaddingNeighborhood (P := P) N c :=
      edge.resolve_right (by simp)
    obtain ⟨v, hv, eq⟩ := mem_map.mp mem
    subst w
    exact Or.inr ⟨v, mem_toLeft.mpr (mem_toLeft.mpr chosen), hv⟩
  | inr w =>
    have eq : w = c := by simpa [splitClauseGraph] using edge
    exact Or.inl (mem_toRight.mpr (eq ▸ chosen))

theorem hits_of_ordinarySplitReference_of_nonempty_left
    (N : C → Finset V) (s : Finset ((V ⊕ P) ⊕ C))
    (ref : ordinarySplitReference N s) (hasLeft : s.toLeft.Nonempty) :
    hits (neighborhoodFamily (splitClauseGraph (splitPaddingNeighborhood (P := P) N)) true) s := by
  rw [hits_neighborhoodFamily_iff]
  simp only [true_and]
  intro vertex
  cases vertex with
  | inr c =>
    obtain here | ⟨v, hv, inClause⟩ := (forcedClauses_subset_iff N _ _).mp ref c
    · exact ⟨Sum.inr c, mem_toRight.mp here, Or.inr rfl⟩
    · exact ⟨Sum.inl (Sum.inl v), mem_toLeft.mp (mem_toLeft.mp hv),
        Or.inl (mem_map.mpr ⟨v, inClause, rfl⟩)⟩
  | inl w =>
    obtain ⟨v, hv⟩ := hasLeft
    refine ⟨Sum.inl v, mem_toLeft.mp hv, ?_⟩
    by_cases eq : w = v
    · exact Or.inr (congrArg Sum.inl eq.symm)
    · exact Or.inl eq

theorem hits_of_ordinarySplitReference (N : C → Finset V) (s : Finset ((V ⊕ P) ⊕ C))
    (ref : ordinarySplitReference N s) (hasVariable : s.toLeft.toLeft.Nonempty) :
    hits (neighborhoodFamily (splitClauseGraph (splitPaddingNeighborhood (P := P) N)) true) s := by
  obtain ⟨v, hv⟩ := hasVariable
  exact hits_of_ordinarySplitReference_of_nonempty_left N s ref ⟨Sum.inl v, mem_toLeft.mp hv⟩

theorem hits_paddedSplit_iff [Nonempty P] (N : C → Finset V) (s : Finset ((V ⊕ P) ⊕ C)) :
    hits (neighborhoodFamily (splitClauseGraph (splitPaddingNeighborhood (P := P) N)) true) s ↔
      ordinarySplitReference N s ∧ s.toLeft.Nonempty := by
  constructor
  · intro valid
    refine ⟨ordinarySplitReference_of_hits N s valid, ?_⟩
    obtain ⟨p⟩ := ‹Nonempty P›
    obtain ⟨w, hw, adj⟩ := (hits_neighborhoodFamily_iff _ true s).mp valid (Sum.inl (Sum.inr p))
    cases w with
    | inl v => exact ⟨v, mem_toLeft.mpr hw⟩
    | inr c => simp [splitClauseGraph, splitPaddingNeighborhood] at adj
  · exact fun ⟨ref, hasLeft⟩ => hits_of_ordinarySplitReference_of_nonempty_left N s ref hasLeft

/-- For nonempty padding, the split reference family has one extra selection.
It selects every clause and no vertex of the clique. -/
theorem ordinaryDominationPolynomial_paddedSplit_correction [Nonempty P] (N : C → Finset V) :
    dominationPolynomial (splitClauseGraph (splitPaddingNeighborhood (P := P) N)) true +
      (X : ℕ[X]) ^ Fintype.card C = rankPolynomial (ordinarySplitReference (P := P) N) := by
  classical
  let onlyClauses : Finset ((V ⊕ P) ⊕ C) := (∅ : Finset (V ⊕ P)).disjSum univ
  have extra (s : Finset ((V ⊕ P) ⊕ C)) :
      ordinarySplitReference N s ∧ ¬ s.toLeft.Nonempty ↔ s = onlyClauses := by
    dsimp only [onlyClauses]
    rw [not_nonempty_iff_eq_empty, eq_disjSum_iff]
    constructor
    · rintro ⟨ref, empty⟩
      refine ⟨empty, eq_univ_of_forall ?_⟩
      intro c
      obtain here | ⟨v, hv, _⟩ := (forcedClauses_subset_iff N _ _).mp ref c
      · exact here
      · simp [empty] at hv
    · rintro ⟨empty, all⟩
      exact ⟨by simp [ordinarySplitReference, all], empty⟩
  have extraRank : rankPolynomial (fun s => s = onlyClauses) = (X : ℕ[X]) ^ Fintype.card C := by
    rw [rankPolynomial]
    have pure : univ.filter (fun s => s = onlyClauses) = {onlyClauses} := by ext s; simp
    rw [pure, sum_singleton]
    simp [onlyClauses]
  unfold dominationPolynomial
  rw [← extraRank, rankPolynomial_congr _ _ (hits_paddedSplit_iff N)]
  unfold rankPolynomial
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [if_congr (extra s).symm rfl rfl]
  by_cases ref : ordinarySplitReference N s <;> by_cases left : s.toLeft.Nonempty <;>
    simp [ref, left]


theorem card_ordinarySplit_le_reference (N : C → Finset V) :
    (univ.filter
      (hits (neighborhoodFamily (splitClauseGraph (splitPaddingNeighborhood (P := P) N)) true))).card ≤
      (univ.filter (ordinarySplitReference (P := P) N)).card := by
  apply card_le_card
  intro s hs
  exact mem_filter.mpr ⟨mem_univ _, ordinarySplitReference_of_hits N s (mem_filter.mp hs).2⟩

theorem hits_of_ordinaryAnchorReference [Nonempty P] (N : C → Finset V)
    (s : Finset ((V ⊕ P) ⊕ (C ⊕ A))) (ref : ordinaryAnchorReference N s)
    (hasVariable : s.toLeft.toLeft.Nonempty) :
    hits (neighborhoodFamily (anchoredClauseGraph N) true) s := by
  obtain ⟨v, hv⟩ := hasVariable
  exact (ordinary_anchoredClause_iff N s).mpr
    ⟨(forcedClauses_subset_iff N _ _).mp ref.1,
      Or.inl ⟨ref.2, Or.inr ⟨Sum.inl v, mem_toLeft.mp hv⟩⟩⟩

/-- Removing at most one in 32 anchor-free selections leaves valid selections
in the reference family when there are five or more anchors. -/
theorem card_ordinaryAnchor_le_reference [Nonempty P] (N : C → Finset V)
    (enoughAnchors : 5 ≤ Fintype.card A) :
    31 * (univ.filter
      (hits (neighborhoodFamily (anchoredClauseGraph (P := P) (A := A) N) true))).card ≤
      32 * (univ.filter (ordinaryAnchorReference (P := P) (A := A) N)).card := by
  let graph := anchoredClauseGraph (P := P) (A := A) N
  let valid := hits (neighborhoodFamily graph true)
  let all := univ.filter valid
  let embedding : A ↪ (V ⊕ P) ⊕ (C ⊕ A) :=
    Function.Embedding.inr.trans Function.Embedding.inr
  let anchors := univ.map embedding
  let noAnchor := all.filter (fun s => Disjoint s anchors)
  let withAnchor := all.filter (fun s => ¬ Disjoint s anchors)
  have free := card_anchorFree_le anchors valid (hits_monotone _)
  have hfree : 2 ^ Fintype.card A * noAnchor.card ≤ all.card := by
    simpa [noAnchor, all, anchors, filter_filter] using free
  have power : 32 ≤ 2 ^ Fintype.card A := by
    simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) enoughAnchors
  have rare : 32 * noAnchor.card ≤ all.card :=
    (Nat.mul_le_mul_right _ power).trans hfree
  have partition : noAnchor.card + withAnchor.card = all.card :=
    card_filter_add_card_filter_not (s := all) (fun s => Disjoint s anchors)
  have ref : withAnchor ⊆ univ.filter (ordinaryAnchorReference (P := P) (A := A) N) := by
    intro s hs
    obtain ⟨sValid, sAnchor⟩ := mem_filter.mp hs
    obtain ⟨anchor, chosen, isAnchor⟩ := not_disjoint_iff.mp sAnchor
    obtain ⟨a, _, eq⟩ := mem_map.mp isAnchor
    have nested : Sum.inr (Sum.inr a) ∈ s := by simpa [embedding, ← eq] using chosen
    have clauses := ((ordinary_anchoredClause_iff N s).mp (mem_filter.mp sValid).2).1
    exact mem_filter.mpr ⟨mem_univ _, (forcedClauses_subset_iff N _ _).mpr clauses,
      ⟨a, mem_toRight.mpr (mem_toRight.mpr nested)⟩⟩
  have sub := card_le_card ref
  change 31 * all.card ≤ _
  omega

/-- A strict valley in the ordinary polynomial lies within the graph's order. -/
theorem ordinary_not_unimodalThrough_of_valley {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (valley : ∃ i j k, i < j ∧ j < k ∧
      (dominationPolynomial G true).coeff j <
        min ((dominationPolynomial G true).coeff i) ((dominationPolynomial G true).coeff k)) :
    ¬ UnimodalThrough (dominationPolynomial G true).coeff (Fintype.card W) := by
  obtain ⟨i, j, k, ij, jk, strict⟩ := valley
  apply not_unimodalThrough_of_strictValley ij jk _ strict
  have positive : 0 < (dominationPolynomial G true).coeff k :=
    lt_of_le_of_lt (Nat.zero_le _) (lt_min_iff.mp strict).2
  rw [dominationPolynomial_coeff, rankCount] at positive
  obtain ⟨s, hs⟩ := card_pos.mp positive
  have size := (mem_powersetCard.mp ((mem_filter.mp hs).1 : s ∈ univ.powersetCard k)).2
  simpa [← size] using (card_le_univ s)

/-- The two reference phases remain valid in the split realization if each
selection in either phase selects an original variable. -/
theorem ordinarySplit_not_unimodal_of_reference_phases (N : C → Finset V)
    (low high : Finset (Finset ((V ⊕ P) ⊕ C)))
    (μ ν : ℝ) (nonneg : 0 ≤ μ) (large : 64 ≤ ν - μ)
    (lowValid : ∀ s ∈ low, ordinarySplitReference N s ∧ s.toLeft.toLeft.Nonempty)
    (highValid : ∀ s ∈ high, ordinarySplitReference N s ∧ s.toLeft.toLeft.Nonempty)
    (low_mass : 5 * (univ.filter (ordinarySplitReference (P := P) N)).card ≤ 12 * low.card)
    (high_mass : 5 * (univ.filter (ordinarySplitReference (P := P) N)).card ≤ 12 * high.card)
    (low_window : 7 * low.card ≤ 8 * (low.filter fun s => s.card ∈ lowerWindow μ (ν-μ)).card)
    (high_window : 7 * high.card ≤ 8 * (high.filter fun s => s.card ∈ lowerWindow ν (ν-μ)).card) :
    ¬ UnimodalThrough
      (dominationPolynomial (splitClauseGraph (splitPaddingNeighborhood (P := P) N)) true).coeff
      (Fintype.card ((V ⊕ P) ⊕ C)) := by
  apply ordinary_not_unimodalThrough_of_valley
  exact dominationPolynomial_valley_of_reference_phase_counts _
    (univ.filter (ordinarySplitReference (P := P) N)) low high μ ν nonneg large
    (fun s hs => hits_of_ordinarySplitReference N s (lowValid s hs).1 (lowValid s hs).2)
    (fun s hs => hits_of_ordinarySplitReference N s (highValid s hs).1 (highValid s hs).2)
    (by have bound := card_ordinarySplit_le_reference (P := P) N; omega)
    low_mass high_mass low_window high_window

/-- The two reference phases remain valid in the bipartite realization
if each selects an original variable. The anchor-free choices only change
the total count by a factor of at most 32/31. -/
theorem ordinaryAnchor_not_unimodal_of_reference_phases [Nonempty P] (N : C → Finset V)
    (enoughAnchors : 5 ≤ Fintype.card A)
    (low high : Finset (Finset ((V ⊕ P) ⊕ (C ⊕ A))))
    (μ ν : ℝ) (nonneg : 0 ≤ μ) (large : 64 ≤ ν - μ)
    (lowValid : ∀ s ∈ low, ordinaryAnchorReference N s ∧ s.toLeft.toLeft.Nonempty)
    (highValid : ∀ s ∈ high, ordinaryAnchorReference N s ∧ s.toLeft.toLeft.Nonempty)
    (low_mass : 5 * (univ.filter (ordinaryAnchorReference (P := P) (A := A) N)).card ≤ 12 * low.card)
    (high_mass : 5 * (univ.filter (ordinaryAnchorReference (P := P) (A := A) N)).card ≤ 12 * high.card)
    (low_window : 7 * low.card ≤ 8 * (low.filter fun s => s.card ∈ lowerWindow μ (ν-μ)).card)
    (high_window : 7 * high.card ≤ 8 * (high.filter fun s => s.card ∈ lowerWindow ν (ν-μ)).card) :
    ¬ UnimodalThrough (dominationPolynomial (anchoredClauseGraph (P := P) (A := A) N) true).coeff
      (Fintype.card ((V ⊕ P) ⊕ (C ⊕ A))) := by
  apply ordinary_not_unimodalThrough_of_valley
  exact dominationPolynomial_valley_of_reference_phase_counts _
    (univ.filter (ordinaryAnchorReference (P := P) (A := A) N)) low high μ ν nonneg large
    (fun s hs => hits_of_ordinaryAnchorReference N s (lowValid s hs).1 (lowValid s hs).2)
    (fun s hs => hits_of_ordinaryAnchorReference N s (highValid s hs).1 (highValid s hs).2)
    (card_ordinaryAnchor_le_reference (P := P) N enoughAnchors)
    low_mass high_mass low_window high_window

section EmptyVariables

variable {m a b q : ℕ} {r : Fin m → ℕ}

/-- With no variable selected, every block of positive width is bad. -/
theorem expanderStatusOf_empty (q_pos : 0 < q) (r_pos : ∀ j, 0 < r j) :
    expanderStatusOf (∅ : Finset (ExpanderVariables m a b q r)) = univ := by
  apply eq_univ_of_forall
  intro v
  rw [expanderStatusOf, mem_disjSum]
  cases v with
  | inl i => exact Or.inl ⟨i, mem_filter.mpr ⟨mem_univ i, ⟨⟨0, q_pos⟩, by simp⟩⟩, rfl⟩
  | inr j => exact Or.inr ⟨j, mem_filter.mpr ⟨mem_univ j, ⟨⟨0, r_pos j⟩, by simp⟩⟩, rfl⟩

/-- Since the edges contain a matching, every block is defective when no
variable is selected. -/
theorem expanderDefectsInStatus_empty (edges : Finset ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)))
    (matching : ∀ i : Fin m, (Sum.inl i, Sum.inr i) ∈ edges)
    (q_pos : 0 < q) (r_pos : ∀ j, 0 < r j) :
    defectsInStatus edges (expanderStatusOf (∅ : Finset (ExpanderVariables m a b q r))) = univ := by
  rw [expanderStatusOf_empty q_pos r_pos]
  apply eq_univ_of_forall
  have edge (i : Fin m) : (Sum.inl i, Sum.inr i) ∈ internalEdges edges univ :=
    mem_filter.mpr ⟨matching i, mem_univ _, mem_univ _⟩
  intro v
  cases v with
  | inl i => exact mem_union_left _ (mem_image.mpr ⟨_, edge i, rfl⟩)
  | inr i => exact mem_union_right _ (mem_image.mpr ⟨_, edge i, rfl⟩)

/-- A light status keeps at least one selected variable in both graph realizations. -/
theorem expanderVariables_nonempty_of_light_status
    (edges : Finset ((Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)))
    (matching : ∀ i : Fin m, (Sum.inl i, Sum.inr i) ∈ edges)
    (q_pos : 0 < q) (r_pos : ∀ j, 0 < r j)
    (s : Finset (ExpanderVariables m a b q r))
    (light : (defectsInStatus edges (expanderStatusOf s)).card < m) :
    s.Nonempty := by
  by_contra no
  rw [not_nonempty_iff_eq_empty.mp no,
    expanderDefectsInStatus_empty edges matching q_pos r_pos, card_univ,
    Fintype.card_sum, Fintype.card_fin] at light
  omega

end EmptyVariables

end DominationUnimodality
