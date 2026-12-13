module

public import DominationUnimodality.ClauseGeometry
import Mathlib.Tactic.Ring

/-! The split and bipartite cyclic graphs used in the finite certificates. -/

@[expose] public section

open Finset

namespace DominationUnimodality

abbrev CyclicVariable (m p q b : ℕ) :=
  (Fin m × Fin p) ⊕ ((Fin m × Fin q) × Fin b)

abbrev CyclicClause (m p q : ℕ) := (Fin m × Fin q) × (Bool × Fin p)

/-- The index after i on the cycle. -/
def cyclicNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def rightBundleEmbedding {m p q b : ℕ} (i : Fin m × Fin q) :
    Fin b ↪ CyclicVariable m p q b where
  toFun j := Sum.inr (i, j)
  inj' _ _ eq := Prod.mk.inj (Sum.inr.inj eq) |>.2

/-- Each clause uses one left singleton and the entire matching right bundle.
The Boolean chooses the left block at index i or i+1. -/
def cyclicNeighborhood {m p q b : ℕ} (c : CyclicClause m p q) :
    Finset (CyclicVariable m p q b) :=
  insert (Sum.inl ((if c.2.1 then cyclicNext c.1.1 else c.1.1), c.2.2))
    (univ.map (rightBundleEmbedding c.1))

theorem cyclicNeighborhood_card {m p q b : ℕ} (c : CyclicClause m p q) :
    (cyclicNeighborhood (b := b) c).card = b + 1 := by
  rw [cyclicNeighborhood, card_insert_of_notMem]
  · simp
  · simp [rightBundleEmbedding, mem_map]

/-- The split graph used by the transfer-matrix certificate. -/
def cyclicSplitGraph (m p q b : ℕ) :
    SimpleGraph (CyclicVariable m p q b ⊕ CyclicClause m p q) :=
  splitClauseGraph cyclicNeighborhood

/-- The bipartite version has one dummy and b+1 anchors. -/
def cyclicBipartiteGraph (m p q b : ℕ) :
    SimpleGraph ((CyclicVariable m p q b ⊕ Fin 1) ⊕ (CyclicClause m p q ⊕ Fin (b+1))) :=
  anchoredClauseGraph cyclicNeighborhood

instance (m p q b : ℕ) : DecidableRel (cyclicSplitGraph m p q b).Adj :=
  inferInstanceAs (DecidableRel (splitClauseGraph cyclicNeighborhood).Adj)

instance (m p q b : ℕ) : DecidableRel (cyclicBipartiteGraph m p q b).Adj :=
  inferInstanceAs (DecidableRel (anchoredClauseGraph cyclicNeighborhood).Adj)

theorem cyclicSplit_order (m p q b : ℕ) :
    Fintype.card (CyclicVariable m p q b ⊕ CyclicClause m p q) =
      2 * m * p * q + m * (p + b * q) := by
  simp [CyclicVariable, CyclicClause, Fintype.card_sum, Fintype.card_prod]
  ring

theorem cyclicBipartite_order (m p q b : ℕ) :
    Fintype.card ((CyclicVariable m p q b ⊕ Fin 1) ⊕ (CyclicClause m p q ⊕ Fin (b+1))) =
      2 * m * p * q + m * (p + b * q) + b + 2 := by
  simp [CyclicVariable, CyclicClause, Fintype.card_sum, Fintype.card_prod]
  ring

theorem cyclicNeighborhood_covers {m p q b : ℕ} (hp : 0 < p) (hq : 0 < q)
    (v : CyclicVariable m p q b) : ∃ c : CyclicClause m p q, v ∈ cyclicNeighborhood c := by
  rcases v with (⟨i, a⟩ | ⟨⟨i, j⟩, k⟩)
  · refine ⟨((i, ⟨0, hq⟩), (false, a)), ?_⟩
    simp [cyclicNeighborhood]
  · refine ⟨((i, j), (false, ⟨0, hp⟩)), ?_⟩
    exact mem_insert_of_mem (mem_map.mpr ⟨k, mem_univ _, rfl⟩)

private theorem cyclicNeighborhood_nonempty {m p q b : ℕ} (c : CyclicClause m p q) :
    (cyclicNeighborhood (b := b) c).Nonempty := by
  rw [← card_pos, cyclicNeighborhood_card]
  omega

/-- Two distinct right blocks give disjoint clauses by using their own left blocks. -/
theorem cyclicNeighborhood_two_disjoint {m p q b : ℕ} (hm : 2 ≤ m) (hp : 0 < p) (hq : 0 < q) :
    ∃ c d : CyclicClause m p q, Disjoint (cyclicNeighborhood (b := b) c) (cyclicNeighborhood d) := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  let a : Fin p := ⟨0, hp⟩
  let k : Fin q := ⟨0, hq⟩
  refine ⟨((i, k), (false, a)), ((j, k), (false, a)), ?_⟩
  have distinct : i ≠ j := by intro eq; have h := congrArg Fin.val eq; simp [i, j] at h
  apply disjoint_left.mpr
  rintro (⟨v, a'⟩ | ⟨⟨v, k'⟩, r⟩) incl incr <;>
    simp [cyclicNeighborhood, rightBundleEmbedding, mem_map] at incl incr
  · exact distinct (incl.1.symm.trans incr.1)
  · obtain ⟨_, hLeft⟩ := incl
    obtain ⟨_, hRight⟩ := incr
    have ei : i = v := congrArg (fun w : (Fin m × Fin q) × Fin b => w.1.1) (Sum.inr.inj hLeft)
    have ej : j = v := congrArg (fun w : (Fin m × Fin q) × Fin b => w.1.1) (Sum.inr.inj hRight)
    exact distinct (ei.trans ej.symm)

theorem cyclicSplit_connected {m p q b : ℕ} (hm : 0 < m) (hp : 0 < p) :
    (cyclicSplitGraph m p q b).Connected :=
  splitClauseGraph_connected cyclicNeighborhood
    ⟨Sum.inl (⟨0, hm⟩, ⟨0, hp⟩)⟩ cyclicNeighborhood_nonempty

theorem cyclicBipartite_connected (m p q b : ℕ) :
    (cyclicBipartiteGraph m p q b).Connected :=
  anchoredClauseGraph_connected cyclicNeighborhood
    ⟨⟨0, Nat.succ_pos b⟩⟩ ⟨0⟩ cyclicNeighborhood_nonempty

private theorem cyclicVariables_large {m p q b : ℕ} (hm : 2 ≤ m) (hp : 0 < p) (hq : 0 < q) :
    b + 2 ≤ Fintype.card (CyclicVariable m p q b) := by
  simp only [CyclicVariable, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have first : 2 ≤ m * p := hm.trans (Nat.le_mul_of_pos_right _ hp)
  have second : b ≤ m * q * b := by
    conv_lhs => rw [← Nat.one_mul b]
    exact Nat.mul_le_mul_right b (Nat.mul_pos (by omega) hq)
  omega

theorem cyclicSplit_minDegree {m p q b : ℕ} (hm : 2 ≤ m) (hp : 0 < p) (hq : 0 < q) :
    HasMinimumDegree (cyclicSplitGraph m p q b) (b + 1) := by
  let : Nonempty (CyclicClause m p q) :=
    ⟨((⟨0, by omega⟩, ⟨0, hq⟩), (false, ⟨0, hp⟩))⟩
  exact splitClauseGraph_minDegree cyclicNeighborhood _ cyclicNeighborhood_card
    (cyclicVariables_large (b := b) hm hp hq)

theorem cyclicBipartite_minDegree {m p q b : ℕ} (hm : 2 ≤ m) (hp : 0 < p) (hq : 0 < q) :
    HasMinimumDegree (cyclicBipartiteGraph m p q b) (b + 1) := by
  let : Nonempty (CyclicClause m p q) :=
    ⟨((⟨0, by omega⟩, ⟨0, hq⟩), (false, ⟨0, hp⟩))⟩
  apply anchoredClauseGraph_minDegree cyclicNeighborhood _ cyclicNeighborhood_card (Fintype.card_fin _)
  rw [Fintype.card_sum, Fintype.card_fin]
  have := cyclicVariables_large (b := b) hm hp hq
  omega

end DominationUnimodality
