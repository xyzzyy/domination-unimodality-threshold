module

public import DominationUnimodality.LowerScaling
public import DominationUnimodality.LowerPhaseCounts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Pad the balanced expander construction to the target order. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {m a b q t : ℕ} {r : Fin m → ℕ}

theorem expanderVariables_large (blocks : 2 ≤ m) (left : 0 < q) (right : ∀ j, 0 < r j)
    (widths : 0 < a+b) :
    a+b+1 ≤ Fintype.card (ExpanderVariables m a b q r) := by
  rw [expanderVariables_card]
  have first : 2*a ≤ m*q*a :=
    Nat.mul_le_mul_right _ (blocks.trans (Nat.le_mul_of_pos_right _ left))
  have second : 2*b ≤ ∑ j, r j * b := calc
    _ ≤ m*b := Nat.mul_le_mul_right _ blocks
    _ = ∑ _j : Fin m, b := by simp
    _ ≤ _ := sum_le_sum (fun j _ => by
      simpa using Nat.mul_le_mul_right b (right j))
  omega

theorem expanderClauses_nonempty (E : Finset (Fin m × Fin m)) (blocks : 0 < m)
    (left : 0 < q) (right : ∀ j, 0 < r j) (copies : 0 < t) (diagonal : ∀ i : Fin m, (i,i) ∈ E) :
    Nonempty (ExpanderClauses E q r t) :=
  let i : Fin m := ⟨0, blocks⟩
  ⟨⟨⟨(i,i), diagonal i⟩, ⟨0, left⟩, ⟨0, right i⟩, ⟨0, copies⟩⟩⟩

/-- The order bound covers variables, all clause copies, the anchors,
and the first dummy in the bipartite graph. -/
theorem expanderCore_order_bound (E : Finset (Fin m × Fin m)) {d Q K : ℕ}
    (blocks : 0 < m) (widths : a+b=d) (aLe : a ≤ 2^b) (bLe : b ≤ 2^a)
    (qLe : q ≤ Q*2^a) (rLe : ∀ j, r j ≤ Q*2^b) (edgeLe : E.card ≤ K*m) :
    Fintype.card (ExpanderVariables m a b q r) + Fintype.card (ExpanderClauses E q r t) + (d+1) ≤
      m*(2*Q+t*K*Q^2+1)*2^d := by
  rw [expanderVariables_card, expanderClauses_card]
  have h := lowerCore_order_bound (t:=t) (extra:=d+1) blocks widths aLe bLe r E qLe rLe edgeLe le_rfl
  simpa only [mul_sum, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- Both padded realizations reach the target order and preserve their
connectivity and minimum degree. -/
theorem expander_pad_both (E : Finset (Fin m × Fin m)) (n : ℕ)
    (blocks : 2 ≤ m) (sizes : 0 < a+b) (left : 0 < q) (right : ∀ j, 0 < r j) (copies : 0 < t)
    (diagonal : ∀ i : Fin m, (i,i) ∈ E)
    (orderBound : Fintype.card (ExpanderVariables m a b q r) +
      Fintype.card (ExpanderClauses E q r t) + (a+b+1) ≤ n) :
    ∃ x y : ℕ,
      let split := paddedExpanderSplit (a:=a) (b:=b) (q:=q) (r:=r) (t:=t) (E:=E) x
      let bip := paddedExpanderBipartite (a:=a) (b:=b) (q:=q) (r:=r) (t:=t) (E:=E) y
      Fintype.card ((ExpanderVariables m a b q r ⊕ Fin x) ⊕ ExpanderClauses E q r t) = n ∧
      Fintype.card ((ExpanderVariables m a b q r ⊕ Fin (y+1)) ⊕
        (ExpanderClauses E q r t ⊕ Fin (a+b))) = n ∧
      split.Connected ∧ HasMinimumDegree split (a+b) ∧
      bip.Connected ∧ HasMinimumDegree bip (a+b) := by
  let V := Fintype.card (ExpanderVariables m a b q r)
  let C := Fintype.card (ExpanderClauses E q r t)
  let x := n-(V+C)
  let y := n-(V+C+(a+b+1))
  let _ := expanderClauses_nonempty E (by omega) left right copies diagonal
  have hV : a+b+1 ≤ V := expanderVariables_large blocks left right sizes
  have s := paddedExpanderSplit_geometry (a:=a) (b:=b) (q:=q) (E:=E) (r:=r) (t:=t) x sizes (by omega)
  have bgraph := paddedExpanderBipartite_geometry (a:=a) (b:=b) (q:=q) (E:=E) (r:=r) (t:=t) y sizes (by omega)
  refine ⟨x, y, ?_, ?_, s.1, s.2, bgraph.1, bgraph.2⟩
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    change (V+x)+C = n
    dsimp only [x]
    omega
  · have leftOrder : Fintype.card (ExpanderVariables m a b q r ⊕ Fin (y+1)) = V+(y+1) := by
      rw [Fintype.card_sum, Fintype.card_fin]
    have rightOrder : Fintype.card (ExpanderClauses E q r t ⊕ Fin (a+b)) = C+(a+b) := by
      rw [Fintype.card_sum, Fintype.card_fin]
    rw [Fintype.card_sum, leftOrder, rightOrder]
    change (V+(y+1))+(C+(a+b)) = n
    dsimp only [y]
    omega

end DominationUnimodality
