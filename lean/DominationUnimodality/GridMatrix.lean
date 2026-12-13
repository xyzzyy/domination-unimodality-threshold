module

public import DominationUnimodality.GridBall
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin

/-! Cached matrix powers. The integer algorithm rounds after each product.
Its correctness only requires pointwise containment in the input matrix. -/

@[expose] public section

namespace DominationUnimodality.GridBall

def sum : (d : ℕ) → (Fin d → GridBall) → GridBall
  | 0, _ => integer 0
  | d+1, f => (sum d (fun i => f i.castSucc)).plus (f (Fin.last d))

theorem sum_covers {d : ℕ} (f : Fin d → GridBall) (g : Fin d → ℂ)
    (h : ∀ i, (f i).Covers (g i)) : (sum d f).Covers (∑ i, g i) := by
  induction d with
  | zero => simpa [sum] using zero_covers
  | succ d ih =>
    rw [sum, Fin.sum_univ_castSucc]
    exact (ih _ _ fun i => h i.castSucc).plus (h _)

abbrev Rows (d : ℕ) := Vector (Vector GridBall d) d

variable {d : ℕ}

def make (f : Fin d → Fin d → GridBall) : Rows d :=
  Vector.ofFn fun i => Vector.ofFn (f i)

def read (a : Rows d) (i j : Fin d) : GridBall := a[i.val][j.val]

@[simp] theorem read_make (f : Fin d → Fin d → GridBall) (i j : Fin d) :
    read (make f) i j = f i j := by simp [read, make]

@[noinline] def product (a b : Rows d) : Rows d :=
  make fun i j => sum d fun k => (read a i k).times (read b k j)

def mpower (a : Rows d) (n : ℕ) : Rows d :=
  if hz : n = 0 then make fun i j => if i = j then integer 1 else integer 0
  else if n = 1 then a
  else
    let h := mpower a (n/2)
    let sq := product h h
    if n % 2 = 0 then sq else product sq a
termination_by n
decreasing_by omega

def trace (a : Rows d) : GridBall := sum d fun i => read a i i

variable {ι : Type*} [Fintype ι] {e : Fin d ≃ ι} {A B : Matrix ι ι ℂ} {a b : Rows d}

def Encloses (e : Fin d ≃ ι) (a : Rows d) (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j, (read a i j).Covers (A (e i) (e j))

theorem Encloses.product (ha : Encloses e a A) (hb : Encloses e b B) :
    Encloses e (GridBall.product a b) (A * B) := by
  intro i j
  rw [GridBall.product, read_make, Matrix.mul_apply, ← Equiv.sum_comp e]
  exact sum_covers _ _ fun k => (ha i k).times (hb k j)

theorem Encloses.mpower [DecidableEq ι] (ha : Encloses e a A) (n : ℕ) :
    Encloses e (GridBall.mpower a n) (A^n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [GridBall.mpower]
    split
    · next hn =>
      intro i j
      simp only [hn, pow_zero, read_make, Matrix.one_apply, e.injective.eq_iff]
      split
      · exact one_covers
      · exact zero_covers
    · next hn =>
      split
      · next h => simpa [h] using ha
      · have h := ih (n/2) (by omega)
        have sq := h.product h
        dsimp only
        split
        · next he =>
          rw [← pow_add, show n/2+n/2 = n by omega] at sq
          exact sq
        · next ho =>
          have hp := sq.product ha
          rw [← pow_add, ← pow_succ, show n/2+n/2+1 = n by omega] at hp
          exact hp

theorem Encloses.trace (ha : Encloses e a A) :
    (GridBall.trace a).Covers (Matrix.trace A) := by
  rw [Matrix.trace, ← Equiv.sum_comp e]
  exact sum_covers _ _ fun k => ha k k

end DominationUnimodality.GridBall
