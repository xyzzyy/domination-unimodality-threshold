module

public import DominationUnimodality.ExpanderSoftWeights
public import DominationUnimodality.ExpanderHardValley
public import DominationUnimodality.CountVectorMoments
public import DominationUnimodality.DefectCoupling
public import DominationUnimodality.SoftPhaseMass
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The coupled space for the ordinary-domination reference selections:
variable choices, a free clause finset, fill choices for defective blocks,
and extra choices. -/

@[expose] public section

open Finset

namespace DominationUnimodality

variable {m a b q : ℕ} {r : Fin m → ℕ} {E : Finset (Fin m × Fin m)}

/-- Fill choices: one nonempty finset for every bundle. -/
abbrev SoftFill (m a b q : ℕ) (r : Fin m → ℕ) :=
  ∀ v : Fin m ⊕ Fin m, Fin (expanderBundleNumbers q r v) →
    {t : Finset (Fin (expanderWidths m a b v)) // t.Nonempty}

/-- The coupled outcome space before the extra component. -/
abbrev SoftCoupled (m a b q : ℕ) (r : Fin m → ℕ) (E : Finset (Fin m × Fin m))
    (Xtra : Type*) :=
  BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) ×
    Finset (ExpanderClauses E q r 48) × SoftFill m a b q r × Finset Xtra

/-- Empty-bundle counts of a block-choice vector. -/
def softEmptyCounts (ch : BlockBundlePick (expanderBundleNumbers q r)
    (expanderWidths m a b)) : Fin m ⊕ Fin m → ℕ :=
  blockEmptyCounts (expanderBundleNumbers q r) (expanderWidths m a b) ch

/-- The bad-block status of a block-choice vector. -/
def softStatusOf (ch : BlockBundlePick (expanderBundleNumbers q r)
    (expanderWidths m a b)) : Finset (Fin m ⊕ Fin m) :=
  bundlePatternStatus Prod.fst (blockIndexedPattern (expanderBundleNumbers q r)
    (expanderWidths m a b) ch)

/-- Clauses forced by the variable selection corresponding to choices. -/
def softForcedSet (E : Finset (Fin m × Fin m))
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b)) :
    Finset (ExpanderClauses E q r 48) :=
  forcedClauses (expanderNeighborhood (E:=E) (t:=48)) (expanderBundleChoices.symm ch)

theorem softStatusOf_pos_iff (ch : BlockBundlePick (expanderBundleNumbers q r)
    (expanderWidths m a b)) (v : Fin m ⊕ Fin m) :
    0 < softEmptyCounts ch v ↔ v ∈ softStatusOf ch := by
  unfold softEmptyCounts softStatusOf
  rw [mem_bundlePatternStatus, blockIndexedPattern_counts]

theorem softEmptyCounts_le (ch : BlockBundlePick (expanderBundleNumbers q r)
    (expanderWidths m a b)) (v : Fin m ⊕ Fin m) :
    softEmptyCounts ch v ≤ expanderBundleNumbers q r v := by
  unfold softEmptyCounts blockEmptyCounts
  have h := card_le_univ (emptyBundleIndices (ch v))
  simpa using h

theorem softForcedSet_card (ch : BlockBundlePick (expanderBundleNumbers q r)
    (expanderWidths m a b)) :
    ((softForcedSet E ch).card : ℝ) =
      48 * ∑ e ∈ softBlockEdges E, (softEmptyCounts ch e.1 : ℝ) * (softEmptyCounts ch e.2) := by
  unfold softForcedSet softEmptyCounts
  have h := expanderBundleChoices_softForced (E:=E) (t:=48)
    (expanderBundleChoices.symm ch)
  simpa using h

theorem softStatusOf_eq (ch : BlockBundlePick (expanderBundleNumbers q r)
    (expanderWidths m a b)) :
    softStatusOf ch = expanderStatusOf (expanderBundleChoices.symm ch) := by
  unfold softStatusOf expanderStatusOf
  have h := expanderBundleChoices_softStatus (expanderBundleChoices.symm ch)
  simpa using h

/-- The number of selected variable vertices in bundle choices. -/
def softVarSizeℕ (ch : BlockBundlePick (expanderBundleNumbers q r)
    (expanderWidths m a b)) : ℕ :=
  ∑ v, ∑ j, (ch v j).card

theorem softVarSizeℕ_cast (ch : BlockBundlePick (expanderBundleNumbers q r)
    (expanderWidths m a b)) :
    (softVarSizeℕ ch : ℝ) = selectedBlockSize (expanderBundleNumbers q r)
      (expanderWidths m a b) ch := by
  simp [softVarSizeℕ, selectedBlockSize, bundleBlockSize, Nat.cast_sum]

/-- Fill the empty bundles in defective blocks with the given choices. -/
def softFilled (B : Finset (Fin m ⊕ Fin m))
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))
    (g : SoftFill m a b q r) :
    BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) :=
  fun v j => if v ∈ B ∧ ch v j = ∅ then (g v j).1 else ch v j

/-- The coupled (independent-status) size. -/
def softYSize (B : Finset (Fin m ⊕ Fin m)) {Xtra : Type*}
    (x : SoftCoupled m a b q r E Xtra) : ℝ :=
  (softVarSizeℕ (softFilled B x.1 x.2.2.1) : ℝ) + (x.2.1.card : ℝ) + (x.2.2.2.card : ℝ)

/-- The reference size, as a natural number. -/
def softSizeℕ {Xtra : Type*} (x : SoftCoupled m a b q r E Xtra) : ℕ :=
  softVarSizeℕ x.1 + (x.2.1 ∪ softForcedSet E x.1).card + x.2.2.2.card

/-- The reference size. -/
def softSSize {Xtra : Type*} (x : SoftCoupled m a b q r E Xtra) : ℝ :=
  (softSizeℕ x : ℝ)

/-- The coupled weight on one status fiber. -/
noncomputable def softWeightX {Xtra : Type*} [DecidableEq Xtra] (X : Finset (Fin m ⊕ Fin m))
    (goodExtra : Finset (Finset Xtra)) (x : SoftCoupled m a b q r E Xtra) : ℝ :=
  (1/2 : ℝ)^((softForcedSet E x.1).card) *
    (if softStatusOf x.1 = X ∧ x.2.2.2 ∈ goodExtra then 1 else 0)

/-- The mean of the coupled size on one status fiber. -/
noncomputable def softYMean {Xtra : Type*} (goodExtra : Finset (Finset Xtra))
    (X : Finset (Fin m ⊕ Fin m)) : ℝ :=
  expanderStatusMean a b q r (isolatedBadBlocks (softBlockEdges E) X) +
    (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 2 +
    countMean goodExtra (fun e : Finset Xtra => (e.card : ℝ))

theorem bundleOdds_pos_of_width {s : ℕ} (hs : 0 < s) : 0 < bundleOdds s := by
  unfold bundleOdds
  apply inv_pos.mpr
  have h : (1:ℝ) < (2:ℝ)^s := one_lt_pow₀ (by norm_num) hs.ne'
  linarith

theorem bundleOdds_mul_le {s qv : ℕ} (hs : 14 ≤ s) (hq : qv ≤ 710 * 2^s) :
    (qv : ℝ) * bundleOdds s ≤ 712 := by
  have h2s : (16384:ℝ) ≤ (2:ℝ)^s := by
    calc
      (16384:ℝ) = (2:ℝ)^14 := by norm_num
      _ ≤ (2:ℝ)^s := pow_le_pow_right₀ (by norm_num) hs
  have hpos : (0:ℝ) < (2:ℝ)^s - 1 := by linarith
  have hqR : (qv : ℝ) ≤ 710 * (2:ℝ)^s := by exact_mod_cast hq
  unfold bundleOdds
  rw [← div_eq_mul_inv]
  refine (div_le_iff₀ hpos).mpr ?_
  nlinarith only [hqR, h2s]

/-- Sum over block choices grouped by empty-count vectors, against the
count-vector support weights. -/
theorem softChoices_weight_eq_countVector (hwidth : ∀ v, 0 < expanderWidths m a b v)
    (X : Finset (Fin m ⊕ Fin m)) (F : (Fin m ⊕ Fin m → ℕ) → ℝ) :
    (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
      if softStatusOf ch = X then (1/2 : ℝ)^((softForcedSet E ch).card) *
        F (softEmptyCounts ch) else 0) =
      (∏ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)) *
        ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
            (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) *
            F (fun v => (u v).val) := by
  classical
  let uVal : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) →
      (∀ v, Fin (expanderBundleNumbers q r v + 1)) :=
    fun ch v => ⟨softEmptyCounts ch v, Nat.lt_succ_of_le (softEmptyCounts_le ch v)⟩
  have hstatus_iff (ch : BlockBundlePick (expanderBundleNumbers q r)
      (expanderWidths m a b)) :
      softStatusOf ch = X ↔ ∀ v, 0 < softEmptyCounts ch v ↔ v ∈ X := by
    rw [Finset.ext_iff]
    apply forall_congr'
    intro v
    rw [← softStatusOf_pos_iff ch v]
  have hfiber_card (u : ∀ v, Fin (expanderBundleNumbers q r v + 1)) :
      (univ.filter (fun ch => uVal ch = u)).card =
        ∏ v, (expanderBundleNumbers q r v).choose ((u v).val) *
          (2^(expanderWidths m a b v)-1)^(expanderBundleNumbers q r v - (u v).val) := by
    have hset : univ.filter (fun ch => uVal ch = u) =
        univ.filter (fun ch => blockEmptyCounts (expanderBundleNumbers q r)
          (expanderWidths m a b) ch = fun v => (u v).val) := by
      ext ch
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h
        funext v
        exact congrArg Fin.val (congrFun h v)
      · intro h
        funext v
        exact Fin.ext (congrFun h v)
    rw [hset]
    exact blockEmptyCounts_card _ _ _
  have hterm (u : ∀ v, Fin (expanderBundleNumbers q r v + 1))
      (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))
      (hch : ch ∈ univ.filter (fun ch => uVal ch = u)) :
      (if softStatusOf ch = X then (1/2 : ℝ)^((softForcedSet E ch).card) *
          F (softEmptyCounts ch) else 0) =
        if (∀ v, 0 < (u v).val ↔ v ∈ X) then
          (1/2 : ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
            F (fun v => (u v).val) else 0 := by
    have hch2 : uVal ch = u := (mem_filter.mp hch).2
    have hcounts : ∀ v, softEmptyCounts ch v = (u v).val :=
      fun v => congrArg Fin.val (congrFun hch2 v)
    have hF : F (softEmptyCounts ch) = F (fun v => (u v).val) :=
      congrArg F (funext hcounts)
    have hpen : (1/2 : ℝ)^((softForcedSet E ch).card) =
        (1/2 : ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) := by
      rw [← Real.rpow_natCast, softForcedSet_card]
      congr 1
      congr 1
      apply sum_congr rfl
      intro e _
      rw [hcounts e.1, hcounts e.2]
    by_cases hsupp : ∀ v, 0 < (u v).val ↔ v ∈ X
    · have hst : softStatusOf ch = X := (hstatus_iff ch).mpr (fun v => by
        rw [hcounts v]; exact hsupp v)
      rw [ite_eq_left hst, ite_eq_left hsupp, hpen, hF]
    · have hst : softStatusOf ch ≠ X := by
        intro h
        apply hsupp
        intro v
        rw [← hcounts v]
        exact (hstatus_iff ch).mp h v
      rw [ite_eq_right hst, ite_eq_right hsupp]
  have hN : ∀ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ) =
      (2:ℝ)^(expanderWidths m a b v) - 1 := by
    intro v
    rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)), Nat.cast_pow]
    norm_num
  have hN0 : ∀ v, ((2:ℝ)^(expanderWidths m a b v) - 1) ≠ 0 := by
    intro v
    have h : (1:ℝ) < (2:ℝ)^(expanderWidths m a b v) :=
      one_lt_pow₀ (by norm_num) (hwidth v).ne'
    linarith
  have hfactor (u : ∀ v, Fin (expanderBundleNumbers q r v + 1)) (v : Fin m ⊕ Fin m) :
      ((2:ℝ)^(expanderWidths m a b v) - 1)^(expanderBundleNumbers q r v) *
          (((2:ℝ)^(expanderWidths m a b v) - 1)⁻¹)^((u v).val) =
        ((2:ℝ)^(expanderWidths m a b v) - 1)^(expanderBundleNumbers q r v - (u v).val) := by
    have hle : (u v).val ≤ expanderBundleNumbers q r v := Nat.le_of_lt_succ (u v).isLt
    have hsplit : ((2:ℝ)^(expanderWidths m a b v) - 1)^(expanderBundleNumbers q r v) =
        ((2:ℝ)^(expanderWidths m a b v) - 1)^(expanderBundleNumbers q r v - (u v).val) *
          ((2:ℝ)^(expanderWidths m a b v) - 1)^((u v).val) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ (hN0 v), one_pow, mul_one]
  have hfiberR (u : ∀ v, Fin (expanderBundleNumbers q r v + 1)) :
      ((univ.filter (fun ch => uVal ch = u)).card : ℝ) =
        ∏ v, ((expanderBundleNumbers q r v).choose ((u v).val) : ℝ) *
          ((2:ℝ)^(expanderWidths m a b v) - 1)^(expanderBundleNumbers q r v - (u v).val) := by
    rw [hfiber_card u]
    simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, hN]
  calc
    _ = ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          ∑ ch ∈ univ.filter (fun ch => uVal ch = u),
            if softStatusOf ch = X then (1/2 : ℝ)^((softForcedSet E ch).card) *
              F (softEmptyCounts ch) else 0 := by
      rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (BlockBundlePick
        (expanderBundleNumbers q r) (expanderWidths m a b)))) (t := univ) (g := uVal)
        (fun ch _ => mem_univ _)]
    _ = ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          (if (∀ v, 0 < (u v).val ↔ v ∈ X) then
            (1/2 : ℝ)^(48 * ∑ e ∈ softBlockEdges E, ((u e.1).val : ℝ) * ((u e.2).val : ℝ)) *
              F (fun v => (u v).val) else 0) *
            ((univ.filter (fun ch => uVal ch = u)).card : ℝ) := by
      apply sum_congr rfl
      intro u _
      rw [sum_congr rfl (fun ch hch => hterm u ch hch), sum_const, nsmul_eq_mul, mul_comm]
    _ = (∏ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)) *
          ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
            countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
              (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) *
              F (fun v => (u v).val) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro u _
      by_cases hsupp : ∀ v, 0 < (u v).val ↔ v ∈ X
      · rw [ite_eq_left hsupp, hfiberR u]
        unfold countVectorSupportWeight countVectorWeight
        dsimp only
        rw [ite_eq_left hsupp]
        simp only [bundleOdds, hN]
        have hprod2 : (∏ v, ((2:ℝ)^(expanderWidths m a b v) - 1)^(expanderBundleNumbers q r v)) *
            (∏ v, ((expanderBundleNumbers q r v).choose ((u v).val) : ℝ) *
              (((2:ℝ)^(expanderWidths m a b v) - 1)⁻¹)^((u v).val)) =
            ∏ v, ((expanderBundleNumbers q r v).choose ((u v).val) : ℝ) *
              ((2:ℝ)^(expanderWidths m a b v) - 1)^(expanderBundleNumbers q r v - (u v).val) := by
          rw [← Finset.prod_mul_distrib]
          apply prod_congr rfl
          intro v _
          rw [← hfactor u v]
          ring
        rw [← hprod2]
        ring
      · rw [ite_eq_right hsupp, zero_mul]
        unfold countVectorSupportWeight
        dsimp only
        rw [ite_eq_right hsupp]
        simp

/-- Factor a coupled sum whose summand splits over choices and extras. -/
theorem softCoupled_sum_factor {Xtra : Type*} [Fintype Xtra]
    (A : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) → ℝ)
    (B : Finset Xtra → ℝ) :
    (∑ x : SoftCoupled m a b q r E Xtra, A x.1 * B x.2.2.2) =
      (∑ ch, A ch) * (∑ e, B e) * (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ) := by
  classical
  calc
    _ = ∑ ch, ∑ Gc : Finset (ExpanderClauses E q r 48),
          ∑ g : SoftFill m a b q r, ∑ e : Finset Xtra, A ch * B e := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ ch, (A ch * (∑ e, B e)) *
          (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
          (Fintype.card (SoftFill m a b q r) : ℝ) := by
      apply sum_congr rfl
      intro ch _
      simp_rw [← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset,
        Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ = (∑ ch, A ch) * (∑ e, B e) *
          (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
          (Fintype.card (SoftFill m a b q r) : ℝ) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]

theorem softWeightX_and_split {Xtra : Type*} [DecidableEq Xtra]
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra))
    (x : SoftCoupled m a b q r E Xtra) :
    softWeightX (E:=E) X goodExtra x =
      ((1/2 : ℝ)^((softForcedSet E x.1).card) * (if softStatusOf x.1 = X then 1 else 0)) *
        (if x.2.2.2 ∈ goodExtra then 1 else 0) := by
  unfold softWeightX
  by_cases hs : softStatusOf x.1 = X <;> by_cases hg : x.2.2.2 ∈ goodExtra <;>
    simp [hs, hg]

theorem sum_goodExtra_indicator {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra]
    (goodExtra : Finset (Finset Xtra)) :
    (∑ e : Finset Xtra, if e ∈ goodExtra then (1:ℝ) else 0) = (goodExtra.card : ℝ) := by
  rw [Finset.sum_boole]
  congr 1
  simp

theorem softWeightX_sum {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra]
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra)) :
    (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) =
      (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        (1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0)) *
        (goodExtra.card : ℝ) * (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ) := by
  classical
  simp_rw [softWeightX_and_split]
  rw [softCoupled_sum_factor (A := fun ch : BlockBundlePick (expanderBundleNumbers q r)
      (expanderWidths m a b) => (1/2 : ℝ)^((softForcedSet E ch).card) *
        (if softStatusOf ch = X then 1 else 0))
    (B := fun e : Finset Xtra => if e ∈ goodExtra then (1:ℝ) else 0),
    sum_goodExtra_indicator]

/-- A choice vector with prescribed status. -/
def softChoiceOfStatus (hwidth : ∀ v, 0 < expanderWidths m a b v)
    (X : Finset (Fin m ⊕ Fin m)) :
    BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) :=
  fun v _ => if v ∈ X then ∅ else {⟨0, hwidth v⟩}

theorem softChoiceOfStatus_status (hwidth : ∀ v, 0 < expanderWidths m a b v)
    (hqpos : ∀ v, 0 < expanderBundleNumbers q r v) (X : Finset (Fin m ⊕ Fin m)) :
    softStatusOf (softChoiceOfStatus (q:=q) (r:=r) hwidth X) = X := by
  classical
  ext v
  rw [← softStatusOf_pos_iff]
  have hempty : softEmptyCounts (softChoiceOfStatus (q:=q) (r:=r) hwidth X) v =
      if v ∈ X then expanderBundleNumbers q r v else 0 := by
    unfold softEmptyCounts blockEmptyCounts emptyBundleIndices
    by_cases hv : v ∈ X
    · rw [ite_eq_left hv]
      have hfil : univ.filter (fun j => softChoiceOfStatus (q:=q) (r:=r) hwidth X v j = ∅) =
          univ := by
        ext j
        simp [softChoiceOfStatus, hv]
      rw [hfil]
      simp
    · rw [ite_eq_right hv]
      have hfil : univ.filter (fun j => softChoiceOfStatus (q:=q) (r:=r) hwidth X v j = ∅) =
          ∅ := by
        ext j
        simp only [mem_filter, mem_univ, true_and, softChoiceOfStatus, ite_eq_right hv, notMem_empty,
          iff_false]
        exact Finset.singleton_ne_empty _
      rw [hfil]
      simp
  rw [hempty]
  by_cases hv : v ∈ X <;> simp [hv, hqpos v]

theorem softWeightX_sum_pos {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra]
    (hwidth : ∀ v, 0 < expanderWidths m a b v)
    (hqpos : ∀ v, 0 < expanderBundleNumbers q r v)
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra))
    (hgood : goodExtra.Nonempty) :
    0 < ∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x := by
  classical
  rw [softWeightX_sum]
  have : Nonempty (SoftFill m a b q r) :=
    ⟨fun v j => ⟨{⟨0, hwidth v⟩}, singleton_nonempty _⟩⟩
  have hterm : 0 < (1/2 : ℝ)^((softForcedSet E
      (softChoiceOfStatus (q:=q) (r:=r) hwidth X)).card) *
      (if softStatusOf (softChoiceOfStatus (q:=q) (r:=r) hwidth X) = X then 1 else 0) := by
    rw [softChoiceOfStatus_status hwidth hqpos X, ite_eq_left rfl]
    positivity
  have hsumpos : 0 < ∑ ch : BlockBundlePick (expanderBundleNumbers q r)
      (expanderWidths m a b), (1/2 : ℝ)^((softForcedSet E ch).card) *
      (if softStatusOf ch = X then 1 else 0) := by
    refine lt_of_lt_of_le hterm (single_le_sum (s := (univ : Finset (BlockBundlePick
      (expanderBundleNumbers q r) (expanderWidths m a b))))
      (f := fun ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b) =>
        (1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0))
      (fun ch _ => ?_) (mem_univ _))
    by_cases hs : softStatusOf ch = X <;> simp [hs]
  have hgoodcard : (0:ℝ) < goodExtra.card := by exact_mod_cast card_pos.mpr hgood
  exact mul_pos (mul_pos (mul_pos hsumpos hgoodcard) (by positivity))
    (by exact_mod_cast Fintype.card_pos)

/-- Clauses on one block edge forced by choices. -/
def softForcedEdge (f : Fin m × Fin m)
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b)) :
    Finset (ExpanderClauses E q r 48) :=
  (softForcedSet E ch).filter (fun c => c.1.1 = f)

/-- The coupled size change contributed by one block edge. -/
noncomputable def softClauseTerm (f : Fin m × Fin m) {Xtra : Type*}
    (x : SoftCoupled m a b q r E Xtra) : ℝ :=
  (48:ℝ) * (softEmptyCounts x.1 (Sum.inl f.1) : ℝ) * (softEmptyCounts x.1 (Sum.inr f.2) : ℝ) -
    (((softForcedEdge f x.1) ∩ x.2.1).card : ℝ)

theorem softForcedEdge_card {f : Fin m × Fin m} (hf : f ∈ E)
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b)) :
    ((softForcedEdge (E:=E) f ch).card : ℝ) =
      (48:ℝ) * (softEmptyCounts ch (Sum.inl f.1) : ℝ) *
        (softEmptyCounts ch (Sum.inr f.2) : ℝ) := by
  classical
  let p := expanderBundleChoices.symm ch
  have hleft (i : Fin m) :
      softEmptyCounts ch (Sum.inl i) = (leftExpanderEmptyBundles p i).card := by
    have h := expanderBundleChoices_leftEmpty (expanderBundleChoices.symm ch) i
    simp only [Equiv.apply_symm_apply] at h
    exact congrArg Finset.card h
  have hright (j : Fin m) :
      softEmptyCounts ch (Sum.inr j) = (rightExpanderEmptyBundles p j).card := by
    have h := expanderBundleChoices_rightEmpty (expanderBundleChoices.symm ch) j
    simp only [Equiv.apply_symm_apply] at h
    exact congrArg Finset.card h
  have hdisj (c : ExpanderClauses E q r 48) :
      Disjoint p (expanderNeighborhood c) ↔
        (∀ x, leftBundleVertex r c.1.1.1 c.2.1 x ∉ p) ∧
          (∀ y, rightExpanderBundleVertex r c.1.1.2 c.2.2.1 y ∉ p) := by
    constructor
    · intro h
      constructor
      · intro x hx
        exact (disjoint_left.mp h) hx
          (mem_disjUnion.mpr (Or.inl (mem_map.mpr ⟨x, mem_univ _, rfl⟩)))
      · intro y hy
        exact (disjoint_left.mp h) hy
          (mem_disjUnion.mpr (Or.inr (mem_map.mpr ⟨y, mem_univ _, rfl⟩)))
    · rintro ⟨h1, h2⟩
      rw [disjoint_left]
      intro v hv hvN
      rcases (hits_expanderNeighborhood_iff p c).mp ⟨v, hv, hvN⟩ with ⟨x, hx⟩ | ⟨y, hy⟩
      · exact h1 x hx
      · exact h2 y hy
  have hinj : Set.InjOn (fun t : Fin q × Fin (r f.2) × Fin 48 =>
      (⟨⟨f, hf⟩, t⟩ : ExpanderClauses E q r 48))
      (((leftExpanderEmptyBundles p f.1 ×ˢ
        (rightExpanderEmptyBundles p f.2 ×ˢ (univ : Finset (Fin 48)))) : Finset _) : Set _) := by
    intro s _ t _ h
    exact eq_of_heq (Sigma.ext_iff.mp h).2
  have himg : softForcedEdge f ch =
      (leftExpanderEmptyBundles p f.1 ×ˢ (rightExpanderEmptyBundles p f.2 ×ˢ univ)).image
        (fun t => (⟨⟨f, hf⟩, t⟩ : ExpanderClauses E q r 48)) := by
    ext c
    obtain ⟨⟨f', hf'⟩, u, v, k⟩ := c
    simp only [softForcedEdge, softForcedSet, forcedClauses, mem_filter, mem_univ, true_and,
      mem_image, mem_product]
    constructor
    · rintro ⟨hdisj', rfl⟩
      exact ⟨(u, v, k), ⟨mem_filter.mpr ⟨mem_univ _, (hdisj _).mp hdisj' |>.1⟩,
        mem_filter.mpr ⟨mem_univ _, (hdisj _).mp hdisj' |>.2⟩, trivial⟩, rfl⟩
    · rintro ⟨t, ht, heq⟩
      have hff : f' = f := (congrArg (fun c : ExpanderClauses E q r 48 => c.1.1) heq).symm
      subst hff
      have ht2 : t = (u, v, k) := eq_of_heq (Sigma.ext_iff.mp heq).2
      subst ht2
      obtain ⟨h1, h2, -⟩ := ht
      exact ⟨(hdisj _).mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩, rfl⟩
  rw [himg, card_image_of_injOn hinj, card_product, card_product, hleft, hright]
  simp only [card_univ, Fintype.card_fin]
  push_cast
  ring

theorem soft_card_filter_mem (c : ExpanderClauses E q r 48) :
    (univ.filter (fun G : Finset (ExpanderClauses E q r 48) => c ∈ G)).card =
      2^(Fintype.card (ExpanderClauses E q r 48) - 1) := by
  classical
  have hset : univ.filter (fun G : Finset (ExpanderClauses E q r 48) => c ∈ G) =
      (univ.erase c).powerset.image (insert c) := by
    ext G
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro hc
      refine ⟨G.erase c, Finset.erase_subset_erase c (subset_univ G), Finset.insert_erase hc⟩
    · rintro ⟨G0, -, heq⟩
      rw [← heq]
      exact mem_insert_self c G0
  have hinj : Set.InjOn (insert c)
      (((univ.erase c).powerset : Finset (Finset (ExpanderClauses E q r 48))) : Set (Finset (ExpanderClauses E q r 48))) := by
    intro G1 h1 G2 h2 heq
    have hc1 : c ∉ G1 := fun hc =>
      (mem_erase.mp (mem_powerset.mp h1 hc)).1 rfl
    have hc2 : c ∉ G2 := fun hc =>
      (mem_erase.mp (mem_powerset.mp h2 hc)).1 rfl
    calc
      G1 = (insert c G1).erase c := (Finset.erase_insert hc1).symm
      _ = (insert c G2).erase c := congrArg (fun s => s.erase c) heq
      _ = G2 := Finset.erase_insert hc2
  rw [hset, card_image_of_injOn hinj, card_powerset, card_erase_of_mem (mem_univ c), card_univ]

theorem soft_sum_inter_card (A : Finset (ExpanderClauses E q r 48)) :
    (∑ G : Finset (ExpanderClauses E q r 48), ((A ∩ G).card : ℝ)) =
      (A.card : ℝ) * (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48) - 1) := by
  classical
  have hcardG (G : Finset (ExpanderClauses E q r 48)) :
      ((A ∩ G).card : ℝ) = ∑ c ∈ A, (if c ∈ G then (1:ℝ) else 0) := by
    simp only [← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  calc
    _ = ∑ G : Finset (ExpanderClauses E q r 48), ∑ c ∈ A, (if c ∈ G then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro G _
      exact hcardG G
    _ = ∑ c ∈ A, ∑ G : Finset (ExpanderClauses E q r 48), (if c ∈ G then (1:ℝ) else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ _c ∈ A, (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48) - 1) := by
      apply sum_congr rfl
      intro c _
      rw [Finset.sum_boole, soft_card_filter_mem]
      push_cast
      ring
    _ = (A.card : ℝ) * (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48) - 1) := by
      rw [sum_const, nsmul_eq_mul]

theorem softClauseTerm_sum {f : Fin m × Fin m} (hf : f ∈ E) {Xtra : Type*}
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))
    (g : SoftFill m a b q r) (ex : Finset Xtra) :
    (∑ Gc : Finset (ExpanderClauses E q r 48), softClauseTerm f (ch, Gc, g, ex)) =
      (24:ℝ) * (softEmptyCounts ch (Sum.inl f.1) : ℝ) *
        (softEmptyCounts ch (Sum.inr f.2) : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) := by
  classical
  let uu : ℝ := (48:ℝ) * (softEmptyCounts ch (Sum.inl f.1) : ℝ) *
    (softEmptyCounts ch (Sum.inr f.2) : ℝ)
  have hA : ((softForcedEdge (E:=E) f ch).card : ℝ) = uu := softForcedEdge_card hf ch
  by_cases hC : Fintype.card (ExpanderClauses E q r 48) = 0
  · have hA0 : (softForcedEdge (E:=E) f ch).card = 0 := by
      have hle := card_le_univ (softForcedEdge (E:=E) f ch)
      rw [hC] at hle
      omega
    have huu : uu = 0 := by
      rw [← hA, hA0]
      simp
    have hAempty : softForcedEdge f ch = ∅ := card_eq_zero.mp hA0
    have hcc : (softEmptyCounts ch (Sum.inl f.1) : ℝ) *
        (softEmptyCounts ch (Sum.inr f.2) : ℝ) = 0 := by
      have h2 : (48:ℝ) * (softEmptyCounts ch (Sum.inl f.1) : ℝ) *
          (softEmptyCounts ch (Sum.inr f.2) : ℝ) = 0 := huu
      linear_combination h2 / 48
    refine (sum_eq_zero (fun Gc _ => ?_)).trans ?_
    · unfold softClauseTerm
      simp only [hAempty, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, sub_zero]
      exact huu
    · rw [hC]
      simp only [pow_zero]
      rw [show (24:ℝ) * (softEmptyCounts ch (Sum.inl f.1) : ℝ) *
          (softEmptyCounts ch (Sum.inr f.2) : ℝ) * 1 =
          24 * ((softEmptyCounts ch (Sum.inl f.1) : ℝ) *
            (softEmptyCounts ch (Sum.inr f.2) : ℝ)) by ring, hcc]
      simp
  · have hC1 : 1 ≤ Fintype.card (ExpanderClauses E q r 48) := Nat.one_le_iff_ne_zero.mpr hC
    have hpow : (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) =
        2 * (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48) - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hC1]
    calc
      _ = (∑ _Gc : Finset (ExpanderClauses E q r 48), uu) -
            ∑ Gc : Finset (ExpanderClauses E q r 48), (((softForcedEdge (E:=E) f ch) ∩ Gc).card : ℝ) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro Gc _
        rfl
      _ = uu * (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) -
            uu * (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48) - 1) := by
        rw [soft_sum_inter_card, hA]
        simp only [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset,
          Nat.cast_pow, Nat.cast_ofNat]
        ring
      _ = (24:ℝ) * (softEmptyCounts ch (Sum.inl f.1) : ℝ) *
            (softEmptyCounts ch (Sum.inr f.2) : ℝ) *
            (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) := by
        rw [hpow]
        unfold uu
        ring

theorem softWeightX_nonneg {Xtra : Type*} [DecidableEq Xtra]
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra))
    (x : SoftCoupled m a b q r E Xtra) :
    0 ≤ softWeightX (E:=E) X goodExtra x := by
  unfold softWeightX
  apply mul_nonneg (pow_nonneg (by norm_num) _)
  split <;> norm_num

theorem softChoices_sum_one (hwidth : ∀ v, 0 < expanderWidths m a b v)
    (X : Finset (Fin m ⊕ Fin m)) :
    (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
      (1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0)) =
      (∏ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)) *
        ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
            (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) := by
  classical
  have h := softChoices_weight_eq_countVector (E:=E) (q:=q) (r:=r) hwidth X (fun _ => (1:ℝ))
  simpa using h

theorem softConst0_pos (hwidth14 : ∀ v, 14 ≤ expanderWidths m a b v) :
    0 < ∏ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v) := by
  apply prod_pos
  intro v _
  apply pow_pos
  have h1 : (1:ℕ) < 2^(expanderWidths m a b v) :=
    one_lt_pow₀ (by norm_num) (show expanderWidths m a b v ≠ 0 by have h := hwidth14 v; omega)
  exact_mod_cast (show 0 < 2^(expanderWidths m a b v) - 1 by omega)

theorem softWeightX_empty_le {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra]
    (hwidth14 : ∀ v, 14 ≤ expanderWidths m a b v)
    (hnum_le : ∀ v, expanderBundleNumbers q r v ≤ 710 * 2^(expanderWidths m a b v))
    (hqpos : ∀ v, 0 < expanderBundleNumbers q r v)
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra)) (j : Fin m ⊕ Fin m)
    (hj : j ∈ defectsInStatus (softBlockEdges E) X) :
    (∑ x : SoftCoupled m a b q r E Xtra,
      softWeightX (E:=E) X goodExtra x * (softEmptyCounts x.1 j : ℝ)) ≤
      2 * ∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x := by
  classical
  have hwidth0 : ∀ v, 0 < expanderWidths m a b v := fun v => by have h := hwidth14 v; omega
  have hzpos : ∀ v, 0 < bundleOdds (expanderWidths m a b v) :=
    fun v => bundleOdds_pos_of_width (hwidth0 v)
  have hunpen : ∀ v, (expanderBundleNumbers q r v : ℝ) *
      bundleOdds (expanderWidths m a b v) ≤ 712 :=
    fun v => bundleOdds_mul_le (hwidth14 v) (hnum_le v)
  have hconst0 := softConst0_pos (m:=m) (a:=a) (b:=b) (q:=q) (r:=r) hwidth14
  have hmod := countVectorSupport_expectation_le_two (softBlockEdges E)
    (softBlockEdges_loopless E) (expanderBundleNumbers q r)
    (fun v => bundleOdds (expanderWidths m a b v)) le_rfl hzpos hunpen X j (hqpos j) hj
  have hch : (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        (1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0) *
          (softEmptyCounts ch j : ℝ)) =
      (∏ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)) *
        ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
            (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) *
            ((u j).val : ℝ) := by
    have h := softChoices_weight_eq_countVector (E:=E) (q:=q) (r:=r) hwidth0 X (fun u => (u j : ℝ))
    simpa [mul_ite, mul_assoc] using h
  have hLHS : (∑ x : SoftCoupled m a b q r E Xtra,
        softWeightX (E:=E) X goodExtra x * (softEmptyCounts x.1 j : ℝ)) =
      ((∏ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)) *
        ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
            (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) *
            ((u j).val : ℝ)) * (goodExtra.card : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ) := by
    calc
      _ = ∑ x : SoftCoupled m a b q r E Xtra,
            (((1/2 : ℝ)^((softForcedSet E x.1).card) * (if softStatusOf x.1 = X then 1 else 0) *
              (softEmptyCounts x.1 j : ℝ)) * (if x.2.2.2 ∈ goodExtra then 1 else 0)) := by
        apply sum_congr rfl
        intro x _
        rw [softWeightX_and_split]
        ring
      _ = _ := by
        rw [softCoupled_sum_factor (A := fun ch : BlockBundlePick (expanderBundleNumbers q r)
            (expanderWidths m a b) => (1/2 : ℝ)^((softForcedSet E ch).card) *
              (if softStatusOf ch = X then 1 else 0) * (softEmptyCounts ch j : ℝ))
          (B := fun e : Finset Xtra => if e ∈ goodExtra then (1:ℝ) else 0),
          sum_goodExtra_indicator, hch]
  have hRHS : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) =
      ((∏ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)) *
        ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
            (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val)) *
        (goodExtra.card : ℝ) * (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ) := by
    rw [softWeightX_sum, softChoices_sum_one hwidth0 X]
  rw [hLHS, hRHS]
  have step1 : (∏ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)) *
        (∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
            (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) *
            ((u j).val : ℝ)) ≤
      (∏ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)) *
        (2 * ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
            (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val)) :=
    mul_le_mul_of_nonneg_left hmod hconst0.le
  have step2 := mul_le_mul_of_nonneg_right step1 (Nat.cast_nonneg (α := ℝ) goodExtra.card)
  have step3 := mul_le_mul_of_nonneg_right step2 (pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (Fintype.card (ExpanderClauses E q r 48)))
  have step4 := mul_le_mul_of_nonneg_right step3 (Nat.cast_nonneg
    (α := ℝ) (Fintype.card (SoftFill m a b q r)))
  refine step4.trans_eq ?_
  ring

theorem softWeightX_clause_le {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra]
    (hwidth14 : ∀ v, 14 ≤ expanderWidths m a b v)
    (hnum_le : ∀ v, expanderBundleNumbers q r v ≤ 710 * 2^(expanderWidths m a b v))
    (hqpos : ∀ v, 0 < expanderBundleNumbers q r v)
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra)) {f : Fin m × Fin m}
    (hf : f ∈ E) :
    (∑ x : SoftCoupled m a b q r E Xtra,
      softWeightX (E:=E) X goodExtra x * softClauseTerm f x) ≤
      96 * ∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x := by
  classical
  have hwidth0 : ∀ v, 0 < expanderWidths m a b v := fun v => by have h := hwidth14 v; omega
  have hzpos : ∀ v, 0 < bundleOdds (expanderWidths m a b v) :=
    fun v => bundleOdds_pos_of_width (hwidth0 v)
  have hunpen : ∀ v, (expanderBundleNumbers q r v : ℝ) *
      bundleOdds (expanderWidths m a b v) ≤ 712 :=
    fun v => bundleOdds_mul_le (hwidth14 v) (hnum_le v)
  have hconst0 := softConst0_pos (m:=m) (a:=a) (b:=b) (q:=q) (r:=r) hwidth14
  let g0 : SoftFill m a b q r := fun v j => ⟨{⟨0, hwidth0 v⟩}, singleton_nonempty _⟩
  have hinner (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b))
      (Gc : Finset (ExpanderClauses E q r 48)) (g : SoftFill m a b q r) (ex : Finset Xtra) :
      (∑ g' : SoftFill m a b q r, ∑ ex' : Finset Xtra,
        softWeightX (E:=E) X goodExtra (ch, Gc, g', ex') * softClauseTerm f (ch, Gc, g', ex')) =
        (Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ) *
          ((1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0) *
            softClauseTerm f (ch, Gc, g, ex)) := by
    have hterm : ∀ g' : SoftFill m a b q r, ∀ ex' : Finset Xtra,
        softWeightX (E:=E) X goodExtra (ch, Gc, g', ex') * softClauseTerm f (ch, Gc, g', ex') =
          ((1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0) *
            softClauseTerm f (ch, Gc, g, ex)) * (if ex' ∈ goodExtra then 1 else 0) := by
      intro g' ex'
      rw [softWeightX_and_split]
      dsimp only
      by_cases hs : softStatusOf ch = X <;> by_cases hg : ex' ∈ goodExtra <;>
        simp only [hs, hg, ite_true, ite_false, mul_one, mul_zero, zero_mul]; rfl
    calc
      _ = ∑ g' : SoftFill m a b q r, ∑ ex' : Finset Xtra,
            ((1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0) *
              softClauseTerm f (ch, Gc, g, ex)) * (if ex' ∈ goodExtra then 1 else 0) := by
        apply sum_congr rfl
        intro g' _
        apply sum_congr rfl
        intro ex' _
        exact hterm g' ex'
      _ = ∑ _g' : SoftFill m a b q r,
            ((1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0) *
              softClauseTerm f (ch, Gc, g, ex)) * (goodExtra.card : ℝ) := by
        apply sum_congr rfl
        intro g' _
        rw [← Finset.mul_sum, sum_goodExtra_indicator]
      _ = (Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ) *
            ((1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0) *
              softClauseTerm f (ch, Gc, g, ex)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, card_univ]
        ring
  have hch : (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        (1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0) *
          (24 * (softEmptyCounts ch (Sum.inl f.1) : ℝ) * (softEmptyCounts ch (Sum.inr f.2) : ℝ))) =
      (∏ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)) *
        ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
            (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) *
            (24 * ((u (Sum.inl f.1)).val : ℝ) * ((u (Sum.inr f.2)).val : ℝ)) := by
    have h := softChoices_weight_eq_countVector (E:=E) (q:=q) (r:=r) hwidth0 X
      (fun u => 24 * (u (Sum.inl f.1) : ℝ) * (u (Sum.inr f.2) : ℝ))
    simpa [mul_ite, mul_assoc] using h
  have hLHS : (∑ x : SoftCoupled m a b q r E Xtra,
        softWeightX (E:=E) X goodExtra x * softClauseTerm f x) =
      ((Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48))) *
        ((∏ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)) *
          ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
            countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
              (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) *
              (24 * ((u (Sum.inl f.1)).val : ℝ) * ((u (Sum.inr f.2)).val : ℝ))) := by
    calc
      _ = ∑ ch, ∑ Gc : Finset (ExpanderClauses E q r 48),
            ∑ g : SoftFill m a b q r, ∑ ex : Finset Xtra,
              softWeightX (E:=E) X goodExtra (ch, Gc, g, ex) * softClauseTerm f (ch, Gc, g, ex) := by
        simp only [Fintype.sum_prod_type]
      _ = ∑ ch, ∑ Gc : Finset (ExpanderClauses E q r 48),
            (Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ) *
              ((1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0) *
                softClauseTerm f (ch, Gc, g0, ∅)) := by
        apply sum_congr rfl
        intro ch _
        apply sum_congr rfl
        intro Gc _
        exact hinner ch Gc g0 ∅
      _ = ∑ ch, (Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ) *
            ((1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0) *
              (24 * (softEmptyCounts ch (Sum.inl f.1) : ℝ) *
                (softEmptyCounts ch (Sum.inr f.2) : ℝ) *
                (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)))) := by
        apply sum_congr rfl
        intro ch _
        rw [← Finset.mul_sum, ← Finset.mul_sum, softClauseTerm_sum hf ch g0 ∅]
      _ = ∑ ch, ((Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ) *
            (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48))) *
            ((1/2 : ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then 1 else 0) *
              (24 * (softEmptyCounts ch (Sum.inl f.1) : ℝ) *
                (softEmptyCounts ch (Sum.inr f.2) : ℝ))) := by
        apply sum_congr rfl
        intro ch _
        ring
      _ = _ := by
        rw [← Finset.mul_sum, hch]
  have hedge : (∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
        countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
          (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) *
          ((u (Sum.inl f.1)).val : ℝ) * ((u (Sum.inr f.2)).val : ℝ)) ≤
      4 * ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
        countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
          (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) := by
    by_cases hboth : Sum.inl f.1 ∈ X ∧ Sum.inr f.2 ∈ X
    · have he : (Sum.inl f.1, Sum.inr f.2) ∈ internalEdges (softBlockEdges E) X :=
        mem_filter.mpr ⟨mem_map.mpr ⟨f, hf, rfl⟩, hboth.1, hboth.2⟩
      exact countVectorSupport_edge_expectation_le_four (softBlockEdges E)
        (softBlockEdges_loopless E) (expanderBundleNumbers q r)
        (fun v => bundleOdds (expanderWidths m a b v)) le_rfl hzpos hunpen X he
        (hqpos (Sum.inl f.1)) (hqpos (Sum.inr f.2))
    · have hzero : (∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
            (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) *
            ((u (Sum.inl f.1)).val : ℝ) * ((u (Sum.inr f.2)).val : ℝ)) = 0 := by
        apply sum_eq_zero
        intro u _
        by_cases hsupp : ∀ v, 0 < (u v).val ↔ v ∈ X
        · by_cases hinl : Sum.inl f.1 ∈ X
          · have hinr : Sum.inr f.2 ∉ X := fun h => hboth ⟨hinl, h⟩
            have hz : (u (Sum.inr f.2)).val = 0 :=
              Nat.eq_zero_of_not_pos (fun h => hinr ((hsupp _).mp h))
            simp [hz]
          · have hz : (u (Sum.inl f.1)).val = 0 :=
              Nat.eq_zero_of_not_pos (fun h => hinl ((hsupp _).mp h))
            simp [hz]
        · unfold countVectorSupportWeight
          dsimp only
          rw [ite_eq_right hsupp]
          simp
      rw [hzero]
      exact mul_nonneg (by norm_num) (sum_nonneg (fun u _ =>
        countVectorSupportWeight_nonneg _ _ _ _ _ _ hzpos))
  have hSF : (∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
        countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
          (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) *
          (24 * ((u (Sum.inl f.1)).val : ℝ) * ((u (Sum.inr f.2)).val : ℝ))) ≤
      96 * ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
        countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
          (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) := by
    have h24 : (∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
            (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) *
            (24 * ((u (Sum.inl f.1)).val : ℝ) * ((u (Sum.inr f.2)).val : ℝ))) =
        24 * ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
            (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val) *
            ((u (Sum.inl f.1)).val : ℝ) * ((u (Sum.inr f.2)).val : ℝ) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro u _
      ring
    rw [h24]
    linarith only [hedge]
  have hRHS : (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) =
      ((∏ v, (((2:ℕ)^(expanderWidths m a b v)-1 : ℕ) : ℝ)^(expanderBundleNumbers q r v)) *
        ∑ u : (∀ v, Fin (expanderBundleNumbers q r v + 1)),
          countVectorSupportWeight (softBlockEdges E) (expanderBundleNumbers q r)
            (fun v => bundleOdds (expanderWidths m a b v)) 48 X (fun v => (u v).val)) *
        (goodExtra.card : ℝ) * (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ) := by
    rw [softWeightX_sum, softChoices_sum_one hwidth0 X]
  rw [hLHS, hRHS]
  have hK : (0:ℝ) ≤ (Fintype.card (SoftFill m a b q r) : ℝ) * (goodExtra.card : ℝ) *
      (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) _)
  have step1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hSF hconst0.le) hK
  refine step1.trans_eq ?_
  ring

/-- Pointwise coupling bound on a status fiber. -/
theorem softPointwise {Xtra : Type*} [DecidableEq Xtra] {d : ℕ}
    (hwidth_d : ∀ v, expanderWidths m a b v ≤ d)
    (X : Finset (Fin m ⊕ Fin m)) (x : SoftCoupled m a b q r E Xtra)
    (hstatus : softStatusOf x.1 = X) :
    |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x| ≤
      (d:ℝ) * (∑ v ∈ defectsInStatus (softBlockEdges E) X, (softEmptyCounts x.1 v : ℝ)) +
        ∑ f ∈ E, softClauseTerm f x := by
  classical
  set B := defectsInStatus (softBlockEdges E) X with hB
  set ch := x.1 with hch
  set g := x.2.2.1 with hg
  have hperv : ∀ v, (∑ j, |((ch v j).card : ℝ) - ((softFilled B ch g v j).card : ℝ)|) ≤
      (if v ∈ B then (softEmptyCounts ch v : ℝ) * (d:ℝ) else 0) := by
    intro v
    by_cases hvB : v ∈ B
    · rw [ite_eq_left hvB]
      calc
        _ ≤ ∑ j, (if ch v j = ∅ then (d:ℝ) else 0) := by
          apply sum_le_sum
          intro j _
          by_cases hj : ch v j = ∅
          · rw [ite_eq_left hj]
            have hfill : softFilled B ch g v j = (g v j).1 := by
              unfold softFilled
              rw [ite_eq_left ⟨hvB, hj⟩]
            rw [hfill]
            have hcard0 : ((ch v j).card : ℝ) = 0 := by rw [hj]; simp
            rw [hcard0, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
            have hle : (g v j).1.card ≤ expanderWidths m a b v := by
              simpa using card_le_univ (g v j).1
            exact_mod_cast le_trans hle (hwidth_d v)
          · rw [ite_eq_right hj]
            have hfill : softFilled B ch g v j = ch v j := by
              unfold softFilled
              rw [ite_eq_right (fun h => hj h.2)]
            rw [hfill]
            simp
        _ = (softEmptyCounts ch v : ℝ) * (d:ℝ) := by
          rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
          rfl
    · rw [ite_eq_right hvB]
      have hfill : ∀ j, softFilled B ch g v j = ch v j := fun j => by
        unfold softFilled
        rw [ite_eq_right (fun h => hvB h.1)]
      simp [hfill]
  have hvar : |(softVarSizeℕ ch : ℝ) - (softVarSizeℕ (softFilled B ch g) : ℝ)| ≤
      (d:ℝ) * (∑ v ∈ B, (softEmptyCounts ch v : ℝ)) := by
    calc
      _ = |∑ v, ∑ j, (((ch v j).card : ℝ) - ((softFilled B ch g v j).card : ℝ))| := by
        congr 1
        simp only [softVarSizeℕ, Nat.cast_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ v, ∑ j, |((ch v j).card : ℝ) - ((softFilled B ch g v j).card : ℝ)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun v _ => abs_sum_le_sum_abs _ _))
      _ ≤ ∑ v, (if v ∈ B then (softEmptyCounts ch v : ℝ) * (d:ℝ) else 0) :=
        sum_le_sum (fun v _ => hperv v)
      _ = ∑ v ∈ B, (softEmptyCounts ch v : ℝ) * (d:ℝ) := by
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp
      _ = (d:ℝ) * (∑ v ∈ B, (softEmptyCounts ch v : ℝ)) := by
        rw [← Finset.sum_mul, mul_comm]
  have hunion : ((x.2.1 ∪ softForcedSet E ch).card : ℝ) =
      (x.2.1.card : ℝ) + ((softForcedSet E ch).card : ℝ) -
        (((softForcedSet E ch) ∩ x.2.1).card : ℝ) := by
    have h := Finset.card_union_add_card_inter (s := x.2.1) (t := softForcedSet E ch)
    have hinter : ((x.2.1 ∩ softForcedSet E ch).card : ℝ) =
        (((softForcedSet E ch) ∩ x.2.1).card : ℝ) := by
      rw [Finset.inter_comm]
    have hcast : ((x.2.1 ∪ softForcedSet E ch).card : ℝ) +
        ((x.2.1 ∩ softForcedSet E ch).card : ℝ) =
        (x.2.1.card : ℝ) + ((softForcedSet E ch).card : ℝ) := by
      exact_mod_cast h
    linarith only [hcast, hinter]
  have hsumterm : (∑ f ∈ E, softClauseTerm f x) =
      ((softForcedSet E ch).card : ℝ) - (((softForcedSet E ch) ∩ x.2.1).card : ℝ) := by
    have hfiber : ∀ f ∈ E, (((softForcedSet E ch) ∩ x.2.1).filter (fun c => c.1.1 = f)) =
        (softForcedEdge f ch) ∩ x.2.1 := by
      intro f _
      ext c
      simp only [mem_filter, mem_inter, softForcedEdge]
      tauto
    have hcardnat : ((softForcedSet E ch) ∩ x.2.1).card =
        ∑ f ∈ E, ((softForcedEdge f ch) ∩ x.2.1).card := by
      rw [Finset.card_eq_sum_card_fiberwise (s := (softForcedSet E ch) ∩ x.2.1) (t := E)
        (f := fun c => c.1.1) (by intro c _; exact c.1.2)]
      apply sum_congr rfl
      intro f hf
      rw [hfiber f hf]
    have hsumcard : (∑ f ∈ E, (((softForcedEdge f ch) ∩ x.2.1).card : ℝ)) =
        (((softForcedSet E ch) ∩ x.2.1).card : ℝ) := by
      rw [← Nat.cast_sum, hcardnat]
    have hsum48 : (∑ f ∈ E, (48:ℝ) * (softEmptyCounts ch (Sum.inl f.1) : ℝ) *
          (softEmptyCounts ch (Sum.inr f.2) : ℝ)) =
        ((softForcedSet E ch).card : ℝ) := by
      rw [softForcedSet_card]
      unfold softBlockEdges
      rw [Finset.sum_map, Finset.mul_sum]
      apply sum_congr rfl
      intro f _
      simp only [softBlockEdgeEmbedding, Function.Embedding.coeFn_mk]
      ring
    calc
      _ = ∑ f ∈ E, ((48:ℝ) * (softEmptyCounts ch (Sum.inl f.1) : ℝ) *
            (softEmptyCounts ch (Sum.inr f.2) : ℝ) -
            (((softForcedEdge f ch) ∩ x.2.1).card : ℝ)) :=
        sum_congr rfl (fun f _ => rfl)
      _ = _ := by rw [Finset.sum_sub_distrib, hsum48, hsumcard]
  have hSY : softSSize x - softYSize B x =
      ((softVarSizeℕ ch : ℝ) - (softVarSizeℕ (softFilled B ch g) : ℝ)) +
        ∑ f ∈ E, softClauseTerm f x := by
    unfold softSSize softYSize softSizeℕ
    rw [← hch, ← hg]
    push_cast
    rw [hunion, hsumterm]
    ring
  have htermnn : 0 ≤ ∑ f ∈ E, softClauseTerm f x := by
    rw [hsumterm]
    have hle : (((softForcedSet E ch) ∩ x.2.1).card : ℝ) ≤
        ((softForcedSet E ch).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    linarith only [hle]
  rw [hSY]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg htermnn]
  exact add_le_add hvar le_rfl

/-- `defectCoupling_mean_bound` with the change bound only on the support
of the weight. -/
theorem defectCoupling_mean_bound_on_support {Ω I E' : Type*} [Fintype Ω]
    (weight S Y : Ω → ℝ) (B : Finset I) (edges : Finset E')
    (u : I → Ω → ℝ) (v : E' → Ω → ℝ) {d t : ℝ}
    (w0 : ∀ x, 0 ≤ weight x) (d0 : 0 ≤ d)
    (changes : ∀ x, weight x ≠ 0 →
      |S x - Y x| ≤ d * (∑ i ∈ B, u i x) + ∑ e ∈ edges, v e x)
    (emptyMean : ∀ i ∈ B, ∑ x, weight x * u i x ≤ 2)
    (clauseMean : ∀ e ∈ edges, ∑ x, weight x * v e x ≤ 2*t) :
    ∑ x, weight x * |S x - Y x| ≤ 2*d*B.card + 2*t*edges.card := by
  calc
    _ ≤ ∑ x, weight x * (d * (∑ i ∈ B, u i x) + ∑ e ∈ edges, v e x) := by
      apply sum_le_sum
      intro x _
      by_cases hw : weight x = 0
      · simp [hw]
      · exact mul_le_mul_of_nonneg_left (changes x hw) (w0 x)
    _ = d * (∑ i ∈ B, ∑ x, weight x * u i x) + ∑ e ∈ edges, ∑ x, weight x * v e x := by
      simp only [mul_add, sum_add_distrib, mul_left_comm _ d, mul_sum]
      rw [sum_comm (s := univ) (t := B), sum_comm (s := univ) (t := edges)]
    _ ≤ d * (∑ _i ∈ B, (2:ℝ)) + ∑ _e ∈ edges, 2*t := by
      exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum emptyMean) d0) (sum_le_sum clauseMean)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- On each light status fiber, the coupled size moves by more than a
thirty-second of the gap with weight at most one sixteenth. -/
theorem softWeightX_change_le {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra] {D M : ℕ}
    (hwidth14 : ∀ v, 14 ≤ expanderWidths m a b v)
    (hnum_le : ∀ v, expanderBundleNumbers q r v ≤ 710 * 2^(expanderWidths m a b v))
    (hqpos : ∀ v, 0 < expanderBundleNumbers q r v)
    (hwidth_d : ∀ v, expanderWidths m a b v ≤ D)
    (X : Finset (Fin m ⊕ Fin m)) (goodExtra : Finset (Finset Xtra))
    (hgood : goodExtra.Nonempty) (hD : 0 < D) (hM : 0 < M)
    (hXlight : 1024 * (defectsInStatus (softBlockEdges E) X).card < M)
    (hedgeBudget : 2 * 48 * (E.card : ℝ) ≤ (D:ℝ) * (M:ℝ) / 1024)
    (Δ : ℝ) (hΔ : 100 * (M:ℝ) * (D:ℝ) ≤ Δ) :
    (∑ x ∈ univ.filter (fun x : SoftCoupled m a b q r E Xtra => Δ / 32 <
        |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x|),
      softWeightX (E:=E) X goodExtra x) ≤
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) / 100 := by
  classical
  have hwidth0 : ∀ v, 0 < expanderWidths m a b v := fun v => by have h := hwidth14 v; omega
  set T : ℝ := ∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x with hTdef
  have hT : 0 < T := softWeightX_sum_pos hwidth0 hqpos X goodExtra hgood
  have hw0 : ∀ x : SoftCoupled m a b q r E Xtra,
      0 ≤ softWeightX (E:=E) X goodExtra x / T :=
    fun x => div_nonneg (softWeightX_nonneg X goodExtra x) hT.le
  have hmean : (∑ x : SoftCoupled m a b q r E Xtra,
        (softWeightX (E:=E) X goodExtra x / T) *
          |softSSize x - softYSize (defectsInStatus (softBlockEdges E) X) x|) ≤
      2 * (D:ℝ) * ((defectsInStatus (softBlockEdges E) X).card : ℝ) +
        2 * 48 * (E.card : ℝ) := by
    refine defectCoupling_mean_bound_on_support
      (fun x => softWeightX (E:=E) X goodExtra x / T) softSSize
      (softYSize (defectsInStatus (softBlockEdges E) X))
      (defectsInStatus (softBlockEdges E) X) E
      (fun v x => (softEmptyCounts x.1 v : ℝ)) (fun f x => softClauseTerm f x)
      hw0 (by exact_mod_cast hD.le) ?_ ?_ ?_
    · intro x hx
      have hstatus : softStatusOf x.1 = X := by
        by_contra hs
        apply hx
        have hW0 : softWeightX (E:=E) X goodExtra x = 0 := by
          unfold softWeightX
          rw [ite_eq_right (fun h => hs h.1)]
          simp
        rw [hW0]
        simp
      exact softPointwise hwidth_d X x hstatus
    · intro j hj
      have h := softWeightX_empty_le (Xtra:=Xtra) hwidth14 hnum_le hqpos X goodExtra j hj
      rw [← hTdef] at h
      calc
        _ = (∑ x : SoftCoupled m a b q r E Xtra,
              softWeightX (E:=E) X goodExtra x * (softEmptyCounts x.1 j : ℝ)) / T := by
          rw [Finset.sum_div]
          apply sum_congr rfl
          intro x _
          rw [div_mul_eq_mul_div]
        _ ≤ 2 := (div_le_iff₀ hT).mpr h
    · intro f hf
      have h := softWeightX_clause_le (Xtra:=Xtra) hwidth14 hnum_le hqpos X goodExtra hf
      rw [← hTdef] at h
      calc
        _ = (∑ x : SoftCoupled m a b q r E Xtra,
              softWeightX (E:=E) X goodExtra x * softClauseTerm f x) / T := by
          rw [Finset.sum_div]
          apply sum_congr rfl
          intro x _
          rw [div_mul_eq_mul_div]
        _ ≤ 2 * 48 := (div_le_iff₀ hT).mpr (by linarith only [h])
  have hDef : ((defectsInStatus (softBlockEdges E) X).card : ℝ) ≤ (M:ℝ) / 1024 := by
    have h : (1024:ℝ) * ((defectsInStatus (softBlockEdges E) X).card : ℝ) < (M:ℝ) := by
      exact_mod_cast hXlight
    linarith only [h]
  have hΔpos : (0:ℝ) < Δ / 32 := by
    have hmd : (0:ℝ) < (M:ℝ) * (D:ℝ) :=
      mul_pos (by exact_mod_cast hM) (by exact_mod_cast hD)
    linarith only [hΔ, hmd]
  have htail := defectCoupling_small_tail
    (fun x => softWeightX (E:=E) X goodExtra x / T) softSSize
    (softYSize (defectsInStatus (softBlockEdges E) X)) hw0
    (show (0:ℝ) < (D:ℝ) by exact_mod_cast hD)
    (show (0:ℝ) < (M:ℝ) by exact_mod_cast hM) hDef hedgeBudget hΔ hmean
  rw [← Finset.sum_div] at htail
  have hle := (div_le_iff₀ hT).mp htail
  linarith only [hle]

