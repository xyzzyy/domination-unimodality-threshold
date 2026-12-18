module

public import DominationUnimodality.SoftWindow
public import DominationUnimodality.PrismPhases
public import DominationUnimodality.ExpanderSoftWeights
public import DominationUnimodality.OrdinaryWindowCorrections
public import DominationUnimodality.SoftPhaseMass
public import DominationUnimodality.WeightedWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option synthInstance.maxSize 1024

namespace DominationUnimodality

variable {m a b q : ℕ} {r : Fin m → ℕ} {E : Finset (Fin m × Fin m)}
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The status of a split reference subset. -/
noncomputable def splitStatusOf
    (s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48)) :
    Finset (Fin m ⊕ Fin m) :=
  softStatusOf (expanderBundleChoices s.toLeft.toLeft)

/-- The split reference subset attached to a coupled point. -/
noncomputable def splitPointMap (x : SoftCoupled m a b q r E P) :
    Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48) :=
  ((expanderBundleChoices.symm x.1).disjSum x.2.2.2).disjSum
    (x.2.1 ∪ softForcedSet E x.1)

/-- Reference subsets of the split graph whose status lies in `ℱ`. -/
noncomputable def splitRefFinset (ℱ : Finset (Finset (Fin m ⊕ Fin m))) :
    Finset (Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48)) :=
  Finset.univ.filter (fun s => ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
    splitStatusOf s ∈ ℱ)

theorem card_expanderBundleChoices_symm
    (ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b)) :
    (expanderBundleChoices.symm ch).card = softVarSizeℕ ch := by
  have h := expanderBundleChoices_size (expanderBundleChoices.symm ch)
  rw [Equiv.apply_symm_apply] at h
  exact_mod_cast ((softVarSizeℕ_cast ch).trans h).symm

omit [Fintype P] [DecidableEq P] in
theorem card_splitPointMap (x : SoftCoupled m a b q r E P) :
    (splitPointMap x).card = softSizeℕ x := by
  unfold splitPointMap softSizeℕ
  rw [Finset.card_disjSum, Finset.card_disjSum, card_expanderBundleChoices_symm]
  ring

omit [Fintype P] [DecidableEq P] in
theorem splitStatusOf_splitPointMap (x : SoftCoupled m a b q r E P) :
    splitStatusOf (splitPointMap x) = softStatusOf x.1 := by
  simp [splitStatusOf, splitPointMap]

omit [Fintype P] [DecidableEq P] in
theorem ordinarySplitReference_splitPointMap (x : SoftCoupled m a b q r E P) :
    ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) (splitPointMap x) := by
  unfold ordinarySplitReference splitPointMap softForcedSet
  simp only [Finset.toLeft_disjSum, Finset.toRight_disjSum]
  exact Finset.subset_union_right

theorem card_filter_union_eq {C : Type*} [Fintype C] [DecidableEq C] (F₀ T : Finset C) :
    ((Finset.univ.filter (fun G : Finset C => G ∪ F₀ = T)).card : ℝ) =
      if F₀ ⊆ T then (2:ℝ)^(F₀.card) else 0 := by
  classical
  by_cases hsub : F₀ ⊆ T
  · rw [ite_eq_left hsub]
    have hset : Finset.univ.filter (fun G : Finset C => G ∪ F₀ = T) =
        F₀.powerset.image (fun G₀ => (T \ F₀) ∪ G₀) := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powerset]
      constructor
      · intro hG
        refine ⟨G ∩ F₀, Finset.inter_subset_right, ?_⟩
        ext y
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · intro hy
          rcases hy with ⟨hyT, hyF⟩ | ⟨hyG, -⟩
          · have hy2 : y ∈ G ∪ F₀ := by
              rw [hG]
              exact hyT
            exact (Finset.mem_union.mp hy2).resolve_right hyF
          · exact hyG
        · intro hyG
          by_cases hyF : y ∈ F₀
          · exact Or.inr ⟨hyG, hyF⟩
          · have hyT : y ∈ T := by
              have hy2 : y ∈ G ∪ F₀ := Finset.mem_union_left F₀ hyG
              rw [hG] at hy2
              exact hy2
            exact Or.inl ⟨hyT, hyF⟩
      · rintro ⟨G₀, hG₀, rfl⟩
        rw [Finset.union_assoc, Finset.union_eq_right.mpr hG₀,
          Finset.sdiff_union_of_subset hsub]
    rw [hset, Finset.card_image_of_injOn]
    · rw [Finset.card_powerset]
      push_cast
      ring
    · intro G₀ hG₀ G₁ hG₁ hG
      have hG₀' : G₀ ⊆ F₀ := Finset.mem_powerset.mp (Finset.mem_coe.mp hG₀)
      have hG₁' : G₁ ⊆ F₀ := Finset.mem_powerset.mp (Finset.mem_coe.mp hG₁)
      have hempty : (T \ F₀) ∩ F₀ = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun y hy =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).1).2 (Finset.mem_inter.mp hy).2)
      have h2 := congrArg (fun S : Finset C => S ∩ F₀) hG
      simp only [Finset.union_inter_distrib_right, hempty, Finset.empty_union,
        Finset.inter_eq_left.mpr hG₀', Finset.inter_eq_left.mpr hG₁'] at h2
      exact h2
  · rw [ite_eq_right hsub]
    have hempty : Finset.univ.filter (fun G : Finset C => G ∪ F₀ = T) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro G hG
      rw [Finset.mem_filter] at hG
      have hle : F₀ ⊆ G ∪ F₀ := Finset.subset_union_right
      rw [hG.2] at hle
      exact hsub hle
    rw [hempty]
    simp

theorem softWeightX_fiber_split (X : Finset (Fin m ⊕ Fin m))
    (s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48)) :
    (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E P => splitPointMap x = s),
      softWeightX (E:=E) X (Finset.univ : Finset (Finset P)) x) =
      if (ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          splitStatusOf s = X)
      then (Fintype.card (SoftFill m a b q r) : ℝ) else 0 := by
  classical
  set chs := expanderBundleChoices s.toLeft.toLeft with hchs
  have hiff : ∀ x : SoftCoupled m a b q r E P, splitPointMap x = s ↔
      (x.1 = chs ∧ x.2.2.2 = s.toLeft.toRight ∧
        x.2.1 ∪ softForcedSet E chs = s.toRight) := by
    intro x
    constructor
    · intro hx
      have h1 : expanderBundleChoices.symm x.1 = s.toLeft.toLeft := by
        have hcc := congrArg
          (fun t : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48) =>
            t.toLeft.toLeft) hx
        simpa [splitPointMap] using hcc
      have h2 : x.2.2.2 = s.toLeft.toRight := by
        have hcc := congrArg
          (fun t : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48) =>
            t.toLeft.toRight) hx
        simpa [splitPointMap] using hcc
      have h3 : x.2.1 ∪ softForcedSet E x.1 = s.toRight := by
        have hcc := congrArg
          (fun t : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48) =>
            t.toRight) hx
        simpa [splitPointMap] using hcc
      have hx1 : x.1 = chs := by
        rw [← Equiv.apply_symm_apply expanderBundleChoices x.1, h1]
      rw [hx1] at h3
      exact ⟨hx1, h2, h3⟩
    · rintro ⟨hx1, h2, h3⟩
      have hA : expanderBundleChoices.symm x.1 = s.toLeft.toLeft := by
        rw [hx1, hchs, Equiv.symm_apply_apply]
      calc splitPointMap x
          = ((expanderBundleChoices.symm x.1).disjSum x.2.2.2).disjSum
              (x.2.1 ∪ softForcedSet E x.1) := rfl
        _ = ((s.toLeft.toLeft).disjSum s.toLeft.toRight).disjSum s.toRight := by
            rw [hA, h2, hx1, h3]
        _ = s := by rw [Finset.toLeft_disjSum_toRight, Finset.toLeft_disjSum_toRight]
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E P =>
        splitPointMap x = s), softWeightX (E:=E) X (Finset.univ : Finset (Finset P)) x) =
      ∑ x : SoftCoupled m a b q r E P, softWeightX (E:=E) X (Finset.univ : Finset (Finset P)) x *
        ((if x.1 = chs then (1:ℝ) else 0) *
          (if x.2.1 ∪ softForcedSet E chs = s.toRight then (1:ℝ) else 0) * (1:ℝ) *
          (if x.2.2.2 = s.toLeft.toRight then (1:ℝ) else 0)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hF : splitPointMap x = s
    · obtain ⟨h1, h2, h3⟩ := (hiff x).mp hF
      simp [hF, h1, h2, h3]
    · simp only [hF, ite_false]
      by_cases h1 : x.1 = chs
      · by_cases h2 : x.2.2.2 = s.toLeft.toRight
        · by_cases h3 : x.2.1 ∪ softForcedSet E chs = s.toRight
          · exact absurd ((hiff x).mpr ⟨h1, h2, h3⟩) hF
          · simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
  rw [hsum, softWeightX_sum_split' (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X Finset.univ
    (fun ch => if ch = chs then (1:ℝ) else 0)
    (fun G => if G ∪ softForcedSet E chs = s.toRight then (1:ℝ) else 0)
    (fun _ => (1:ℝ))
    (fun e => if e = s.toLeft.toRight then (1:ℝ) else 0)]
  have hA : (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
      softWp (E:=E) X ch * (if ch = chs then (1:ℝ) else 0)) = softWp (E:=E) X chs := by
    have hterm : ∀ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        softWp (E:=E) X ch * (if ch = chs then (1:ℝ) else 0) =
          (if ch = chs then softWp (E:=E) X ch else 0) := by
      intro ch
      by_cases hc : ch = chs <;> simp [hc]
    rw [Finset.sum_congr rfl (fun ch _ => hterm ch), Finset.sum_ite_eq']
    simp
  have hC : (∑ G : Finset (ExpanderClauses E q r 48),
      (if G ∪ softForcedSet E chs = s.toRight then (1:ℝ) else 0)) =
      if softForcedSet E chs ⊆ s.toRight then (2:ℝ)^((softForcedSet E chs).card) else 0 := by
    calc (∑ G : Finset (ExpanderClauses E q r 48),
          (if G ∪ softForcedSet E chs = s.toRight then (1:ℝ) else 0))
        = ((Finset.univ.filter (fun G : Finset (ExpanderClauses E q r 48) =>
            G ∪ softForcedSet E chs = s.toRight)).card : ℝ) := by
          rw [← Finset.sum_filter]
          simp
      _ = if softForcedSet E chs ⊆ s.toRight then (2:ℝ)^((softForcedSet E chs).card) else 0 :=
          card_filter_union_eq _ _
  have hD : (∑ g : SoftFill m a b q r, (1:ℝ)) =
      (Fintype.card (SoftFill m a b q r) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hB : (∑ e : Finset P,
      (if e ∈ (Finset.univ : Finset (Finset P)) then
        (if e = s.toLeft.toRight then (1:ℝ) else 0) else 0)) = 1 := by
    simp
  rw [hA, hC, hD, hB]
  have hsub_iff : (softForcedSet E chs ⊆ s.toRight) ↔
      ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s := by
    unfold ordinarySplitReference softForcedSet
    rw [hchs, Equiv.symm_apply_apply]
  by_cases href : ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s
  · by_cases hstatus : splitStatusOf s = X
    · rw [ite_eq_left (show ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          splitStatusOf s = X from ⟨href, hstatus⟩),
        ite_eq_left (show softForcedSet E chs ⊆ s.toRight from hsub_iff.mpr href)]
      have hstat : softStatusOf chs = X := hstatus
      unfold softWp
      rw [ite_eq_left hstat]
      simp only [mul_one, ← mul_pow]
      have h12 : ((1/2 : ℝ) * 2) = 1 := by norm_num
      rw [h12, one_pow, one_mul]
    · rw [ite_eq_right (show ¬ (ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          splitStatusOf s = X) from fun h => hstatus h.2)]
      have hstat : softStatusOf chs ≠ X := hstatus
      unfold softWp
      rw [ite_eq_right hstat]
      simp
  · rw [ite_eq_right (show ¬ (ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
        splitStatusOf s = X) from fun h => href h.1),
      ite_eq_right (show ¬ softForcedSet E chs ⊆ s.toRight from fun h => href (hsub_iff.mp h))]
    simp

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The status of an anchored reference subset. -/
noncomputable def anchorStatusOf
    (s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ (ExpanderClauses E q r 48 ⊕ A))) :
    Finset (Fin m ⊕ Fin m) :=
  softStatusOf (expanderBundleChoices s.toLeft.toLeft)

/-- The anchored reference subset attached to a coupled point. -/
noncomputable def anchorPointMap (x : SoftCoupled m a b q r E (P ⊕ A)) :
    Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ (ExpanderClauses E q r 48 ⊕ A)) :=
  ((expanderBundleChoices.symm x.1).disjSum x.2.2.2.toLeft).disjSum
    ((x.2.1 ∪ softForcedSet E x.1).disjSum x.2.2.2.toRight)

/-- Extra choices that select at least one anchor. -/
noncomputable def anchorGoodExtra : Finset (Finset (P ⊕ A)) :=
  Finset.univ.filter (fun e => e.toRight.Nonempty)

/-- Reference subsets of the anchored graph whose status lies in `ℱ`. -/
noncomputable def anchorRefFinset (ℱ : Finset (Finset (Fin m ⊕ Fin m))) :
    Finset (Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
      (ExpanderClauses E q r 48 ⊕ A))) :=
  Finset.univ.filter (fun s =>
    ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
      anchorStatusOf s ∈ ℱ)

theorem card_e_toLeft_add_toRight {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : Finset (α ⊕ β)) :
    e.toLeft.card + e.toRight.card = e.card := by
  rw [← Finset.card_disjSum]
  congr 1
  exact Finset.toLeft_disjSum_toRight

omit [Fintype P] [Fintype A] in
theorem card_anchorPointMap (x : SoftCoupled m a b q r E (P ⊕ A)) :
    (anchorPointMap x).card = softSizeℕ x := by
  unfold anchorPointMap softSizeℕ
  rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_disjSum,
    card_expanderBundleChoices_symm]
  have h2 := card_e_toLeft_add_toRight x.2.2.2
  omega

omit [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] in
theorem anchorStatusOf_anchorPointMap (x : SoftCoupled m a b q r E (P ⊕ A)) :
    anchorStatusOf (anchorPointMap x) = softStatusOf x.1 := by
  simp [anchorStatusOf, anchorPointMap]

omit [Fintype P] [DecidableEq P] in
theorem softSSize_eq_card_splitPointMap (x : SoftCoupled m a b q r E P) :
    softSSize x = ((splitPointMap x).card : ℝ) := by
  rw [softSSize, card_splitPointMap]

omit [Fintype P] [Fintype A] in
theorem softSSize_eq_card_anchorPointMap (x : SoftCoupled m a b q r E (P ⊕ A)) :
    softSSize x = ((anchorPointMap x).card : ℝ) := by
  rw [softSSize, card_anchorPointMap]

theorem card_softFill_pos (hw : ∀ v, 0 < expanderWidths m a b v) :
    0 < Fintype.card (SoftFill m a b q r) :=
  Fintype.card_pos_iff.mpr ⟨fun v _ =>
    ⟨Finset.univ, ⟨⟨0, hw v⟩, Finset.mem_univ _⟩⟩⟩

omit [DecidableEq P] in
theorem splitRefFinset_univ :
    splitRefFinset (Finset.univ : Finset (Finset (Fin m ⊕ Fin m))) =
      Finset.univ.filter (fun s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
        ExpanderClauses E q r 48) =>
        ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s) := by
  simp [splitRefFinset]

omit [DecidableEq P] [DecidableEq A] in
theorem anchorRefFinset_univ :
    anchorRefFinset (Finset.univ : Finset (Finset (Fin m ⊕ Fin m))) =
      Finset.univ.filter (fun s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
        (ExpanderClauses E q r 48 ⊕ A)) =>
        ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s) := by
  simp [anchorRefFinset]

omit [DecidableEq P] in
theorem toLeft_nonempty_of_mem_splitRefFinset {ℱ : Finset (Finset (Fin m ⊕ Fin m))}
    (hq : 0 < q) (hr : ∀ j, 0 < r j)
    (huniv : (Finset.univ : Finset (Fin m ⊕ Fin m)) ∉ ℱ)
    {s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48)}
    (hs : s ∈ splitRefFinset ℱ) :
    s.toLeft.toLeft.Nonempty := by
  rw [splitRefFinset, Finset.mem_filter] at hs
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  apply huniv
  have hstat : splitStatusOf s = Finset.univ := by
    unfold splitStatusOf
    rw [hne]
    unfold softStatusOf
    rw [expanderBundleChoices_softStatus]
    exact expanderStatusOf_empty hq hr
  rw [hstat] at hs
  exact hs.2.2

omit [DecidableEq P] [DecidableEq A] in
theorem toLeft_nonempty_of_mem_anchorRefFinset {ℱ : Finset (Finset (Fin m ⊕ Fin m))}
    (hq : 0 < q) (hr : ∀ j, 0 < r j)
    (huniv : (Finset.univ : Finset (Fin m ⊕ Fin m)) ∉ ℱ)
    {s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ (ExpanderClauses E q r 48 ⊕ A))}
    (hs : s ∈ anchorRefFinset ℱ) :
    s.toLeft.toLeft.Nonempty := by
  rw [anchorRefFinset, Finset.mem_filter] at hs
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  apply huniv
  have hstat : anchorStatusOf s = Finset.univ := by
    unfold anchorStatusOf
    rw [hne]
    unfold softStatusOf
    rw [expanderBundleChoices_softStatus]
    exact expanderStatusOf_empty hq hr
  rw [hstat] at hs
  exact hs.2.2

theorem softWeightX_sum_splitRefFinset (ℱ : Finset (Finset (Fin m ⊕ Fin m))) :
    (∑ X ∈ ℱ, ∑ x : SoftCoupled m a b q r E P, softWeightX (E:=E) X (Finset.univ : Finset (Finset P)) x) =
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).card : ℝ) := by
  classical
  have hX : ∀ X : Finset (Fin m ⊕ Fin m),
      (∑ x : SoftCoupled m a b q r E P, softWeightX (E:=E) X (Finset.univ : Finset (Finset P)) x) =
        ∑ s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48),
          (if (ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
              splitStatusOf s = X)
            then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) := by
    intro X
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (SoftCoupled m a b q r E P)))
      (t := (Finset.univ :
        Finset (Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48))))
      (g := splitPointMap) (fun x _ => Finset.mem_univ _)
      (fun x => softWeightX (E:=E) X (Finset.univ : Finset (Finset P)) x)]
    apply Finset.sum_congr rfl
    intro s _
    exact softWeightX_fiber_split X s
  rw [Finset.sum_congr rfl (fun X _ => hX X), Finset.sum_comm]
  have hinner : ∀ s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
        ExpanderClauses E q r 48),
      (∑ X ∈ ℱ, (if (ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          splitStatusOf s = X)
        then (Fintype.card (SoftFill m a b q r) : ℝ) else 0)) =
      (if (ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          splitStatusOf s ∈ ℱ)
        then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) := by
    intro s
    by_cases href : ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s
    · by_cases hstat : splitStatusOf s ∈ ℱ
      · rw [ite_eq_left ⟨href, hstat⟩]
        have hterm : ∀ X ∈ ℱ,
            (if (ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
                splitStatusOf s = X)
              then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) =
            (if splitStatusOf s = X then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) := by
          intro X _
          by_cases hX : splitStatusOf s = X <;> simp [href, hX]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left hstat]
      · rw [ite_eq_right (fun h => hstat h.2)]
        apply Finset.sum_eq_zero
        intro X hX
        exact ite_eq_right (fun h : ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          splitStatusOf s = X => hstat (h.2.symm ▸ hX))
    · rw [ite_eq_right (fun h => href h.1)]
      apply Finset.sum_eq_zero
      intro X _
      exact ite_eq_right (fun h => href h.1)
  rw [Finset.sum_congr rfl (fun s _ => hinner s), splitRefFinset, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  exact mul_comm _ _

theorem expanderSoftFamilyMass_eq_sum (ℱ : Finset (Finset (Fin m ⊕ Fin m))) :
    expanderSoftFamilyMass E a b q 48 r ℱ =
      ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        (if softStatusOf ch ∈ ℱ then (1/2 : ℝ)^((softForcedSet E ch).card) else 0) := by
  classical
  have hstat : ∀ p : Finset (ExpanderVariables m a b q r),
      softStatusOf (expanderBundleChoices p) =
        (leftBadBlocks p).disjSum (rightBadBlocks p) :=
    fun p => expanderBundleChoices_softStatus p
  have hforced : ∀ p : Finset (ExpanderVariables m a b q r),
      softForcedSet E (expanderBundleChoices p) =
        forcedClauses (expanderNeighborhood (E:=E) (t:=48)) p := by
    intro p
    unfold softForcedSet
    rw [Equiv.symm_apply_apply]
  unfold expanderSoftFamilyMass
  rw [Finset.sum_filter]
  refine Fintype.sum_equiv expanderBundleChoices _ _ (fun p => ?_)
  by_cases hc : (leftBadBlocks p).disjSum (rightBadBlocks p) ∈ ℱ
  · have hc2 : softStatusOf (expanderBundleChoices p) ∈ ℱ := (hstat p).symm ▸ hc
    rw [ite_eq_left hc, ite_eq_left hc2, hforced p, Real.rpow_natCast]
  · have hc2 : softStatusOf (expanderBundleChoices p) ∉ ℱ :=
      fun h => hc (hstat p ▸ h)
    rw [ite_eq_right hc, ite_eq_right hc2]

theorem sum_softWeightX_eq (ℱ : Finset (Finset (Fin m ⊕ Fin m)))
    {Xtra : Type*} [Fintype Xtra] [DecidableEq Xtra] (goodExtra : Finset (Finset Xtra)) :
    (∑ X ∈ ℱ, ∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) =
      ((goodExtra.card : ℝ) * (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ)) *
        expanderSoftFamilyMass E a b q 48 r ℱ := by
  classical
  have hswap : (∑ X ∈ ℱ, ∑ ch : BlockBundlePick (expanderBundleNumbers q r)
        (expanderWidths m a b),
      (1/2:ℝ)^((softForcedSet E ch).card) * (if softStatusOf ch = X then (1:ℝ) else 0)) =
      ∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        (if softStatusOf ch ∈ ℱ then (1/2:ℝ)^((softForcedSet E ch).card) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ch _
    by_cases hst : softStatusOf ch ∈ ℱ
    · have h0 : ∀ X ∈ ℱ, X ≠ softStatusOf ch →
          (1/2:ℝ)^((softForcedSet E ch).card) *
            (if softStatusOf ch = X then (1:ℝ) else 0) = 0 := by
        intro X _ hne
        rw [ite_eq_right (fun h : softStatusOf ch = X => hne h.symm), mul_zero]
      rw [Finset.sum_eq_single (softStatusOf ch) h0 (fun h => absurd hst h)]
      simp [hst]
    · have h0 : (∑ X ∈ ℱ, (1/2:ℝ)^((softForcedSet E ch).card) *
          (if softStatusOf ch = X then (1:ℝ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro X hX
        rw [ite_eq_right (fun h : softStatusOf ch = X => hst (h.symm ▸ hX)), mul_zero]
      rw [h0]
      simp [hst]
  have hX : ∀ X : Finset (Fin m ⊕ Fin m),
      (∑ x : SoftCoupled m a b q r E Xtra, softWeightX (E:=E) X goodExtra x) =
        (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
          (1/2:ℝ)^((softForcedSet E ch).card) *
            (if softStatusOf ch = X then (1:ℝ) else 0)) *
          (goodExtra.card : ℝ) * (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
          (Fintype.card (SoftFill m a b q r) : ℝ) :=
    fun X => softWeightX_sum X goodExtra
  rw [Finset.sum_congr rfl (fun X _ => hX X), expanderSoftFamilyMass_eq_sum, ← hswap,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

theorem five_mul_splitRefFinset_le (hw : ∀ v, 0 < expanderWidths m a b v)
    {ℱ : Finset (Finset (Fin m ⊕ Fin m))}
    (hmass : (12/25 : ℝ) * expanderSoftFamilyMass E a b q 48 r Finset.univ ≤
      expanderSoftFamilyMass E a b q 48 r ℱ) :
    5 * (splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) Finset.univ).card ≤
      12 * (splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).card := by
  classical
  have hfill : (0:ℝ) < (Fintype.card (SoftFill m a b q r) : ℝ) := by
    exact_mod_cast card_softFill_pos hw
  have haggℱ := softWeightX_sum_splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ
  have haggU := softWeightX_sum_splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P)
    (Finset.univ : Finset (Finset (Fin m ⊕ Fin m)))
  have hmassℱ := sum_softWeightX_eq (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (Xtra:=P) ℱ
    (Finset.univ : Finset (Finset P))
  have hmassU := sum_softWeightX_eq (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (Xtra:=P)
    (Finset.univ : Finset (Finset (Fin m ⊕ Fin m))) (Finset.univ : Finset (Finset P))
  have e1 : (((Finset.univ : Finset (Finset P)).card : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ)) *
        expanderSoftFamilyMass E a b q 48 r ℱ =
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).card : ℝ) :=
    hmassℱ.symm.trans haggℱ
  have e2 : (((Finset.univ : Finset (Finset P)).card : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ)) *
        expanderSoftFamilyMass E a b q 48 r Finset.univ =
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P)
          Finset.univ).card : ℝ) :=
    hmassU.symm.trans haggU
  have hK : (0:ℝ) ≤ (((Finset.univ : Finset (Finset P)).card : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ)) := by positivity
  have hineq := mul_le_mul_of_nonneg_left hmass hK
  have hring : (((Finset.univ : Finset (Finset P)).card : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ)) *
        ((12/25 : ℝ) * expanderSoftFamilyMass E a b q 48 r Finset.univ) =
      (12/25 : ℝ) * ((((Finset.univ : Finset (Finset P)).card : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ)) *
        expanderSoftFamilyMass E a b q 48 r Finset.univ) := by ring
  rw [hring, e2, e1] at hineq
  have h4 : (Fintype.card (SoftFill m a b q r) : ℝ) * ((12/25 : ℝ) *
        ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P)
          Finset.univ).card : ℝ)) ≤
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).card : ℝ) := by
    have hring2 : (12/25 : ℝ) * ((Fintype.card (SoftFill m a b q r) : ℝ) *
        ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P)
          Finset.univ).card : ℝ)) =
        (Fintype.card (SoftFill m a b q r) : ℝ) * ((12/25 : ℝ) *
          ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P)
            Finset.univ).card : ℝ)) := by ring
    rw [← hring2]
    exact hineq
  have h5 := le_of_mul_le_mul_left h4 hfill
  have hT : (0:ℝ) ≤ ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P)
      Finset.univ).card : ℝ) := Nat.cast_nonneg _
  have h6 : (5:ℝ) * ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P)
        Finset.univ).card : ℝ) ≤
      12 * ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).card : ℝ) := by
    linarith only [h5, hT]
  exact_mod_cast h6

theorem softWeightX_fiber_anchor (X : Finset (Fin m ⊕ Fin m))
    (s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ (ExpanderClauses E q r 48 ⊕ A))) :
    (∑ x ∈ Finset.univ.filter
        (fun x : SoftCoupled m a b q r E (P ⊕ A) => anchorPointMap x = s),
      softWeightX (E:=E) X anchorGoodExtra x) =
      if (ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          anchorStatusOf s = X)
      then (Fintype.card (SoftFill m a b q r) : ℝ) else 0 := by
  classical
  set chs := expanderBundleChoices s.toLeft.toLeft with hchs
  have hiff : ∀ x : SoftCoupled m a b q r E (P ⊕ A), anchorPointMap x = s ↔
      (x.1 = chs ∧ x.2.2.2.toLeft = s.toLeft.toRight ∧
        x.2.2.2.toRight = s.toRight.toRight ∧
        x.2.1 ∪ softForcedSet E chs = s.toRight.toLeft) := by
    intro x
    constructor
    · intro hx
      have h1 : expanderBundleChoices.symm x.1 = s.toLeft.toLeft := by
        have hcc := congrArg
          (fun t : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
            (ExpanderClauses E q r 48 ⊕ A)) => t.toLeft.toLeft) hx
        simpa [anchorPointMap] using hcc
      have h2 : x.2.2.2.toLeft = s.toLeft.toRight := by
        have hcc := congrArg
          (fun t : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
            (ExpanderClauses E q r 48 ⊕ A)) => t.toLeft.toRight) hx
        simpa [anchorPointMap] using hcc
      have h3 : x.2.2.2.toRight = s.toRight.toRight := by
        have hcc := congrArg
          (fun t : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
            (ExpanderClauses E q r 48 ⊕ A)) => t.toRight.toRight) hx
        simpa [anchorPointMap] using hcc
      have h4 : x.2.1 ∪ softForcedSet E x.1 = s.toRight.toLeft := by
        have hcc := congrArg
          (fun t : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
            (ExpanderClauses E q r 48 ⊕ A)) => t.toRight.toLeft) hx
        simpa [anchorPointMap] using hcc
      have hx1 : x.1 = chs := by
        rw [← Equiv.apply_symm_apply expanderBundleChoices x.1, h1]
      rw [hx1] at h4
      exact ⟨hx1, h2, h3, h4⟩
    · rintro ⟨hx1, h2, h3, h4⟩
      have hA : expanderBundleChoices.symm x.1 = s.toLeft.toLeft := by
        rw [hx1, hchs, Equiv.symm_apply_apply]
      calc anchorPointMap x
          = ((expanderBundleChoices.symm x.1).disjSum x.2.2.2.toLeft).disjSum
              ((x.2.1 ∪ softForcedSet E x.1).disjSum x.2.2.2.toRight) := rfl
        _ = ((s.toLeft.toLeft).disjSum s.toLeft.toRight).disjSum
              (s.toRight.toLeft.disjSum s.toRight.toRight) := by rw [hA, h2, h3, hx1, h4]
        _ = s := by
            rw [Finset.toLeft_disjSum_toRight, Finset.toLeft_disjSum_toRight,
              Finset.toLeft_disjSum_toRight]
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E (P ⊕ A) =>
        anchorPointMap x = s), softWeightX (E:=E) X anchorGoodExtra x) =
      ∑ x : SoftCoupled m a b q r E (P ⊕ A), softWeightX (E:=E) X anchorGoodExtra x *
        ((if x.1 = chs then (1:ℝ) else 0) *
          (if x.2.1 ∪ softForcedSet E chs = s.toRight.toLeft then (1:ℝ) else 0) * (1:ℝ) *
          (if x.2.2.2.toLeft = s.toLeft.toRight ∧ x.2.2.2.toRight = s.toRight.toRight
            then (1:ℝ) else 0)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hF : anchorPointMap x = s
    · obtain ⟨h1, h2, h3, h4⟩ := (hiff x).mp hF
      simp [hF, h1, h2, h3, h4]
    · simp only [hF, ite_false]
      by_cases h1 : x.1 = chs
      · by_cases h2 : x.2.2.2.toLeft = s.toLeft.toRight
        · by_cases h3 : x.2.2.2.toRight = s.toRight.toRight
          · by_cases h4 : x.2.1 ∪ softForcedSet E chs = s.toRight.toLeft
            · exact absurd ((hiff x).mpr ⟨h1, h2, h3, h4⟩) hF
            · simp [h1, h2, h3, h4]
          · simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
  rw [hsum, softWeightX_sum_split' (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) X anchorGoodExtra
    (fun ch => if ch = chs then (1:ℝ) else 0)
    (fun G => if G ∪ softForcedSet E chs = s.toRight.toLeft then (1:ℝ) else 0)
    (fun _ => (1:ℝ))
    (fun e => if e.toLeft = s.toLeft.toRight ∧ e.toRight = s.toRight.toRight
      then (1:ℝ) else 0)]
  have hA : (∑ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
      softWp (E:=E) X ch * (if ch = chs then (1:ℝ) else 0)) = softWp (E:=E) X chs := by
    have hterm : ∀ ch : BlockBundlePick (expanderBundleNumbers q r) (expanderWidths m a b),
        softWp (E:=E) X ch * (if ch = chs then (1:ℝ) else 0) =
          (if ch = chs then softWp (E:=E) X ch else 0) := by
      intro ch
      by_cases hc : ch = chs <;> simp [hc]
    rw [Finset.sum_congr rfl (fun ch _ => hterm ch), Finset.sum_ite_eq']
    simp
  have hC : (∑ G : Finset (ExpanderClauses E q r 48),
      (if G ∪ softForcedSet E chs = s.toRight.toLeft then (1:ℝ) else 0)) =
      if softForcedSet E chs ⊆ s.toRight.toLeft then (2:ℝ)^((softForcedSet E chs).card) else 0 := by
    calc (∑ G : Finset (ExpanderClauses E q r 48),
          (if G ∪ softForcedSet E chs = s.toRight.toLeft then (1:ℝ) else 0))
        = ((Finset.univ.filter (fun G : Finset (ExpanderClauses E q r 48) =>
            G ∪ softForcedSet E chs = s.toRight.toLeft)).card : ℝ) := by
          rw [← Finset.sum_filter]
          simp
      _ = if softForcedSet E chs ⊆ s.toRight.toLeft then (2:ℝ)^((softForcedSet E chs).card) else 0 :=
          card_filter_union_eq _ _
  have hD : (∑ g : SoftFill m a b q r, (1:ℝ)) =
      (Fintype.card (SoftFill m a b q r) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hB : (∑ e : Finset (P ⊕ A),
      (if e ∈ anchorGoodExtra then
        (if e.toLeft = s.toLeft.toRight ∧ e.toRight = s.toRight.toRight then (1:ℝ) else 0)
        else 0)) =
      if s.toRight.toRight.Nonempty then (1:ℝ) else 0 := by
    by_cases hR : s.toRight.toRight.Nonempty
    · rw [ite_eq_left hR]
      have he0L : ((s.toLeft.toRight).disjSum s.toRight.toRight).toLeft = s.toLeft.toRight :=
        Finset.toLeft_disjSum
      have he0R : ((s.toLeft.toRight).disjSum s.toRight.toRight).toRight = s.toRight.toRight :=
        Finset.toRight_disjSum
      have he0mem : (s.toLeft.toRight).disjSum s.toRight.toRight ∈ anchorGoodExtra := by
        unfold anchorGoodExtra
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [Finset.toRight_disjSum]; exact hR⟩
      have h0 : ∀ b ∈ (Finset.univ : Finset (Finset (P ⊕ A))),
          b ≠ (s.toLeft.toRight).disjSum s.toRight.toRight →
          (if b ∈ anchorGoodExtra then
            (if b.toLeft = s.toLeft.toRight ∧ b.toRight = s.toRight.toRight then (1:ℝ) else 0)
            else 0) = 0 := by
        intro b _ hbne
        by_cases hbG : b ∈ anchorGoodExtra
        · rw [ite_eq_left hbG, ite_eq_right (fun h => hbne (by
            calc b = b.toLeft.disjSum b.toRight := Finset.toLeft_disjSum_toRight.symm
              _ = (s.toLeft.toRight).disjSum s.toRight.toRight := by rw [h.1, h.2]))]
        · rw [ite_eq_right hbG]
      rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) h0, ite_eq_left he0mem,
        ite_eq_left ⟨he0L, he0R⟩]
    · rw [ite_eq_right hR]
      apply Finset.sum_eq_zero
      intro e _
      by_cases he : e ∈ anchorGoodExtra
      · rw [ite_eq_left he]
        have he2 : e.toRight.Nonempty := by
          unfold anchorGoodExtra at he
          exact (Finset.mem_filter.mp he).2
        by_cases hc : e.toLeft = s.toLeft.toRight ∧ e.toRight = s.toRight.toRight
        · exact absurd (hc.2 ▸ he2) hR
        · rw [ite_eq_right hc]
      · rw [ite_eq_right he]
  rw [hA, hC, hD, hB]
  have hsub_iff : (softForcedSet E chs ⊆ s.toRight.toLeft ∧ s.toRight.toRight.Nonempty) ↔
      ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s := by
    unfold ordinaryAnchorReference softForcedSet
    rw [hchs, Equiv.symm_apply_apply]
  by_cases href : ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s
  · by_cases hstatus : anchorStatusOf s = X
    · obtain ⟨hsub, hne⟩ := hsub_iff.mpr href
      rw [ite_eq_left (show ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
            anchorStatusOf s = X from ⟨href, hstatus⟩),
          ite_eq_left hsub, ite_eq_left hne]
      have hstat : softStatusOf chs = X := hstatus
      unfold softWp
      rw [ite_eq_left hstat]
      simp only [mul_one, ← mul_pow]
      have h12 : ((1/2 : ℝ) * 2) = 1 := by norm_num
      rw [h12, one_pow, one_mul]
    · rw [ite_eq_right (show ¬ (ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
            anchorStatusOf s = X) from fun h => hstatus h.2)]
      have hstat : softStatusOf chs ≠ X := hstatus
      unfold softWp
      rw [ite_eq_right hstat]
      simp
  · rw [ite_eq_right (show ¬ (ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          anchorStatusOf s = X) from fun h => href h.1)]
    by_cases hsub : softForcedSet E chs ⊆ s.toRight.toLeft
    · have hne : ¬ s.toRight.toRight.Nonempty := fun hn => href (hsub_iff.mp ⟨hsub, hn⟩)
      rw [ite_eq_right hne]
      simp
    · rw [ite_eq_right hsub]
      simp

theorem softWeightX_sum_anchorRefFinset (ℱ : Finset (Finset (Fin m ⊕ Fin m))) :
    (∑ X ∈ ℱ, ∑ x : SoftCoupled m a b q r E (P ⊕ A),
      softWeightX (E:=E) X anchorGoodExtra x) =
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).card : ℝ) := by
  classical
  have hX : ∀ X : Finset (Fin m ⊕ Fin m),
      (∑ x : SoftCoupled m a b q r E (P ⊕ A), softWeightX (E:=E) X anchorGoodExtra x) =
        ∑ s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
            (ExpanderClauses E q r 48 ⊕ A)),
          (if (ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
              anchorStatusOf s = X)
            then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) := by
    intro X
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (SoftCoupled m a b q r E (P ⊕ A))))
      (t := (Finset.univ :
        Finset (Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
          (ExpanderClauses E q r 48 ⊕ A)))))
      (g := anchorPointMap) (fun x _ => Finset.mem_univ _)
      (fun x => softWeightX (E:=E) X anchorGoodExtra x)]
    apply Finset.sum_congr rfl
    intro s _
    exact softWeightX_fiber_anchor X s
  rw [Finset.sum_congr rfl (fun X _ => hX X), Finset.sum_comm]
  have hinner : ∀ s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
        (ExpanderClauses E q r 48 ⊕ A)),
      (∑ X ∈ ℱ, (if (ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          anchorStatusOf s = X)
        then (Fintype.card (SoftFill m a b q r) : ℝ) else 0)) =
      (if (ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          anchorStatusOf s ∈ ℱ)
        then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) := by
    intro s
    by_cases href : ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s
    · by_cases hstat : anchorStatusOf s ∈ ℱ
      · rw [ite_eq_left ⟨href, hstat⟩]
        have hterm : ∀ X ∈ ℱ,
            (if (ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
                anchorStatusOf s = X)
              then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) =
            (if anchorStatusOf s = X then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) := by
          intro X _
          by_cases hX : anchorStatusOf s = X <;> simp [href, hX]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left hstat]
      · rw [ite_eq_right (fun h => hstat h.2)]
        apply Finset.sum_eq_zero
        intro X hX
        exact ite_eq_right (fun h : ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          anchorStatusOf s = X => hstat (h.2.symm ▸ hX))
    · rw [ite_eq_right (fun h => href h.1)]
      apply Finset.sum_eq_zero
      intro X _
      exact ite_eq_right (fun h => href h.1)
  rw [Finset.sum_congr rfl (fun s _ => hinner s), anchorRefFinset, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  exact mul_comm _ _

theorem twelve_mul_anchorRefFinset_le (hw : ∀ v, 0 < expanderWidths m a b v)
    {ℱ : Finset (Finset (Fin m ⊕ Fin m))}
    (hmass : (12/25 : ℝ) * expanderSoftFamilyMass E a b q 48 r Finset.univ ≤
      expanderSoftFamilyMass E a b q 48 r ℱ) :
    12 * (anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) Finset.univ).card ≤
      25 * (anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).card := by
  classical
  have hfill : (0:ℝ) < (Fintype.card (SoftFill m a b q r) : ℝ) := by
    exact_mod_cast card_softFill_pos hw
  have haggℱ := softWeightX_sum_anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P)
    (A:=A) ℱ
  have haggU := softWeightX_sum_anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P)
    (A:=A) (Finset.univ : Finset (Finset (Fin m ⊕ Fin m)))
  have hmassℱ := sum_softWeightX_eq (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (Xtra:=P ⊕ A) ℱ
    (anchorGoodExtra (P:=P) (A:=A))
  have hmassU := sum_softWeightX_eq (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (Xtra:=P ⊕ A)
    (Finset.univ : Finset (Finset (Fin m ⊕ Fin m))) (anchorGoodExtra (P:=P) (A:=A))
  have e1 : (((anchorGoodExtra (P:=P) (A:=A)).card : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ)) *
        expanderSoftFamilyMass E a b q 48 r ℱ =
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).card : ℝ) :=
    hmassℱ.symm.trans haggℱ
  have e2 : (((anchorGoodExtra (P:=P) (A:=A)).card : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ)) *
        expanderSoftFamilyMass E a b q 48 r Finset.univ =
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A)
          Finset.univ).card : ℝ) :=
    hmassU.symm.trans haggU
  have hK : (0:ℝ) ≤ (((anchorGoodExtra (P:=P) (A:=A)).card : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ)) := by positivity
  have hineq := mul_le_mul_of_nonneg_left hmass hK
  have hring : (((anchorGoodExtra (P:=P) (A:=A)).card : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ)) *
        ((12/25 : ℝ) * expanderSoftFamilyMass E a b q 48 r Finset.univ) =
      (12/25 : ℝ) * ((((anchorGoodExtra (P:=P) (A:=A)).card : ℝ) *
        (2:ℝ)^(Fintype.card (ExpanderClauses E q r 48)) *
        (Fintype.card (SoftFill m a b q r) : ℝ)) *
        expanderSoftFamilyMass E a b q 48 r Finset.univ) := by ring
  rw [hring, e2, e1] at hineq
  have h4 : (Fintype.card (SoftFill m a b q r) : ℝ) * ((12/25 : ℝ) *
        ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A)
          Finset.univ).card : ℝ)) ≤
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).card : ℝ) := by
    have hring2 : (12/25 : ℝ) * ((Fintype.card (SoftFill m a b q r) : ℝ) *
        ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A)
          Finset.univ).card : ℝ)) =
        (Fintype.card (SoftFill m a b q r) : ℝ) * ((12/25 : ℝ) *
          ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A)
            Finset.univ).card : ℝ)) := by ring
    rw [← hring2]
    exact hineq
  have h5 := le_of_mul_le_mul_left h4 hfill
  have hT : (0:ℝ) ≤ ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A)
      Finset.univ).card : ℝ) := Nat.cast_nonneg _
  have h6 : (12:ℝ) * ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A)
        Finset.univ).card : ℝ) ≤
      25 * ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).card : ℝ) := by
    linarith only [h5, hT]
  exact_mod_cast h6

theorem windowWeightX_sum_split {Δ mean : ℝ} (X : Finset (Fin m ⊕ Fin m)) :
    (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E P =>
        |softSSize x - mean| ≤ Δ / 16),
      softWeightX (E:=E) X (Finset.univ : Finset (Finset P)) x) =
    ∑ s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48),
      (if (ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          splitStatusOf s = X ∧ |(s.card : ℝ) - mean| ≤ Δ / 16)
        then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun x : SoftCoupled m a b q r E P =>
      |softSSize x - mean| ≤ Δ / 16))
    (t := (Finset.univ :
      Finset (Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48))))
    (g := splitPointMap) (fun x _ => Finset.mem_univ _)
    (fun x => softWeightX (E:=E) X (Finset.univ : Finset (Finset P)) x)]
  apply Finset.sum_congr rfl
  intro s _
  have hset : (Finset.univ.filter (fun x : SoftCoupled m a b q r E P =>
        |softSSize x - mean| ≤ Δ / 16)).filter
        (fun x => splitPointMap x = s) =
      if |(s.card : ℝ) - mean| ≤ Δ / 16
        then Finset.univ.filter (fun x : SoftCoupled m a b q r E P => splitPointMap x = s)
        else ∅ := by
    by_cases hcond : |(s.card : ℝ) - mean| ≤ Δ / 16
    · rw [ite_eq_left hcond]
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, hmap⟩
        exact hmap
      · intro hmap
        refine ⟨?_, hmap⟩
        rw [softSSize_eq_card_splitPointMap, hmap]
        exact hcond
    · rw [ite_eq_right hcond]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨⟨-, hle⟩, hmap⟩ := hx
      rw [softSSize_eq_card_splitPointMap, hmap] at hle
      exact hcond hle
  rw [hset]
  by_cases href : ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
      splitStatusOf s = X <;>
    by_cases hcond : |(s.card : ℝ) - mean| ≤ Δ / 16
  · rw [ite_eq_left hcond, ite_eq_left ⟨href.1, href.2, hcond⟩]
    exact (softWeightX_fiber_split X s).trans (ite_eq_left href)
  · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond h.2.2)]
    simp
  · rw [ite_eq_left hcond, ite_eq_right (fun h => href ⟨h.1, h.2.1⟩)]
    exact (softWeightX_fiber_split X s).trans (ite_eq_right href)
  · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond h.2.2)]
    simp

theorem splitRefFinset_window_le {D M : ℕ} {center gap Δ : ℝ}
    (hwidth14 : ∀ v, 14 ≤ expanderWidths m a b v)
    (hnum_le : ∀ v, expanderBundleNumbers q r v ≤ 710 * 2^(expanderWidths m a b v))
    (hqpos : ∀ v, 0 < expanderBundleNumbers q r v)
    (hwidth_d : ∀ v, expanderWidths m a b v ≤ D)
    (ℱ : Finset (Finset (Fin m ⊕ Fin m)))
    (hD : 0 < D) (hM : 0 < M)
    (hlight : ∀ X ∈ ℱ, 1024 * (defectsInStatus (softBlockEdges E) X).card < M)
    (hedgeBudget : 2 * 48 * (E.card : ℝ) ≤ (D:ℝ) * (M:ℝ) / 1024)
    (hΔ : 100 * (M:ℝ) * (D:ℝ) ≤ Δ)
    (hΔgap : Δ ≤ gap)
    (hgap : 64 ≤ gap)
    (hdrift : ∀ X ∈ ℱ, |softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
        (Finset.univ : Finset (Finset P)) X - center| ≤ Δ / 32)
    (hVar : ∀ X ∈ ℱ,
      2 * (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) +
        711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
          ((expanderWidths m a b v : ℝ))^2) +
        (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4 +
        countSecondMoment (Finset.univ : Finset (Finset P))
          (fun e : Finset P => (e.card : ℝ))
          (countMean (Finset.univ : Finset (Finset P))
            (fun e : Finset P => (e.card : ℝ))) ≤ Δ^2 / 102400)
    (hw : ∀ v, 0 < expanderWidths m a b v) :
    7 * (splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).card ≤
      8 * ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).filter
        (fun s => s.card ∈ lowerWindow center gap)).card := by
  classical
  have hfill : (0:ℝ) < (Fintype.card (SoftFill m a b q r) : ℝ) := by
    exact_mod_cast card_softFill_pos hw
  have hperX : ∀ X ∈ ℱ, (49:ℝ)/50 * (∑ x : SoftCoupled m a b q r E P,
        softWeightX (E:=E) X (Finset.univ : Finset (Finset P)) x) ≤
      ∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E P =>
        |softSSize x - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
          (Finset.univ : Finset (Finset P)) X| ≤ Δ / 16),
        softWeightX (E:=E) X (Finset.univ : Finset (Finset P)) x := by
    intro X hX
    exact softSSize_window_mass hwidth14 hnum_le hqpos hwidth_d X
      (Finset.univ : Finset (Finset P)) ⟨∅, Finset.mem_univ ∅⟩ hD hM (hlight X hX)
      hedgeBudget Δ hΔ (hVar X hX)
  have hsumWin : (∑ X ∈ ℱ, ∑ x ∈ Finset.univ.filter
        (fun x : SoftCoupled m a b q r E P =>
          |softSSize x - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
            (Finset.univ : Finset (Finset P)) X| ≤ Δ / 16),
        softWeightX (E:=E) X (Finset.univ : Finset (Finset P)) x) =
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        (((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).filter
          (fun s => |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
            (Finset.univ : Finset (Finset P)) (splitStatusOf s)| ≤ Δ / 16)).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun X _ => windowWeightX_sum_split (Δ:=Δ)
      (mean := softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
        (Finset.univ : Finset (Finset P)) X) X), Finset.sum_comm]
    have hinner : ∀ s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
          ExpanderClauses E q r 48),
        (∑ X ∈ ℱ, (if (ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
            splitStatusOf s = X ∧
            |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
              (Finset.univ : Finset (Finset P)) X| ≤ Δ / 16)
          then (Fintype.card (SoftFill m a b q r) : ℝ) else 0)) =
        (if (ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
            splitStatusOf s ∈ ℱ ∧
            |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
              (Finset.univ : Finset (Finset P)) (splitStatusOf s)| ≤ Δ / 16)
          then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) := by
      intro s
      by_cases href : ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s
      · by_cases hstat : splitStatusOf s ∈ ℱ
        · by_cases hcond : |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
              (Finset.univ : Finset (Finset P)) (splitStatusOf s)| ≤ Δ / 16
          · rw [ite_eq_left ⟨href, hstat, hcond⟩]
            have h0 : ∀ X ∈ ℱ, X ≠ splitStatusOf s →
                (if (ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
                    splitStatusOf s = X ∧
                    |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
                      (Finset.univ : Finset (Finset P)) X| ≤ Δ / 16)
                  then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) = 0 := by
              intro X _ hne
              exact ite_eq_right (fun h => hne h.2.1.symm)
            rw [Finset.sum_eq_single_of_mem _ hstat h0,
              ite_eq_left ⟨href, rfl, hcond⟩]
          · rw [ite_eq_right (fun h => hcond h.2.2)]
            apply Finset.sum_eq_zero
            intro X hX
            exact ite_eq_right (fun h : ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
              splitStatusOf s = X ∧
              |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
                (Finset.univ : Finset (Finset P)) X| ≤ Δ / 16 =>
              hcond (h.2.1.symm ▸ h.2.2))
        · rw [ite_eq_right (fun h => hstat h.2.1)]
          apply Finset.sum_eq_zero
          intro X hX
          exact ite_eq_right (fun h : ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
            splitStatusOf s = X ∧
            |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
              (Finset.univ : Finset (Finset P)) X| ≤ Δ / 16 =>
            hstat (h.2.1.symm ▸ hX))
      · rw [ite_eq_right (fun h => href h.1)]
        apply Finset.sum_eq_zero
        intro X _
        exact ite_eq_right (fun h => href h.1)
    rw [Finset.sum_congr rfl (fun s _ => hinner s)]
    have hfilterEq : Finset.univ.filter
          (fun s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48) =>
            ordinarySplitReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
              splitStatusOf s ∈ ℱ ∧
              |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
                (Finset.univ : Finset (Finset P)) (splitStatusOf s)| ≤ Δ / 16) =
        (splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).filter
          (fun s => |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
            (Finset.univ : Finset (Finset P)) (splitStatusOf s)| ≤ Δ / 16) := by
      ext s
      simp only [splitRefFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.sum_filter, hfilterEq, Finset.sum_const, nsmul_eq_mul]
    exact mul_comm _ _
  have hsubset : (splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).filter
        (fun s => |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
          (Finset.univ : Finset (Finset P)) (splitStatusOf s)| ≤ Δ / 16) ⊆
      (splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).filter
        (fun s => s.card ∈ lowerWindow center gap) := by
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨hs.1, ?_⟩
    have hs2 := hs.1
    rw [splitRefFinset, Finset.mem_filter] at hs2
    have hdr := hdrift (splitStatusOf s) hs2.2.2
    have htri : |(s.card : ℝ) - center| ≤ 3 * (gap / 32) := by
      calc |(s.card : ℝ) - center|
          = |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
              (Finset.univ : Finset (Finset P)) (splitStatusOf s) +
              (softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
                (Finset.univ : Finset (Finset P)) (splitStatusOf s) - center)| := by ring_nf
        _ ≤ |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
              (Finset.univ : Finset (Finset P)) (splitStatusOf s)| +
              |softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
                (Finset.univ : Finset (Finset P)) (splitStatusOf s) - center| := abs_add_le _ _
        _ ≤ Δ / 16 + Δ / 32 := add_le_add hs.2 hdr
        _ = 3 * (Δ / 32) := by ring
        _ ≤ 3 * (gap / 32) := by linarith only [hΔgap]
    exact mem_lowerWindow_of_abs_le hgap htri
  have hle1 : (49:ℝ)/50 * ((Fintype.card (SoftFill m a b q r) : ℝ) *
        ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).card : ℝ)) ≤
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        (((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).filter
          (fun s => |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
            (Finset.univ : Finset (Finset P)) (splitStatusOf s)| ≤ Δ / 16)).card : ℝ) := by
    have h1 := Finset.sum_le_sum (fun X hX => hperX X hX)
    rw [← Finset.mul_sum, softWeightX_sum_splitRefFinset, hsumWin] at h1
    exact h1
  have hle2' : (((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).filter
        (fun s => |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
          (Finset.univ : Finset (Finset P)) (splitStatusOf s)| ≤ Δ / 16)).card : ℝ) ≤
      (((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).filter
        (fun s => s.card ∈ lowerWindow center gap)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have h8 : (49:ℝ)/50 *
        ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).card : ℝ) ≤
      (((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).filter
        (fun s => s.card ∈ lowerWindow center gap)).card : ℝ) := by
    have hcfC := mul_le_mul_of_nonneg_left hle2' hfill.le
    have hring : (Fintype.card (SoftFill m a b q r) : ℝ) * ((49:ℝ)/50 *
        ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).card : ℝ)) =
        (49:ℝ)/50 * ((Fintype.card (SoftFill m a b q r) : ℝ) *
          ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).card : ℝ)) := by ring
    have hle : (Fintype.card (SoftFill m a b q r) : ℝ) * ((49:ℝ)/50 *
        ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).card : ℝ)) ≤
        (Fintype.card (SoftFill m a b q r) : ℝ) *
          (((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).filter
            (fun s => s.card ∈ lowerWindow center gap)).card : ℝ) := by
      rw [hring]
      exact hle1.trans hcfC
    exact le_of_mul_le_mul_left hle hfill
  have h9 : (7:ℝ) * ((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).card : ℝ) ≤
      8 * (((splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱ).filter
        (fun s => s.card ∈ lowerWindow center gap)).card : ℝ) := by
    linarith only [h8]
  exact_mod_cast h9

omit [DecidableEq P] [DecidableEq A] in
theorem anchorGoodExtra_nonempty (hA : 0 < Fintype.card A) :
    (anchorGoodExtra (P:=P) (A:=A)).Nonempty := by
  obtain ⟨a0⟩ := Fintype.card_pos_iff.mp hA
  exact ⟨{Sum.inr a0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨a0, Finset.mem_toRight.mpr (Finset.mem_singleton_self _)⟩⟩⟩

theorem windowWeightX_sum_anchor {Δ mean : ℝ} (X : Finset (Fin m ⊕ Fin m)) :
    (∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E (P ⊕ A) =>
        |softSSize x - mean| ≤ Δ / 16),
      softWeightX (E:=E) X (anchorGoodExtra (P:=P) (A:=A)) x) =
    ∑ s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ (ExpanderClauses E q r 48 ⊕ A)),
      (if (ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
          anchorStatusOf s = X ∧ |(s.card : ℝ) - mean| ≤ Δ / 16)
        then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun x : SoftCoupled m a b q r E (P ⊕ A) =>
      |softSSize x - mean| ≤ Δ / 16))
    (t := (Finset.univ :
      Finset (Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ (ExpanderClauses E q r 48 ⊕ A)))))
    (g := anchorPointMap) (fun x _ => Finset.mem_univ _)
    (fun x => softWeightX (E:=E) X (anchorGoodExtra (P:=P) (A:=A)) x)]
  apply Finset.sum_congr rfl
  intro s _
  have hset : (Finset.univ.filter (fun x : SoftCoupled m a b q r E (P ⊕ A) =>
        |softSSize x - mean| ≤ Δ / 16)).filter
        (fun x => anchorPointMap x = s) =
      if |(s.card : ℝ) - mean| ≤ Δ / 16
        then Finset.univ.filter (fun x : SoftCoupled m a b q r E (P ⊕ A) => anchorPointMap x = s)
        else ∅ := by
    by_cases hcond : |(s.card : ℝ) - mean| ≤ Δ / 16
    · rw [ite_eq_left hcond]
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, hmap⟩
        exact hmap
      · intro hmap
        refine ⟨?_, hmap⟩
        rw [softSSize_eq_card_anchorPointMap, hmap]
        exact hcond
    · rw [ite_eq_right hcond]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨⟨-, hle⟩, hmap⟩ := hx
      rw [softSSize_eq_card_anchorPointMap, hmap] at hle
      exact hcond hle
  rw [hset]
  by_cases href : ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
      anchorStatusOf s = X <;>
    by_cases hcond : |(s.card : ℝ) - mean| ≤ Δ / 16
  · rw [ite_eq_left hcond, ite_eq_left ⟨href.1, href.2, hcond⟩]
    exact (softWeightX_fiber_anchor X s).trans (ite_eq_left href)
  · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond h.2.2)]
    simp
  · rw [ite_eq_left hcond, ite_eq_right (fun h => href ⟨h.1, h.2.1⟩)]
    exact (softWeightX_fiber_anchor X s).trans (ite_eq_right href)
  · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond h.2.2)]
    simp

theorem anchorRefFinset_window_le {D M : ℕ} {center gap Δ : ℝ}
    (hwidth14 : ∀ v, 14 ≤ expanderWidths m a b v)
    (hnum_le : ∀ v, expanderBundleNumbers q r v ≤ 710 * 2^(expanderWidths m a b v))
    (hqpos : ∀ v, 0 < expanderBundleNumbers q r v)
    (hwidth_d : ∀ v, expanderWidths m a b v ≤ D)
    (ℱ : Finset (Finset (Fin m ⊕ Fin m)))
    (hD : 0 < D) (hM : 0 < M) (hA : 0 < Fintype.card A)
    (hlight : ∀ X ∈ ℱ, 1024 * (defectsInStatus (softBlockEdges E) X).card < M)
    (hedgeBudget : 2 * 48 * (E.card : ℝ) ≤ (D:ℝ) * (M:ℝ) / 1024)
    (hΔ : 100 * (M:ℝ) * (D:ℝ) ≤ Δ)
    (hΔgap : Δ ≤ gap)
    (hgap : 64 ≤ gap)
    (hdrift : ∀ X ∈ ℱ, |softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
        (anchorGoodExtra (P:=P) (A:=A)) X - center| ≤ Δ / 32)
    (hVar : ∀ X ∈ ℱ,
      2 * (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) +
        711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
          ((expanderWidths m a b v : ℝ))^2) +
        (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4 +
        countSecondMoment (anchorGoodExtra (P:=P) (A:=A))
          (fun e : Finset (P ⊕ A) => (e.card : ℝ))
          (countMean (anchorGoodExtra (P:=P) (A:=A))
            (fun e : Finset (P ⊕ A) => (e.card : ℝ))) ≤ Δ^2 / 102400)
    (hw : ∀ v, 0 < expanderWidths m a b v) :
    49 * (anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).card ≤
      50 * ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).filter
        (fun s => s.card ∈ prismWindow center (gap))).card := by
  classical
  have hfill : (0:ℝ) < (Fintype.card (SoftFill m a b q r) : ℝ) := by
    exact_mod_cast card_softFill_pos hw
  have hperX : ∀ X ∈ ℱ, (49:ℝ)/50 * (∑ x : SoftCoupled m a b q r E (P ⊕ A),
        softWeightX (E:=E) X (anchorGoodExtra (P:=P) (A:=A)) x) ≤
      ∑ x ∈ Finset.univ.filter (fun x : SoftCoupled m a b q r E (P ⊕ A) =>
        |softSSize x - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
          (anchorGoodExtra (P:=P) (A:=A)) X| ≤ Δ / 16),
        softWeightX (E:=E) X (anchorGoodExtra (P:=P) (A:=A)) x := by
    intro X hX
    exact softSSize_window_mass hwidth14 hnum_le hqpos hwidth_d X
      (anchorGoodExtra (P:=P) (A:=A)) (anchorGoodExtra_nonempty (P:=P) (A:=A) hA) hD hM (hlight X hX)
      hedgeBudget Δ hΔ (hVar X hX)
  have hsumWin : (∑ X ∈ ℱ, ∑ x ∈ Finset.univ.filter
        (fun x : SoftCoupled m a b q r E (P ⊕ A) =>
          |softSSize x - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
            (anchorGoodExtra (P:=P) (A:=A)) X| ≤ Δ / 16),
        softWeightX (E:=E) X (anchorGoodExtra (P:=P) (A:=A)) x) =
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        (((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).filter
          (fun s => |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
            (anchorGoodExtra (P:=P) (A:=A)) (anchorStatusOf s)| ≤ Δ / 16)).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun X _ => windowWeightX_sum_anchor (Δ:=Δ)
      (mean := softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
        (anchorGoodExtra (P:=P) (A:=A)) X) X), Finset.sum_comm]
    have hinner : ∀ s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕
          (ExpanderClauses E q r 48 ⊕ A)),
        (∑ X ∈ ℱ, (if (ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
            anchorStatusOf s = X ∧
            |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
              (anchorGoodExtra (P:=P) (A:=A)) X| ≤ Δ / 16)
          then (Fintype.card (SoftFill m a b q r) : ℝ) else 0)) =
        (if (ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
            anchorStatusOf s ∈ ℱ ∧
            |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
              (anchorGoodExtra (P:=P) (A:=A)) (anchorStatusOf s)| ≤ Δ / 16)
          then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) := by
      intro s
      by_cases href : ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s
      · by_cases hstat : anchorStatusOf s ∈ ℱ
        · by_cases hcond : |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
              (anchorGoodExtra (P:=P) (A:=A)) (anchorStatusOf s)| ≤ Δ / 16
          · rw [ite_eq_left ⟨href, hstat, hcond⟩]
            have h0 : ∀ X ∈ ℱ, X ≠ anchorStatusOf s →
                (if (ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
                    anchorStatusOf s = X ∧
                    |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
                      (anchorGoodExtra (P:=P) (A:=A)) X| ≤ Δ / 16)
                  then (Fintype.card (SoftFill m a b q r) : ℝ) else 0) = 0 := by
              intro X _ hne
              exact ite_eq_right (fun h => hne h.2.1.symm)
            rw [Finset.sum_eq_single_of_mem _ hstat h0,
              ite_eq_left ⟨href, rfl, hcond⟩]
          · rw [ite_eq_right (fun h => hcond h.2.2)]
            apply Finset.sum_eq_zero
            intro X hX
            exact ite_eq_right (fun h : ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
              anchorStatusOf s = X ∧
              |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
                (anchorGoodExtra (P:=P) (A:=A)) X| ≤ Δ / 16 =>
              hcond (h.2.1.symm ▸ h.2.2))
        · rw [ite_eq_right (fun h => hstat h.2.1)]
          apply Finset.sum_eq_zero
          intro X hX
          exact ite_eq_right (fun h : ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
            anchorStatusOf s = X ∧
            |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
              (anchorGoodExtra (P:=P) (A:=A)) X| ≤ Δ / 16 =>
            hstat (h.2.1.symm ▸ hX))
      · rw [ite_eq_right (fun h => href h.1)]
        apply Finset.sum_eq_zero
        intro X _
        exact ite_eq_right (fun h => href h.1)
    rw [Finset.sum_congr rfl (fun s _ => hinner s)]
    have hfilterEq : Finset.univ.filter
          (fun s : Finset ((ExpanderVariables m a b q r ⊕ P) ⊕ (ExpanderClauses E q r 48 ⊕ A)) =>
            ordinaryAnchorReference (expanderNeighborhood (E:=E) (t:=48)) s ∧
              anchorStatusOf s ∈ ℱ ∧
              |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
                (anchorGoodExtra (P:=P) (A:=A)) (anchorStatusOf s)| ≤ Δ / 16) =
        (anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).filter
          (fun s => |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
            (anchorGoodExtra (P:=P) (A:=A)) (anchorStatusOf s)| ≤ Δ / 16) := by
      ext s
      simp only [anchorRefFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.sum_filter, hfilterEq, Finset.sum_const, nsmul_eq_mul]
    exact mul_comm _ _
  have hsubset : (anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).filter
        (fun s => |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
          (anchorGoodExtra (P:=P) (A:=A)) (anchorStatusOf s)| ≤ Δ / 16) ⊆
      (anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).filter
        (fun s => s.card ∈ prismWindow center (gap)) := by
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨hs.1, ?_⟩
    have hs2 := hs.1
    rw [anchorRefFinset, Finset.mem_filter] at hs2
    have hdr := hdrift (anchorStatusOf s) hs2.2.2
    have htri : |(s.card : ℝ) - center| ≤ 3 * ((gap) / 32) := by
      calc |(s.card : ℝ) - center|
          = |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
              (anchorGoodExtra (P:=P) (A:=A)) (anchorStatusOf s) +
              (softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
                (anchorGoodExtra (P:=P) (A:=A)) (anchorStatusOf s) - center)| := by ring_nf
        _ ≤ |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
              (anchorGoodExtra (P:=P) (A:=A)) (anchorStatusOf s)| +
              |softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
                (anchorGoodExtra (P:=P) (A:=A)) (anchorStatusOf s) - center| := abs_add_le _ _
        _ ≤ Δ / 16 + Δ / 32 := add_le_add hs.2 hdr
        _ = 3 * (Δ / 32) := by ring
        _ ≤ 3 * ((gap) / 32) := by linarith only [hΔgap]
    exact mem_prismWindow_of_abs_le hgap htri
  have hle1 : (49:ℝ)/50 * ((Fintype.card (SoftFill m a b q r) : ℝ) *
        ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).card : ℝ)) ≤
      (Fintype.card (SoftFill m a b q r) : ℝ) *
        (((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).filter
          (fun s => |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
            (anchorGoodExtra (P:=P) (A:=A)) (anchorStatusOf s)| ≤ Δ / 16)).card : ℝ) := by
    have h1 := Finset.sum_le_sum (fun X hX => hperX X hX)
    rw [← Finset.mul_sum, softWeightX_sum_anchorRefFinset, hsumWin] at h1
    exact h1
  have hle2' : (((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).filter
        (fun s => |(s.card : ℝ) - softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
          (anchorGoodExtra (P:=P) (A:=A)) (anchorStatusOf s)| ≤ Δ / 16)).card : ℝ) ≤
      (((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).filter
        (fun s => s.card ∈ prismWindow center (gap))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have h8 : (49:ℝ)/50 *
        ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).card : ℝ) ≤
      (((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).filter
        (fun s => s.card ∈ prismWindow center (gap))).card : ℝ) := by
    have hcfC := mul_le_mul_of_nonneg_left hle2' hfill.le
    have hring : (Fintype.card (SoftFill m a b q r) : ℝ) * ((49:ℝ)/50 *
        ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).card : ℝ)) =
        (49:ℝ)/50 * ((Fintype.card (SoftFill m a b q r) : ℝ) *
          ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).card : ℝ)) := by ring
    have hle : (Fintype.card (SoftFill m a b q r) : ℝ) * ((49:ℝ)/50 *
        ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).card : ℝ)) ≤
        (Fintype.card (SoftFill m a b q r) : ℝ) *
          (((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).filter
            (fun s => s.card ∈ prismWindow center (gap))).card : ℝ) := by
      rw [hring]
      exact hle1.trans hcfC
    exact le_of_mul_le_mul_left hle hfill
  have h9 : (49:ℝ) * ((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).card : ℝ) ≤
      50 * (((anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱ).filter
        (fun s => s.card ∈ prismWindow center (gap))).card : ℝ) := by
    linarith only [h8]
  exact_mod_cast h9

set_option maxHeartbeats 1600000 in
theorem ordinarySplit_not_unimodal_of_softWindows {D M : ℕ} {μ ν Δ : ℝ}
    (hwidth14 : ∀ v, 14 ≤ expanderWidths m a b v)
    (hnum_le : ∀ v, expanderBundleNumbers q r v ≤ 710 * 2^(expanderWidths m a b v))
    (hqpos : ∀ v, 0 < expanderBundleNumbers q r v)
    (hwidth_d : ∀ v, expanderWidths m a b v ≤ D)
    (ℱL ℱR : Finset (Finset (Fin m ⊕ Fin m)))
    (hD : 0 < D) (hM : 0 < M) (hμ : 0 ≤ μ)
    (hgap : 64 ≤ ν - μ)
    (hΔ : 100 * (M:ℝ) * (D:ℝ) ≤ Δ) (hΔgap : Δ ≤ ν - μ)
    (hlightL : ∀ X ∈ ℱL, 1024 * (defectsInStatus (softBlockEdges E) X).card < M)
    (hlightR : ∀ X ∈ ℱR, 1024 * (defectsInStatus (softBlockEdges E) X).card < M)
    (hedgeBudget : 2 * 48 * (E.card : ℝ) ≤ (D:ℝ) * (M:ℝ) / 1024)
    (hdriftL : ∀ X ∈ ℱL, |softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
        (Finset.univ : Finset (Finset P)) X - μ| ≤ Δ / 32)
    (hdriftR : ∀ X ∈ ℱR, |softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
        (Finset.univ : Finset (Finset P)) X - ν| ≤ Δ / 32)
    (hVarL : ∀ X ∈ ℱL,
      2 * (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) +
        711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
          ((expanderWidths m a b v : ℝ))^2) +
        (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4 +
        countSecondMoment (Finset.univ : Finset (Finset P))
          (fun e : Finset P => (e.card : ℝ))
          (countMean (Finset.univ : Finset (Finset P))
            (fun e : Finset P => (e.card : ℝ))) ≤ Δ^2 / 102400)
    (hVarR : ∀ X ∈ ℱR,
      2 * (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) +
        711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
          ((expanderWidths m a b v : ℝ))^2) +
        (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4 +
        countSecondMoment (Finset.univ : Finset (Finset P))
          (fun e : Finset P => (e.card : ℝ))
          (countMean (Finset.univ : Finset (Finset P))
            (fun e : Finset P => (e.card : ℝ))) ≤ Δ^2 / 102400)
    (hmassL : (12/25 : ℝ) * expanderSoftFamilyMass E a b q 48 r Finset.univ ≤
      expanderSoftFamilyMass E a b q 48 r ℱL)
    (hmassR : (12/25 : ℝ) * expanderSoftFamilyMass E a b q 48 r Finset.univ ≤
      expanderSoftFamilyMass E a b q 48 r ℱR)
    (hq : 0 < q) (hr : ∀ j, 0 < r j)
    (hunivL : (Finset.univ : Finset (Fin m ⊕ Fin m)) ∉ ℱL)
    (hunivR : (Finset.univ : Finset (Fin m ⊕ Fin m)) ∉ ℱR) :
    ¬ UnimodalThrough
      (dominationPolynomial
        (splitClauseGraph (splitPaddingNeighborhood (P:=P)
          (expanderNeighborhood (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (t:=48)))) true).coeff
      (Fintype.card ((ExpanderVariables m a b q r ⊕ P) ⊕ ExpanderClauses E q r 48)) := by
  classical
  have hw : ∀ v, 0 < expanderWidths m a b v := fun v => by have h := hwidth14 v; omega
  apply ordinarySplit_not_unimodal_of_reference_phases
    (expanderNeighborhood (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (t:=48))
    (splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱL)
    (splitRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) ℱR) μ ν hμ hgap
  · intro s hs
    refine ⟨?_, toLeft_nonempty_of_mem_splitRefFinset hq hr hunivL hs⟩
    rw [splitRefFinset, Finset.mem_filter] at hs
    exact hs.2.1
  · intro s hs
    refine ⟨?_, toLeft_nonempty_of_mem_splitRefFinset hq hr hunivR hs⟩
    rw [splitRefFinset, Finset.mem_filter] at hs
    exact hs.2.1
  · have h := five_mul_splitRefFinset_le (P:=P) hw hmassL
    rw [splitRefFinset_univ] at h
    exact h
  · have h := five_mul_splitRefFinset_le (P:=P) hw hmassR
    rw [splitRefFinset_univ] at h
    exact h
  · exact splitRefFinset_window_le hwidth14 hnum_le hqpos hwidth_d ℱL hD hM hlightL
      hedgeBudget hΔ hΔgap hgap hdriftL hVarL hw
  · exact splitRefFinset_window_le (center:=ν) (gap:=ν - μ) hwidth14 hnum_le hqpos
      hwidth_d ℱR hD hM hlightR hedgeBudget hΔ hΔgap hgap hdriftR hVarR hw

set_option maxHeartbeats 1600000 in
theorem ordinaryAnchor_prism_of_softWindows [Nonempty P] {D M : ℕ} {μ ν Δ : ℝ}
    (hwidth14 : ∀ v, 14 ≤ expanderWidths m a b v)
    (hnum_le : ∀ v, expanderBundleNumbers q r v ≤ 710 * 2^(expanderWidths m a b v))
    (hqpos : ∀ v, 0 < expanderBundleNumbers q r v)
    (hwidth_d : ∀ v, expanderWidths m a b v ≤ D)
    (ℱL ℱR : Finset (Finset (Fin m ⊕ Fin m)))
    (hD : 0 < D) (hM : 0 < M) (hμ : 0 ≤ μ)
    (hgap : 64 ≤ ν - μ)
    (hΔ : 100 * (M:ℝ) * (D:ℝ) ≤ Δ) (hΔgap : Δ ≤ ν - μ)
    (hA : 0 < Fintype.card A) (hA5 : 5 ≤ Fintype.card A)
    (hlightL : ∀ X ∈ ℱL, 1024 * (defectsInStatus (softBlockEdges E) X).card < M)
    (hlightR : ∀ X ∈ ℱR, 1024 * (defectsInStatus (softBlockEdges E) X).card < M)
    (hedgeBudget : 2 * 48 * (E.card : ℝ) ≤ (D:ℝ) * (M:ℝ) / 1024)
    (hdriftL : ∀ X ∈ ℱL, |softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
        (anchorGoodExtra (P:=P) (A:=A)) X - μ| ≤ Δ / 32)
    (hdriftR : ∀ X ∈ ℱR, |softYMean (a:=a) (b:=b) (q:=q) (r:=r) (E:=E)
        (anchorGoodExtra (P:=P) (A:=A)) X - ν| ≤ Δ / 32)
    (hVarL : ∀ X ∈ ℱL,
      2 * (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) +
        711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
          ((expanderWidths m a b v : ℝ))^2) +
        (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4 +
        countSecondMoment (anchorGoodExtra (P:=P) (A:=A))
          (fun e : Finset (P ⊕ A) => (e.card : ℝ))
          (countMean (anchorGoodExtra (P:=P) (A:=A))
            (fun e : Finset (P ⊕ A) => (e.card : ℝ))) ≤ Δ^2 / 102400)
    (hVarR : ∀ X ∈ ℱR,
      2 * (∑ v, (expanderBundleNumbers q r v : ℝ) * ((expanderWidths m a b v : ℝ) + 2)) +
        711^2 * (∑ v ∈ isolatedBadBlocks (softBlockEdges E) X,
          ((expanderWidths m a b v : ℝ))^2) +
        (Fintype.card (ExpanderClauses E q r 48) : ℝ) / 4 +
        countSecondMoment (anchorGoodExtra (P:=P) (A:=A))
          (fun e : Finset (P ⊕ A) => (e.card : ℝ))
          (countMean (anchorGoodExtra (P:=P) (A:=A))
            (fun e : Finset (P ⊕ A) => (e.card : ℝ))) ≤ Δ^2 / 102400)
    (hmassL : (12/25 : ℝ) * expanderSoftFamilyMass E a b q 48 r Finset.univ ≤
      expanderSoftFamilyMass E a b q 48 r ℱL)
    (hmassR : (12/25 : ℝ) * expanderSoftFamilyMass E a b q 48 r Finset.univ ≤
      expanderSoftFamilyMass E a b q 48 r ℱR)
    (hq : 0 < q) (hr : ∀ j, 0 < r j)
    (hunivL : (Finset.univ : Finset (Fin m ⊕ Fin m)) ∉ ℱL)
    (hunivR : (Finset.univ : Finset (Fin m ⊕ Fin m)) ∉ ℱR) :
    let G := anchoredClauseGraph (P:=P) (A:=A)
      (expanderNeighborhood (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (t:=48))
    let W := (ExpanderVariables m a b q r ⊕ P) ⊕ (ExpanderClauses E q r 48 ⊕ A)
    (¬ UnimodalThrough (dominationPolynomial G true).coeff (Fintype.card W)) ∧
      TwoValleysThrough (dominationPolynomial (prismGraph G) false).coeff
        (Fintype.card (Bool × W)) := by
  classical
  have hw : ∀ v, 0 < expanderWidths m a b v := fun v => by have h := hwidth14 v; omega
  apply ordinaryAnchor_prism_of_reference_phases
    (expanderNeighborhood (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (t:=48)) hA5
    (anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱL)
    (anchorRefFinset (a:=a) (b:=b) (q:=q) (r:=r) (E:=E) (P:=P) (A:=A) ℱR) μ ν hμ hgap
  · intro s hs
    refine ⟨?_, toLeft_nonempty_of_mem_anchorRefFinset hq hr hunivL hs⟩
    rw [anchorRefFinset, Finset.mem_filter] at hs
    exact hs.2.1
  · intro s hs
    refine ⟨?_, toLeft_nonempty_of_mem_anchorRefFinset hq hr hunivR hs⟩
    rw [anchorRefFinset, Finset.mem_filter] at hs
    exact hs.2.1
  · have h := twelve_mul_anchorRefFinset_le (P:=P) (A:=A) hw hmassL
    rw [anchorRefFinset_univ] at h
    exact h
  · have h := twelve_mul_anchorRefFinset_le (P:=P) (A:=A) hw hmassR
    rw [anchorRefFinset_univ] at h
    exact h
  · exact anchorRefFinset_window_le hwidth14 hnum_le hqpos hwidth_d ℱL hD hM hA hlightL
      hedgeBudget hΔ hΔgap hgap hdriftL hVarL hw
  · exact anchorRefFinset_window_le (center:=ν) (gap:=ν - μ) hwidth14 hnum_le hqpos
      hwidth_d ℱR hD hM hA hlightR hedgeBudget hΔ hΔgap hgap hdriftR hVarR hw
