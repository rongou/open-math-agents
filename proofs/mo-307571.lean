import OMAStatements.S_mo_307571

-- Crux (Specker): for every c : Cardinal.{u}, if c.IsInaccessible, then
-- ¬ OMA.S_mo_307571.HasTreeProperty (Order.succ c). Explicitly, there exist
-- T : ZFSet.{u} and r : TreeOrder ↥T with T.card = Order.succ c such that
-- for every α : Ordinal.{u+1}, #{x // nodeHeight r x = α} < lift (Order.succ c),
-- and for every b : Set.Iio (Order.succ c).ord → ↥T there exist i and j in
-- Set.Iio (Order.succ c).ord with i < j and ¬ r.lt (b i) (b j).

open Cardinal Ordinal Set Filter OMA.S_mo_307571
open scoped Classical
universe u v


private theorem specker_small_iUnion {c : Cardinal.{v}} (hc : c.IsRegular)
    {ι X : Type v} {s : ι → Set X} (hi : #ι < c) (hs : ∀ i, #(s i) < c) :
    #(⋃ i, s i) < c :=
  mk_iUnion_le_sum_mk.trans_lt (sum_lt_of_isRegular hc hi hs)

private theorem specker_small_union {c : Cardinal.{v}} (hc : ℵ₀ ≤ c)
    {X : Type v} {s t : Set X} (hs : #s < c) (ht : #t < c) : #(s ∪ t : Set X) < c :=
  (mk_union_le s t).trans_lt (add_lt_of_lt hc hs ht)

private noncomputable def stageIndex (c : Cardinal.{u}) (α : Ordinal.{u})
    (hα : α.card ≤ c) : Iio α ↪ Iio c.ord := by
  classical
  apply Classical.choice
  apply (Cardinal.le_def (Iio α) (Iio c.ord)).mp
  simpa only [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.lift_le] using hα

private noncomputable def stageAbove (c : Cardinal.{u}) (α : Ordinal.{u})
    (hα : α.card ≤ c) (x : Ordinal.{u}) (hx : ∃ β : Iio α, x < β.val) : Iio α :=
  (InvImage.wf (stageIndex c α hα) wellFounded_lt).min {β | x < β.val} hx

private theorem lt_stageAbove (c : Cardinal.{u}) (α : Ordinal.{u})
    (hα : α.card ≤ c) (x : Ordinal.{u}) (hx : ∃ β : Iio α, x < β.val) :
    x < (stageAbove c α hα x hx).val :=
  (InvImage.wf (stageIndex c α hα) wellFounded_lt).min_mem _ hx

private theorem stageAbove_le (c : Cardinal.{u}) (α : Ordinal.{u})
    (hα : α.card ≤ c) {x : Ordinal.{u}} (hx : ∃ β : Iio α, x < β.val)
    {β : Iio α} (hβ : x < β.val) :
    (stageIndex c α hα (stageAbove c α hα x hx)).val ≤ (stageIndex c α hα β).val := by
  apply le_of_not_gt
  exact (InvImage.wf (stageIndex c α hα) wellFounded_lt).not_lt_min {β | x < β.val} hβ

private noncomputable def approximation (c : Cardinal.{u}) : Ordinal.{u} → Ordinal.{u} → Ordinal.{u} :=
  wellFounded_lt.fix (C := fun _ => Ordinal.{u} → Ordinal.{u}) fun α prev x =>
    if hα : α.card ≤ c then
      if hx : ∃ β : Iio α, x < β.val then
        let β := stageAbove c α hα x hx
        max (stageIndex c α hα β).val (prev β.val β.property x)
      else 0
    else 0

private theorem approximation_eq (c : Cardinal.{u}) (α x : Ordinal.{u})
    (hα : α.card ≤ c) : approximation c α x =
      if hx : ∃ β : Iio α, x < β.val then
        let β := stageAbove c α hα x hx
        max (stageIndex c α hα β).val (approximation c β.val x)
      else 0 := by
  conv_lhs => rw [approximation, WellFounded.fix_eq]
  rw [dif_pos hα]
  rfl

private theorem small_indices {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) {α : Ordinal.{u}}
    (hα : α.card ≤ c) {t : Ordinal.{u}} (ht : t < c.ord) :
    #{β : Iio α // (stageIndex c α hα β).val ≤ t} < Cardinal.lift.{u+1} c := by
  refine (mk_le_of_injective (f := fun β : {β : Iio α // (stageIndex c α hα β).val ≤ t} =>
    (⟨(stageIndex c α hα β.val).val, Order.lt_succ_iff.mpr β.property⟩ : Iio (Order.succ t))) ?_).trans_lt ?_
  · intro a b hab
    exact Subtype.ext ((stageIndex c α hα).injective
      (Subtype.ext (congrArg (fun z : Iio (Order.succ t) => z.val) hab)))
  · rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
    exact Cardinal.lt_ord.mp ((isSuccLimit_ord hc).succ_lt ht)

private abbrev ApproximationGood (c : Cardinal.{u}) (α : Ordinal.{u}) :=
      (∀ x < α, approximation c α x < c.ord) ∧
      (∀ t < c.ord, #{x : Ordinal.{u} // x < α ∧ approximation c α x ≤ t} < Cardinal.lift.{u+1} c) ∧
      (∀ γ < α, #{x : Ordinal.{u} // x < γ ∧ approximation c α x ≠ approximation c γ x} < Cardinal.lift.{u+1} c)

private theorem approximation_properties {c : Cardinal.{u}} (hc : c.IsRegular) :
    ∀ α : Ordinal.{u}, α.card ≤ c → ApproximationGood c α := by
  intro α
  refine WellFounded.induction (C := fun α => α.card ≤ c → ApproximationGood c α)
    (r := (· < ·)) wellFounded_lt α ?_
  intro α ih
  ·
    intro hα
    have prev (β : Iio α) := ih β.val (show β.val < α from β.property)
      ((card_le_card (show β.val ≤ α from le_of_lt β.property)).trans hα)
    have hl : (Cardinal.lift.{u+1} c).IsRegular := hc.lift
    have hzero : (0 : Ordinal.{u}) < c.ord := (isSuccLimit_ord hc.aleph0_le).bot_lt
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [approximation_eq c α x hα]
      split_ifs with h
      · exact max_lt (stageIndex c α hα _).property ((prev _).1 x (lt_stageAbove c α hα x h))
      · exact hzero
    · intro t ht
      let D : Set Ordinal.{u} := {x | x < α ∧ ¬ ∃ β : Iio α, x < β.val}
      let I := {β : Iio α // (stageIndex c α hα β).val ≤ t}
      let S (i : I) : Set Ordinal.{u} := {x | x < i.val.val ∧ approximation c i.val.val x ≤ t}
      have hD : #D < Cardinal.lift.{u+1} c := by
        have : Subsingleton D := ⟨fun a b => Subtype.ext (le_antisymm
          (le_of_not_gt fun h => b.property.2 ⟨⟨a.val, a.property.1⟩, h⟩)
          (le_of_not_gt fun h => a.property.2 ⟨⟨b.val, b.property.1⟩, h⟩))⟩
        have hle : #D ≤ #PUnit.{u+2} := mk_le_of_injective (f := fun _ => PUnit.unit)
          (fun _ _ _ => Subsingleton.elim _ _)
        exact hle.trans_lt (by simpa using one_lt_aleph0.trans_le hl.aleph0_le)
      have hS : #(⋃ i, S i) < Cardinal.lift.{u+1} c :=
        specker_small_iUnion hl (small_indices hc.aleph0_le hα ht) (fun i => (prev i.val).2.1 t ht)
      refine (mk_subtype_mono (q := fun x => x ∈ D ∪ ⋃ i, S i) ?_).trans_lt (specker_small_union hl.aleph0_le hD hS)
      intro x hx
      by_cases h : ∃ β : Iio α, x < β.val
      · rw [approximation_eq c α x hα, dif_pos h] at hx
        refine Or.inr (mem_iUnion.mpr ⟨⟨stageAbove c α hα x h, (le_max_left _ _).trans hx.2⟩, ?_⟩)
        exact ⟨lt_stageAbove c α hα x h, (le_max_right _ _).trans hx.2⟩
      · exact Or.inl ⟨hx.1, h⟩
    · intro γ hγ
      let γ' : Iio α := ⟨γ, hγ⟩
      let t := (stageIndex c α hα γ').val
      let I := {β : Iio α // (stageIndex c α hα β).val ≤ t}
      let A (i : I) : Set Ordinal.{u} := {x | x < i.val.val ∧ approximation c i.val.val x ≤ t}
      let B (i : I) : Set Ordinal.{u} := {x | (x < i.val.val ∧ x < γ) ∧
        approximation c i.val.val x ≠ approximation c γ x}
      have hB (i : I) : #(B i) < Cardinal.lift.{u+1} c := by
        rcases lt_trichotomy i.val.val γ with h | h | h
        · refine (mk_subtype_mono (q := fun x => x < i.val.val ∧
            approximation c γ x ≠ approximation c i.val.val x) ?_).trans_lt ((prev γ').2.2 _ h)
          exact fun x hx => ⟨hx.1.1, Ne.symm hx.2⟩
        · have : IsEmpty (B i) := ⟨fun x => x.property.2 (by rw [h])⟩
          simpa using hl.pos
        · refine (mk_subtype_mono (q := fun x => x < γ ∧
            approximation c i.val.val x ≠ approximation c γ x) ?_).trans_lt ((prev i.val).2.2 _ h)
          exact fun x hx => ⟨hx.1.2, hx.2⟩
      have hsmall : #(⋃ i, A i ∪ B i : Set Ordinal.{u}) < Cardinal.lift.{u+1} c :=
        specker_small_iUnion hl (small_indices hc.aleph0_le hα (stageIndex c α hα γ').property)
          (fun i => specker_small_union hl.aleph0_le ((prev i.val).2.1 t (stageIndex c α hα γ').property) (hB i))
      refine (mk_subtype_mono (q := fun x => x ∈ ⋃ i, A i ∪ B i) ?_).trans_lt hsmall
      intro x hx
      have h : ∃ β : Iio α, x < β.val := ⟨γ', hx.1⟩
      let i : I := ⟨stageAbove c α hα x h, stageAbove_le c α hα h (β := γ') hx.1⟩
      have hxi : x < i.val.val := lt_stageAbove c α hα x h
      have hne := hx.2
      rw [approximation_eq c α x hα, dif_pos h] at hne
      refine mem_iUnion.mpr ⟨i, ?_⟩
      by_cases htx : approximation c i.val.val x ≤ t
      · exact Or.inl ⟨hxi, htx⟩
      · exact Or.inr ⟨⟨hxi, hx.1⟩, by
          change max (stageIndex c α hα i.val).val (approximation c i.val.val x) ≠ approximation c γ x at hne
          rwa [max_eq_right (i.property.trans (le_of_not_ge htx))] at hne⟩

private structure SpeckerNode (c : Cardinal.{u}) where
  height : Ordinal.{u}
  height_lt : height < (Order.succ c).ord
  val : Ordinal.{u} → Ordinal.{u}
  val_lt : ∀ x < height, val x < c.ord
  val_zero : ∀ x, height ≤ x → val x = 0
  small : #{x : Ordinal.{u} // x < height ∧ val x ≠ approximation c height x} < Cardinal.lift.{u+1} c

private theorem speckerNode_ext {c : Cardinal.{u}} {a b : SpeckerNode c}
    (hh : a.height = b.height) (hv : a.val = b.val) : a = b := by
  cases a
  cases b
  cases hh
  cases hv
  rfl

private def SpeckerNode.Lt {c : Cardinal.{u}} (a b : SpeckerNode c) : Prop :=
  a.height < b.height ∧ ∀ x < a.height, a.val x = b.val x

private theorem specker_card_le {c : Cardinal.{u}} {α : Ordinal.{u}} (h : α < (Order.succ c).ord) :
    α.card ≤ c := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp h)

private noncomputable def speckerBase {c : Cardinal.{u}} (hc : c.IsRegular)
    (α : Iio (Order.succ c).ord) : SpeckerNode c where
  height := α.val
  height_lt := α.property
  val := fun x => if x < α.val then approximation c α.val x else 0
  val_lt := fun x hx => by
    simpa only [if_pos hx] using (approximation_properties hc α.val (specker_card_le α.property)).1 x hx
  val_zero := fun x hx => if_neg (not_lt_of_ge hx)
  small := by
    have hl : (Cardinal.lift.{u+1} c).IsRegular := hc.lift
    have : IsEmpty {x : Ordinal.{u} // x < α.val ∧
        (if x < α.val then approximation c α.val x else 0) ≠ approximation c α.val x} :=
      ⟨fun x => x.property.2 (if_pos x.property.1)⟩
    rw [show #{x : Ordinal.{u} // x < α.val ∧
        (if x < α.val then approximation c α.val x else 0) ≠ approximation c α.val x} = 0 from
      Cardinal.mk_eq_zero _]
    exact hl.pos

private noncomputable def speckerRestrict {c : Cardinal.{u}} (hc : c.IsRegular)
    (b : SpeckerNode c) (α : Iio b.height) : SpeckerNode c where
  height := α.val
  height_lt := (show α.val < b.height from α.property).trans b.height_lt
  val := fun x => if x < α.val then b.val x else 0
  val_lt := fun x hx => by rw [if_pos hx]; exact b.val_lt x (hx.trans α.property)
  val_zero := fun x hx => if_neg (not_lt_of_ge hx)
  small := by
    have hl : (Cardinal.lift.{u+1} c).IsRegular := hc.lift
    let A : Set Ordinal.{u} := {x | x < b.height ∧ b.val x ≠ approximation c b.height x}
    let B : Set Ordinal.{u} := {x | x < α.val ∧ approximation c b.height x ≠ approximation c α.val x}
    refine (mk_subtype_mono (q := fun x => x ∈ A ∪ B) ?_).trans_lt
      (specker_small_union hl.aleph0_le b.small
        ((approximation_properties hc b.height (specker_card_le b.height_lt)).2.2 _ α.property))
    intro x hx
    by_cases h : b.val x = approximation c b.height x
    · exact Or.inr ⟨hx.1, fun e => hx.2 ((if_pos hx.1).trans (h.trans e))⟩
    · exact Or.inl ⟨hx.1.trans α.property, h⟩

private theorem speckerRestrict_lt {c : Cardinal.{u}} (hc : c.IsRegular)
    (b : SpeckerNode c) (α : Iio b.height) : (speckerRestrict hc b α).Lt b :=
  ⟨α.property, fun _ hx => if_pos hx⟩

private theorem speckerRestrict_unique {c : Cardinal.{u}} (hc : c.IsRegular)
    {a b : SpeckerNode c} (h : a.Lt b) : speckerRestrict hc b ⟨a.height, h.1⟩ = a := by
  refine speckerNode_ext (a := speckerRestrict hc b ⟨a.height, h.1⟩) (b := a) rfl ?_
  funext x
  change (if x < a.height then b.val x else 0) = a.val x
  split_ifs with hx
  · exact (h.2 x hx).symm
  · exact (a.val_zero x (le_of_not_gt hx)).symm

private noncomputable def speckerPredIso {c : Cardinal.{u}} (hc : c.IsRegular)
    {X : Type (u+1)} (e : X ≃ SpeckerNode c) (z : X) :
    (fun a b : {x : X // (e x).Lt (e z)} => (e a.val).Lt (e b.val)) ≃r
      ((· < ·) : Iio (e z).height → Iio (e z).height → Prop) where
  toFun a := ⟨(e a.val).height, a.property.1⟩
  invFun α := ⟨e.symm (speckerRestrict hc (e z) α), by simpa using speckerRestrict_lt hc (e z) α⟩
  left_inv a := by
    apply Subtype.ext
    exact e.symm_apply_eq.mpr (speckerRestrict_unique hc a.property)
  right_inv α := by apply Subtype.ext; simp [speckerRestrict]
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      exact ⟨h, fun x hx => (a.property.2 x hx).trans (b.property.2 x (hx.trans h)).symm⟩
    · exact And.left

private noncomputable def speckerOrder {c : Cardinal.{u}} (hc : c.IsRegular)
    {X : Type (u+1)} (e : X ≃ SpeckerNode c) : OMA.S_mo_307571.TreeOrder X where
  lt := fun a b => (e a).Lt (e b)
  irrefl := fun _ h => lt_irrefl _ h.1
  trans := fun h k => ⟨h.1.trans k.1, fun x hx => (h.2 x hx).trans (k.2 x (hx.trans h.1))⟩
  predWellOrder z := by
    let iso := speckerPredIso hc e z
    change IsWellOrder {x : X // (e x).Lt (e z)} (fun a b => (e a.val).Lt (e b.val))
    have h : (fun a b : {x : X // (e x).Lt (e z)} => (e a.val).Lt (e b.val)) =
        Function.onFun (· < ·) iso := by
      funext a b
      exact propext iso.map_rel_iff.symm
    rw [h]
    exact iso.injective.isWellOrder (· < ·)

private theorem specker_height {c : Cardinal.{u}} (hc : c.IsRegular)
    {X : Type (u+1)} (e : X ≃ SpeckerNode c) (z : X) :
    OMA.S_mo_307571.nodeHeight (speckerOrder hc e) z = Ordinal.lift.{u+1} (e z).height := by
  letI : IsWellOrder {x : X // (e x).Lt (e z)} (fun a b => (e a.val).Lt (e b.val)) :=
    (speckerOrder hc e).predWellOrder z
  exact ((Ordinal.type_eq).mpr ⟨speckerPredIso hc e z⟩).trans (Ordinal.type_lt_Iio _)

private theorem lift_strongPrelimit {c : Cardinal.{u}} (hc : c.IsStrongPrelimit) :
    (Cardinal.lift.{u+1} c).IsStrongPrelimit := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Cardinal.lt_lift_iff.mp ha
  simpa only [Cardinal.lift_power, Cardinal.lift_two] using Cardinal.lift_lt.mpr (hc hb)

private theorem specker_level_card {c : Cardinal.{u}} (hc : c.IsInaccessible)
    (hl : (Cardinal.lift.{u+1} c).IsStrongPrelimit)
    (α : Ordinal.{u}) (hα : α < (Order.succ c).ord) :
    #{a : SpeckerNode c // a.height = α} ≤ Cardinal.lift.{u+1} c := by
  let K := Iio c.ord × Iio c.ord
  let L := {a : SpeckerNode c // a.height = α}
  let D (a : L) := {x : Ordinal.{u} // x < α ∧ a.val.val x ≠ approximation c α x}
  let E := stageIndex c α (specker_card_le hα)
  let point (a : L) (x : D a) : K :=
    (E ⟨x.val, x.property.1⟩, ⟨a.val.val x.val, a.val.val_lt x.val (by rw [a.property]; exact x.property.1)⟩)
  let code (a : L) : Set K := range (point a)
  have hK : #K = Cardinal.lift.{u+1} c := by
    have hr : (Cardinal.lift.{u+1} c).IsRegular := hc.isRegular.lift
    simp [K, mk_prod, Cardinal.mk_Iio_ordinal, mul_eq_self hr.aleph0_le]
  have hD (a : L) : #(D a) < Cardinal.lift.{u+1} c := by simpa only [a.property] using a.val.small
  have hcof : (#K).ord.cof = Cardinal.lift.{u+1} c := by
    have hr : (Cardinal.lift.{u+1} c).IsRegular := hc.isRegular.lift
    rw [hK, hr.cof_ord]
  let encode (a : L) : {s : Set K // #s < (#K).ord.cof} :=
    ⟨code a, hcof.symm ▸ mk_range_le.trans_lt (hD a)⟩
  have match_value (a b : L) (h : code a = code b) (x : D a) : a.val.val x.val = b.val.val x.val := by
    have hmem : point a x ∈ code a := mem_range_self x
    rw [h] at hmem
    obtain ⟨y, hy⟩ := hmem
    have hyx : y.val = x.val := congrArg Subtype.val (E.injective (congrArg Prod.fst hy))
    have hv : b.val.val y.val = a.val.val x.val := congrArg (fun t : K => t.2.val) hy
    rwa [hyx, eq_comm] at hv
  refine (mk_le_of_injective (f := encode) ?_).trans (le_of_eq ?_)
  · intro a b h
    have hcode : code a = code b := congrArg Subtype.val h
    apply Subtype.ext
    apply speckerNode_ext (a.property.trans b.property.symm)
    funext x
    by_cases hx : x < α
    · by_cases ha : a.val.val x = approximation c α x
      · by_cases hb : b.val.val x = approximation c α x
        · exact ha.trans hb.symm
        · exact (match_value b a hcode.symm ⟨x, hx, hb⟩).symm
      · exact match_value a b hcode ⟨x, hx, ha⟩
    · have ha : a.val.height ≤ x := a.property.le.trans (le_of_not_gt hx)
      have hb : b.val.height ≤ x := b.property.le.trans (le_of_not_gt hx)
      exact (a.val.val_zero x ha).trans (b.val.val_zero x hb).symm
  · exact (Cardinal.mk_subset_mk_lt_cof (hK.symm ▸ hl)).trans hK

private theorem specker_card {c : Cardinal.{u}} (hc : c.IsInaccessible)
    (hl : (Cardinal.lift.{u+1} c).IsStrongPrelimit) :
    #(SpeckerNode c) = Cardinal.lift.{u+1} (Order.succ c) := by
  let J := Iio (Order.succ c).ord
  let S (i : J) : Set (SpeckerNode c) := {a | a.height = i.val}
  have hJ : #J = Cardinal.lift.{u+1} (Order.succ c) := by simp [J, Cardinal.mk_Iio_ordinal]
  have hcover : (⋃ i, S i) = Set.univ := eq_univ_of_forall fun a => mem_iUnion.mpr ⟨⟨a.height, a.height_lt⟩, rfl⟩
  have hcs : Cardinal.lift.{u+1} c ≤ Cardinal.lift.{u+1} (Order.succ c) := Cardinal.lift_le.mpr (Order.le_succ c)
  have hr : (Cardinal.lift.{u+1} c).IsRegular := hc.isRegular.lift
  apply le_antisymm
  · calc
      #(SpeckerNode c) = #(⋃ i, S i) := by rw [hcover, mk_univ]
      _ ≤ #J * ⨆ i, #(S i) := mk_iUnion_le S
      _ ≤ Cardinal.lift.{u+1} (Order.succ c) * Cardinal.lift.{u+1} c := by
        rw [hJ]
        exact mul_le_mul' le_rfl (ciSup_le' fun i : J => specker_level_card hc hl i.val i.property)
      _ = _ := by rw [mul_eq_max (hr.aleph0_le.trans hcs) hr.aleph0_le, max_eq_left hcs]
  · rw [← hJ]
    exact mk_le_of_injective (f := speckerBase hc.isRegular) (fun a b h =>
      Subtype.ext (congrArg SpeckerNode.height h))

private theorem specker_bound {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) {I : Type (u+1)}
    (hI : #I ≤ Cardinal.lift.{u+1} c) (f : I → Iio (Order.succ c).ord) :
    ∃ j : Iio (Order.succ c).ord, ∀ i, (f i).val < j.val := by
  by_contra! h
  let S (i : I) := Iio (Order.succ (f i).val)
  have hs (i : I) : #(S i) ≤ Cardinal.lift.{u+1} c := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le]
    exact specker_card_le ((isSuccLimit_ord (hc.trans (Order.le_succ c))).succ_lt (f i).property)
  have hsub : Iio (Order.succ c).ord ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨i, hi⟩ := h ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨i, Order.lt_succ_iff.mpr hi⟩
  have hlinf : ℵ₀ ≤ Cardinal.lift.{u+1} c := by
    have hh : Cardinal.lift.{u+1} (ℵ₀ : Cardinal.{u}) ≤ Cardinal.lift.{u+1} c := Cardinal.lift_le.mpr hc
    simpa only [Cardinal.lift_aleph0] using hh
  have hle := calc
    #(Iio (Order.succ c).ord) ≤ #(⋃ i, S i) := mk_subtype_mono hsub
    _ ≤ #I * ⨆ i, #(S i) := mk_iUnion_le S
    _ ≤ Cardinal.lift.{u+1} c * Cardinal.lift.{u+1} c := mul_le_mul' hI (ciSup_le' hs)
    _ = Cardinal.lift.{u+1} c := mul_eq_self hlinf
  rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.lift_le] at hle
  exact (Order.lt_succ c).not_ge hle

private theorem specker_node_fiber {c : Cardinal.{u}} (hc : c.IsRegular)
    (a : SpeckerNode c) (t : Iio c.ord) :
    #{x : Ordinal.{u} // x < a.height ∧ a.val x = t.val} < Cardinal.lift.{u+1} c := by
  have hl : (Cardinal.lift.{u+1} c).IsRegular := hc.lift
  let A : Set Ordinal.{u} := {x | x < a.height ∧ a.val x ≠ approximation c a.height x}
  let B : Set Ordinal.{u} := {x | x < a.height ∧ approximation c a.height x ≤ t.val}
  refine (mk_subtype_mono (q := fun x => x ∈ A ∪ B) ?_).trans_lt
    (specker_small_union hl.aleph0_le a.small
      ((approximation_properties hc a.height (specker_card_le a.height_lt)).2.1 _ t.property))
  intro x hx
  by_cases h : a.val x = approximation c a.height x
  · exact Or.inr ⟨hx.1, (h.symm.trans hx.2).le⟩
  · exact Or.inl ⟨hx.1, h⟩

private theorem specker_no_branch {c : Cardinal.{u}} (hc : c.IsRegular)
    (b : Iio (Order.succ c).ord → SpeckerNode c) (hb : ∀ i j, i < j → (b i).Lt (b j)) : False := by
  let J := Iio (Order.succ c).ord
  let K := Iio c.ord
  have hJ : #J = Cardinal.lift.{u+1} (Order.succ c) := by simp [J, Cardinal.mk_Iio_ordinal]
  have hK : #K = Cardinal.lift.{u+1} c := by simp [K, Cardinal.mk_Iio_ordinal]
  have hJK : ¬ #J ≤ Cardinal.lift.{u+1} c := by
    rw [hJ, Cardinal.lift_le]
    exact (Order.lt_succ c).not_ge
  have hr : (Cardinal.lift.{u+1} c).IsRegular := hc.lift
  have hcofinal (x : J) : ∃ i : J, x.val < (b i).height := by
    by_contra! h
    let f (i : J) : Iio (Order.succ x.val) := ⟨(b i).height, Order.lt_succ_iff.mpr (h i)⟩
    have hf : StrictMono f := fun i j hij => (hb i j hij).1
    have hle : #(Iio (Order.succ x.val)) ≤ Cardinal.lift.{u+1} c := by
      rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le]
      exact specker_card_le ((isSuccLimit_ord (hc.aleph0_le.trans (Order.le_succ c))).succ_lt x.property)
    exact hJK ((mk_le_of_injective hf.injective).trans hle)
  let i (x : J) : J := (hcofinal x).choose
  have hi (x : J) : x.val < (b (i x)).height := (hcofinal x).choose_spec
  let f (x : J) : K := ⟨(b (i x)).val x.val, (b (i x)).val_lt _ (hi x)⟩
  have hf (x j : J) (hx : x.val < (b j).height) : (f x).val = (b j).val x.val := by
    rcases lt_trichotomy (i x) j with h | h | h
    · exact (hb _ _ h).2 _ (hi x)
    · change (b (i x)).val x.val = _
      rw [h]
    · exact ((hb _ _ h).2 _ hx).symm
  let S (t : K) : Set J := {x | f x = t}
  have hs (t : K) : #(S t) < Cardinal.lift.{u+1} c := by
    by_contra! h
    obtain ⟨e⟩ := (Cardinal.le_def K (S t)).mp (hK.trans_le h)
    obtain ⟨x, hx⟩ := specker_bound hc.aleph0_le hK.le (fun k => (e k).val)
    obtain ⟨j, hj⟩ := hcofinal x
    let q (k : K) : {y : Ordinal.{u} // y < (b j).height ∧ (b j).val y = t.val} :=
      ⟨(e k).val.val, (hx k).trans hj,
        (hf (e k).val j ((hx k).trans hj)).symm.trans (congrArg Subtype.val (e k).property)⟩
    have hq : Function.Injective q := fun a k hab => e.injective (Subtype.ext (Subtype.ext
      (congrArg (fun x : {y : Ordinal.{u} // y < (b j).height ∧ (b j).val y = t.val} => x.val) hab)))
    exact (specker_node_fiber hc (b j) t).not_ge (hK.symm.trans_le (mk_le_of_injective hq))
  have hcover : (⋃ t, S t) = Set.univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨f x, rfl⟩
  exact hJK (calc
    #J = #(⋃ t, S t) := by rw [hcover, mk_univ]
    _ ≤ #K * ⨆ t, #(S t) := mk_iUnion_le S
    _ ≤ Cardinal.lift.{u+1} c * Cardinal.lift.{u+1} c := mul_le_mul' hK.le (ciSup_le' fun t => (hs t).le)
    _ = Cardinal.lift.{u+1} c := mul_eq_self hr.aleph0_le)

private theorem specker {c : Cardinal.{u}} (hc : c.IsInaccessible) :
    ¬ OMA.S_mo_307571.HasTreeProperty (Order.succ c) := by
  let α := (Order.succ c).ord
  let T := α.toZFSet
  have hT : T.card = Order.succ c := (Ordinal.card_toZFSet α).trans (Cardinal.card_ord _)
  have hl := lift_strongPrelimit hc.isStrongLimit.two_power_lt
  have hcard : #↥T = #(SpeckerNode c) := by
    rw [ZFSet.cardinalMk_coe_sort, hT, specker_card hc hl]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  intro htree
  obtain ⟨b, hb⟩ := htree T (speckerOrder hc.isRegular e) hT (by
    intro o
    by_cases he : ∃ z : ↥T, OMA.S_mo_307571.nodeHeight (speckerOrder hc.isRegular e) z = o
    · obtain ⟨z, hz⟩ := he
      have H (x : {x : ↥T // OMA.S_mo_307571.nodeHeight (speckerOrder hc.isRegular e) x = o}) :
          (e x.val).height = (e z).height := by
        have hx := x.property.trans hz.symm
        rw [specker_height, specker_height] at hx
        exact le_antisymm (Ordinal.lift_le.mp hx.le) (Ordinal.lift_le.mp hx.ge)
      have hle := mk_le_of_injective (f := fun x => (⟨e x.val, H x⟩ : {a : SpeckerNode c // a.height = (e z).height}))
        (fun a b h => Subtype.ext (e.injective (congrArg Subtype.val h)))
      exact hle.trans_lt ((specker_level_card hc hl (e z).height (e z).height_lt).trans_lt
        (Cardinal.lift_lt.mpr (Order.lt_succ c)))
    · have : IsEmpty {x : ↥T // OMA.S_mo_307571.nodeHeight (speckerOrder hc.isRegular e) x = o} :=
        ⟨fun x => he ⟨x.val, x.property⟩⟩
      rw [Cardinal.mk_eq_zero _]
      have hr : (Cardinal.lift.{u+1} c).IsRegular := hc.isRegular.lift
      exact hr.pos.trans (Cardinal.lift_lt.mpr (Order.lt_succ c)))
  exact specker_no_branch hc.isRegular (fun i => e (b i)) hb

private def UniformAt {X : Type v} (U : Ultrafilter X) (c : Cardinal.{v}) : Prop :=
  ∀ s : Set X, s ∈ U → c ≤ #s

private theorem measure_map_complete {X Y : Type v} {c : Cardinal.{v}}
    (U : Ultrafilter X) (h : CardinalInterFilter (U : Filter X) c) (f : X → Y) :
    CardinalInterFilter (U.map f : Filter Y) c := by
  letI := h
  constructor
  intro A hA hmem
  rw [sInter_eq_iInter]
  change (⋂ a : A, a.val) ∈ U.map f
  rw [Ultrafilter.mem_map, Set.preimage_iInter]
  exact (Filter.cardinal_iInter_mem hA).mpr fun a => Ultrafilter.mem_map.mp (hmem a.val a.property)

private theorem measure_map_uniform {X Y : Type v} {c : Cardinal.{v}} (U : Ultrafilter X)
    (h : UniformAt U c) (e : X ↪ Y) : UniformAt (U.map e) c := by
  intro s hs
  exact (h _ (Ultrafilter.mem_map.mp hs)).trans (mk_le_of_injective
    (f := fun x : e ⁻¹' s => (⟨e x.val, x.property⟩ : s))
    (fun a b hab => Subtype.ext (e.injective (congrArg Subtype.val hab))))

private theorem measure_minimal_partition {X : Type v} {d : Cardinal.{v}} (U : Ultrafilter X)
    (hd : CardinalInterFilter (U : Filter X) d) (hnull : ∀ x : X, ({x} : Set X) ∉ U) :
    ∃ (Y : Type v) (V : Ultrafilter Y), d ≤ #Y ∧ #Y ≤ #X ∧
      CardinalInterFilter (V : Filter Y) #Y ∧ UniformAt V #Y := by
  let B : Set Cardinal.{v} := {c | ∃ A : Set (Set X), #A = c ∧ (∀ a ∈ A, a ∈ U) ∧ ⋂₀ A ∉ U}
  let D := range (fun x : X => ({x} : Set X)ᶜ)
  have hDmem : ∀ a ∈ D, a ∈ U := by
    rintro _ ⟨x, rfl⟩
    exact Ultrafilter.compl_mem_iff_notMem.mpr (hnull x)
  have hDempty : ⋂₀ D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_sInter.mp hx _ (mem_range_self x)) (mem_singleton x)
  have hDB : #D ∈ B := ⟨D, rfl, hDmem, hDempty.symm ▸ Filter.empty_notMem (U : Filter X)⟩
  let c := wellFounded_lt.min B ⟨#D, hDB⟩
  have hmin {a : Cardinal.{v}} (ha : a ∈ B) : c ≤ a := wellFounded_lt.min_le ha
  have hcB : c ∈ B := wellFounded_lt.min_mem B ⟨#D, hDB⟩
  obtain ⟨A, hA, hmem, hbad⟩ := hcB
  have hcd : d ≤ c := by
    apply le_of_not_gt
    intro h
    exact hbad (hd.cardinal_sInter_mem A (hA.symm ▸ h) hmem)
  have hcX : c ≤ #X := (hmin hDB).trans mk_range_le
  have hc : CardinalInterFilter (U : Filter X) c := by
    constructor
    intro S hS hs
    by_contra hn
    exact hS.not_ge (hmin ⟨S, rfl, hs, hn⟩)
  letI := hc
  have choose_bad (x : X) (hx : x ∉ ⋂₀ A) : ∃ a : A, x ∉ a.val := by
    by_contra! h
    exact hx (mem_sInter.mpr fun a ha => h ⟨a, ha⟩)
  have hcompl : (⋂₀ A)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hbad
  obtain ⟨x₀, hx₀⟩ := Filter.nonempty_of_mem (f := (U : Filter X)) hcompl
  let f (x : X) : A := if hx : x ∉ ⋂₀ A then (choose_bad x hx).choose else (choose_bad x₀ hx₀).choose
  have hf (x : X) (hx : x ∉ ⋂₀ A) : x ∉ (f x).val := by
    dsimp only [f]
    rw [dif_pos hx]
    exact (choose_bad x hx).choose_spec
  have hnull_fiber (a : A) : (f ⁻¹' ({a} : Set A)) ∉ U := by
    intro ha
    obtain ⟨x, ⟨hxa, hxc⟩, hx⟩ := Filter.nonempty_of_mem (f := (U : Filter X))
      (Filter.inter_mem (Filter.inter_mem ha hcompl) (hmem a.val a.property))
    have he : f x = a := hxa
    exact hf x hxc (he.symm ▸ hx)
  have huniform : UniformAt (U.map f) c := by
    intro s hs
    by_contra! hs'
    let Q (a : s) : Set X := (f ⁻¹' ({a.val} : Set A))ᶜ
    have hQ : (⋂ a, Q a) ∈ U := (Filter.cardinal_iInter_mem hs').mpr fun a =>
      Ultrafilter.compl_mem_iff_notMem.mpr (hnull_fiber a.val)
    obtain ⟨x, hx, hxs⟩ := Filter.nonempty_of_mem (f := (U : Filter X))
      (Filter.inter_mem hQ (Ultrafilter.mem_map.mp hs))
    exact (mem_iInter.mp hx ⟨f x, hxs⟩) rfl
  exact ⟨A, U.map f, hA.symm ▸ hcd, hA.symm ▸ hcX,
    hA.symm ▸ measure_map_complete U hc f, hA.symm ▸ huniform⟩

private theorem measure_strongPrelimit {Y : Type v} {c : Cardinal.{v}} (U : Ultrafilter Y)
    (hc : CardinalInterFilter (U : Filter Y) c) (hu : UniformAt U c)
    (hY : #Y = c) (hinf : ℵ₀ ≤ c) : c.IsStrongPrelimit := by
  letI := hc
  intro d hd
  by_contra! h
  have hle : #Y ≤ #(Set d.out) := by rwa [hY, mk_set, mk_out]
  obtain ⟨e⟩ := (Cardinal.le_def Y (Set d.out)).mp hle
  let A : Set d.out := {i | {x : Y | i ∈ e x} ∈ U}
  let B (i : d.out) : Set Y := {x | i ∈ e x ↔ i ∈ A}
  have hB (i : d.out) : B i ∈ U := by
    by_cases hi : i ∈ A
    · exact Filter.mem_of_superset (show {x : Y | i ∈ e x} ∈ U from hi) (fun _ hx => ⟨fun _ => hi, fun _ => hx⟩)
    · refine Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hi) fun _ hx => ?_
      exact ⟨fun hh => False.elim (hx hh), fun hh => False.elim (hi hh)⟩
  have hI : (⋂ i, B i) ∈ U := (Filter.cardinal_iInter_mem (by rwa [mk_out] : #d.out < c)).mpr hB
  have hsub : Subsingleton (⋂ i, B i : Set Y) := ⟨fun a b => Subtype.ext (e.injective (by
    ext i
    exact (mem_iInter.mp a.property i).trans (mem_iInter.mp b.property i).symm))⟩
  letI := hsub
  have hle₁ : #(⋂ i, B i : Set Y) ≤ 1 := by
    simpa using (mk_le_of_injective (f := fun _ : (⋂ i, B i : Set Y) => (PUnit.unit : PUnit.{v+1}))
      (fun _ _ _ => Subsingleton.elim _ _))
  exact (one_lt_aleph0.trans_le hinf).not_ge ((hu _ hI).trans hle₁)

private theorem measure_from_compact {δ κ : Cardinal.{u}} (hκ : AlmostStronglyCompact δ κ)
    (hδ : ℵ₀ < δ) :
    ∃ (ζ : Cardinal.{u}) (U : Ultrafilter (Iio ζ.ord)), δ ≤ ζ ∧ ζ ≤ Order.succ (max κ δ) ∧
      CardinalInterFilter (U : Filter (Iio ζ.ord)) (Cardinal.lift.{u+1} ζ) ∧
      UniformAt U (Cardinal.lift.{u+1} ζ) := by
  let β := max κ δ
  let α := (Order.succ β).ord
  let X := α.toZFSet
  have hX : #↥X = Cardinal.lift.{u+1} (Order.succ β) := by
    rw [ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet, Cardinal.card_ord]
  have hr : (Cardinal.lift.{u+1} (Order.succ β)).IsRegular := (isRegular_succ (hδ.le.trans (le_max_right _ _))).lift
  let F := Filter.cocardinal ↥X hr
  have hF : F.NeBot := by
    rw [Filter.neBot_iff]
    intro h
    have hb : (∅ : Set ↥X) ∈ F := by rw [h]; simp
    have hn := Filter.mem_cocardinal.mp hb
    rw [compl_empty, mk_univ, hX] at hn
    exact lt_irrefl _ hn
  have hc : CardinalComplete κ F := by
    intro S hs hm
    have hle : Cardinal.lift.{u+1} κ ≤ Cardinal.lift.{u+1} (Order.succ β) :=
      Cardinal.lift_le.mpr ((le_max_left κ δ).trans (Order.le_succ β))
    exact (cardinal_sInter_mem (hs.trans_le hle)).mpr hm
  obtain ⟨U, hUF, hU⟩ := hκ X F hF hc
  have hnull (x : ↥X) : ({x} : Set ↥X) ∉ U := Ultrafilter.compl_mem_iff_notMem.mp
    (hUF (Filter.mem_cocardinal.mpr (by
      rw [compl_compl, mk_singleton]
      exact one_lt_aleph0.trans_le hr.aleph0_le)))
  obtain ⟨Y, V, hYδ, hYX, hV, hVu⟩ := measure_minimal_partition U ⟨hU⟩ hnull
  rw [hX] at hYX
  obtain ⟨ζ, hζ, hY⟩ := Cardinal.le_lift_iff.mp hYX
  have hδζ : δ ≤ ζ := Cardinal.lift_le.mp (hYδ.trans hY.symm.le)
  have hJ : #(Iio ζ.ord) = #Y := by rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, hY]
  obtain ⟨e⟩ := Cardinal.eq.mp hJ.symm
  exact ⟨ζ, V.map e, hδζ, hζ, hY.symm ▸ measure_map_complete V hV e,
    hY.symm ▸ measure_map_uniform V hVu e.toEmbedding⟩

private theorem measure_lift_unct {c : Cardinal.{u}} (h : ℵ₀ < c) :
    ℵ₀ < Cardinal.lift.{u+1} c := by
  simpa only [Cardinal.lift_aleph0] using (Cardinal.lift_lt.mpr h :
    Cardinal.lift.{u+1} (ℵ₀ : Cardinal.{u}) < Cardinal.lift.{u+1} c)

private theorem measure_cofinal (α : Ordinal.{u}) :
    ∃ s : Set (Iio α), IsCofinal s ∧ #s = Cardinal.lift.{u+1} α.cof := by
  have h : Order.cof (Iio α) = Cardinal.lift.{u+1} α.cof := by
    rw [← Ordinal.cof_type, Ordinal.type_lt_Iio, Ordinal.lift_cof]
  rw [← h]
  exact Order.exists_cof_eq _

private theorem measure_tail {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (U : Ultrafilter (Iio c.ord))
    (hU : UniformAt U (Cardinal.lift.{u+1} c)) (i : Iio c.ord) :
    {x : Iio c.ord | i < x} ∈ U := by
  apply Ultrafilter.compl_notMem_iff.mp
  intro hn
  have hi : Order.succ i.val < c.ord := (isSuccLimit_ord hc).succ_lt i.property
  have he : #({x : Iio c.ord | i < x}ᶜ : Set (Iio c.ord)) ≤ #(Iio (Order.succ i.val)) := by
    let f (x : ({x : Iio c.ord | i < x}ᶜ : Set (Iio c.ord))) : Iio (Order.succ i.val) :=
      ⟨x.val.val, Order.lt_succ_iff.mpr (le_of_not_gt (show ¬ i.val < x.val.val from x.property))⟩
    exact mk_le_of_injective (f := f) (fun a b h => Subtype.ext (Subtype.ext
      (congrArg (fun t : Iio (Order.succ i.val) => t.val) h)))
  have hsmall : #(Iio (Order.succ i.val)) < Cardinal.lift.{u+1} c := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
    exact Cardinal.lt_ord.mp hi
  exact (he.trans_lt hsmall).not_ge (hU _ hn)

private theorem measure_inaccessible {c : Cardinal.{u}} (hc : ℵ₀ < c)
    (U : Ultrafilter (Iio c.ord)) (hU : UniformAt U (Cardinal.lift.{u+1} c))
    (hC : CardinalInterFilter (U : Filter (Iio c.ord)) (Cardinal.lift.{u+1} c)) : c.IsInaccessible := by
  letI := hC
  have hJ : #(Iio c.ord) = Cardinal.lift.{u+1} c := by rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
  refine isInaccessible_def.mpr ⟨hc, ?_, (isStrongLimit_iff (c := c)).mpr ⟨(aleph0_pos.trans hc).ne', ?_⟩⟩
  · refine (isRegular_iff c).mpr ⟨hc.le, ?_⟩
    by_contra! h
    obtain ⟨s, hs, he⟩ := measure_cofinal c.ord
    have hs' : #s < Cardinal.lift.{u+1} c := by rw [he, Cardinal.lift_lt]; exact h
    let tail (a : s) : Set (Iio c.ord) := {x | a.val < x}
    have ht : (⋂ a : s, tail a) ∈ U := (Filter.cardinal_iInter_mem hs').mpr
      (fun a => measure_tail hc.le U hU a.val)
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (f := (U : Filter (Iio c.ord))) ht
    obtain ⟨a, ha, hxa⟩ := hs x
    exact hxa.not_gt (mem_iInter.mp hx ⟨a, ha⟩)
  · intro d hd
    have hpre := measure_strongPrelimit U hC hU hJ (measure_lift_unct hc).le
    apply Cardinal.lift_lt.{u,u+1}.mp
    simpa only [Cardinal.lift_power, Cardinal.lift_two] using hpre (Cardinal.lift_lt.mpr hd)

private theorem measure_normal {c : Cardinal.{u}} (hc : ℵ₀ < c)
    (U : Ultrafilter (Iio c.ord)) (hU : UniformAt U (Cardinal.lift.{u+1} c))
    (hC : CardinalInterFilter (U : Filter (Iio c.ord)) (Cardinal.lift.{u+1} c)) :
    ∃ V : Ultrafilter (Iio c.ord),
      CardinalInterFilter (V : Filter (Iio c.ord)) (Cardinal.lift.{u+1} c) ∧
      (∀ i : Iio c.ord, {x : Iio c.ord | i < x} ∈ V) ∧
      (∀ g : Iio c.ord → Iio c.ord, {x : Iio c.ord | g x < x} ∈ V →
        ∃ i : Iio c.ord, {x : Iio c.ord | g x ≤ i} ∈ V) := by
  let J := Iio c.ord
  letI := hC
  let R (f g : J → J) : Prop := {x : J | f x < g x} ∈ U
  have hR : WellFounded R := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    constructor
    rintro ⟨f, hf⟩
    let A (n : ULift.{u+1} ℕ) : Set J := {x | f (n.down + 1) x < f n.down x}
    have hn : #(ULift.{u+1} ℕ) < Cardinal.lift.{u+1} c := by
      simpa only [mk_uLift, mk_nat, Cardinal.lift_aleph0] using measure_lift_unct hc
    have hA : (⋂ n, A n) ∈ U := (Filter.cardinal_iInter_mem hn).mpr fun n => hf n.down
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (f := (U : Filter J)) hA
    exact (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt : WellFounded ((· < ·) : J → J → Prop))).false
      ⟨fun n => f n x, fun n => mem_iInter.mp hx ⟨n⟩⟩
  let A : Set (J → J) := {f | ∀ i : J, {x : J | i < f x} ∈ U}
  have hA : A.Nonempty := ⟨id, fun i => measure_tail hc.le U hU i⟩
  let f := hR.min A hA
  have hf : f ∈ A := hR.min_mem A hA
  refine ⟨U.map f, measure_map_complete U hC f, fun i => Ultrafilter.mem_map.mpr (hf i), ?_⟩
  intro g hg
  by_contra! hn
  have hgf : g ∘ f ∈ A := by
    intro i
    have hcomp : ({x : J | g x ≤ i}ᶜ : Set J) ∈ U.map f := Ultrafilter.compl_mem_iff_notMem.mpr (hn i)
    have hEq : ({x : J | g x ≤ i}ᶜ : Set J) = {x | i < g x} := by
      ext x
      change (¬ g x ≤ i) ↔ i < g x
      exact not_le
    rw [hEq] at hcomp
    exact Ultrafilter.mem_map.mp hcomp
  exact hR.not_lt_min A hgf (Ultrafilter.mem_map.mp hg)

private theorem measure_normal_prelimit {c : Cardinal.{u}} (hc : c.IsInaccessible)
    (V : Ultrafilter (Iio c.ord))
    (ht : ∀ i : Iio c.ord, {x : Iio c.ord | i < x} ∈ V)
    (hn : ∀ g : Iio c.ord → Iio c.ord, {x : Iio c.ord | g x < x} ∈ V →
      ∃ i : Iio c.ord, {x : Iio c.ord | g x ≤ i} ∈ V) :
    {a : Iio c.ord | a.val.card.IsStrongPrelimit} ∈ V := by
  let J := Iio c.ord
  by_contra h
  have bad (a : J) (ha : ¬ a.val.card.IsStrongPrelimit) :
      ∃ d : Cardinal.{u}, d < a.val.card ∧ a.val.card ≤ 2 ^ d := by
    by_contra! hd
    exact ha (fun hd' hb => hd hd' hb)
  let zero : J := ⟨0, (isSuccLimit_ord hc.isRegular.aleph0_le).bot_lt⟩
  let g (a : J) : J := if ha : ¬ a.val.card.IsStrongPrelimit then
    ⟨(bad a ha).choose.ord, (ord_lt_ord.mpr ((bad a ha).choose_spec.1.trans (Cardinal.lt_ord.mp a.property)))⟩
    else zero
  have hg : {a : J | g a < a} ∈ V := Filter.mem_of_superset
    (Ultrafilter.compl_mem_iff_notMem.mpr h) (by
      intro a ha
      change ¬ a.val.card.IsStrongPrelimit at ha
      change (g a).val < a.val
      dsimp only [g]
      rw [dif_pos ha]
      exact (ord_lt_ord.mpr (bad a ha).choose_spec.1).trans_le (ord_le.mpr le_rfl))
  obtain ⟨b, hb⟩ := hn g hg
  have hb' : b.val.card < c := Cardinal.lt_ord.mp b.property
  have hp : 2 ^ b.val.card < c := hc.isStrongLimit.two_power_lt hb'
  let t : J := ⟨(Order.succ ((2 : Cardinal.{u}) ^ b.val.card)).ord,
    ord_lt_ord.mpr (hc.isSuccLimit.succ_lt hp)⟩
  obtain ⟨a, ⟨ha, hag⟩, hat⟩ := Filter.nonempty_of_mem (f := (V : Filter J))
    (Filter.inter_mem (Filter.inter_mem (Ultrafilter.compl_mem_iff_notMem.mpr h) hb) (ht t))
  change ¬ a.val.card.IsStrongPrelimit at ha
  change (g a).val ≤ b.val at hag
  dsimp only [g] at hag
  rw [dif_pos ha] at hag
  have hdb : (bad a ha).choose ≤ b.val.card := Cardinal.ord_le.mp hag
  have hab : a.val.card ≤ 2 ^ b.val.card := (bad a ha).choose_spec.2.trans
    (Cardinal.power_le_power_left (by simp) hdb)
  have halt : a.val < t.val := Cardinal.lt_ord.mpr (Order.lt_succ_iff.mpr hab)
  exact halt.not_gt hat

private theorem measure_cofinal_enum {c : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (a : Iio c.ord) (ha : 0 < a.val) (θ : Cardinal.{u}) (hθ : a.val.cof ≤ θ) :
    ∃ f : Iio θ.ord → Iio c.ord,
      (∀ j, (f j).val < a.val) ∧ (∀ x < a.val, ∃ j, x ≤ (f j).val) := by
  obtain ⟨s, hs, he⟩ := measure_cofinal a.val
  have hle : #s ≤ #(Iio θ.ord) := by
    rw [he, Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.lift_le]
    exact hθ
  obtain ⟨e⟩ := (Cardinal.le_def s (Iio θ.ord)).mp hle
  let f (j : Iio θ.ord) : Iio a.val := if hj : ∃ x : s, e x = j then hj.choose.val else ⟨0, ha⟩
  refine ⟨fun j => ⟨(f j).val, (show (f j).val < a.val from (f j).property).trans a.property⟩,
    fun j => (f j).property, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hs ⟨x, hx⟩
  let z : s := ⟨y, hy⟩
  refine ⟨e z, ?_⟩
  change x ≤ (f (e z)).val
  have hz : ∃ t : s, e t = e z := ⟨z, rfl⟩
  dsimp only [f]
  rw [dif_pos hz, e.injective hz.choose_spec]
  exact hxy

private theorem measure_ord_bound {c : Cardinal.{u}} (hc : c.IsRegular) {I : Type (u+1)}
    (hI : #I < Cardinal.lift.{u+1} c) (f : I → Iio c.ord) :
    ∃ b : Iio c.ord, ∀ i, (f i).val ≤ b.val := by
  let F (i : I) : Ordinal.{u+1} := Ordinal.lift.{u+1} (f i).val
  have hF : (⨆ i, F i) < Ordinal.lift.{u+1} c.ord := by
    rw [Cardinal.lift_ord]
    exact Cardinal.iSup_lt_ord_of_isRegular hc.lift hI (fun i => by
      rw [← Cardinal.lift_ord]
      exact Ordinal.lift_lt.mpr (f i).property)
  obtain ⟨b, hb, he⟩ := Ordinal.lt_lift_iff.mp hF
  refine ⟨⟨b, hb⟩, fun i => Ordinal.lift_le.mp ?_⟩
  rw [he]
  exact Ordinal.le_iSup F i

private theorem measure_below {c μ : Cardinal.{u}} (hc : c.IsInaccessible)
    (hμ : ℵ₀ < μ) (hμc : μ < c)
    (U : Ultrafilter (Iio c.ord)) (hU : UniformAt U (Cardinal.lift.{u+1} c))
    (hC : CardinalInterFilter (U : Filter (Iio c.ord)) (Cardinal.lift.{u+1} c)) :
    ∃ ρ : Cardinal.{u}, μ ≤ ρ ∧ ρ < c ∧ ρ.IsInaccessible := by
  by_contra! H
  obtain ⟨V, hV, ht, hn⟩ := measure_normal hc.1 U hU hC
  letI := hV
  let J := Iio c.ord
  let m : J := ⟨μ.ord, ord_lt_ord.mpr hμc⟩
  let S : Set J := {a | m < a ∧ a.val.card.IsStrongPrelimit}
  have hS : S ∈ V := Filter.inter_mem (ht m) (measure_normal_prelimit hc V ht hn)
  have hcard (a : S) : μ ≤ a.val.val.card := Cardinal.ord_le.mp a.property.1.le
  have hreg (a : S) : ¬ a.val.val.card.IsRegular := by
    intro h
    exact H _ (hcard a) (Cardinal.lt_ord.mp a.val.property)
      (isInaccessible_def.mpr ⟨hμ.trans_le (hcard a), h,
        (isStrongLimit_iff (c := a.val.val.card)).mpr ⟨(aleph0_pos.trans (hμ.trans_le (hcard a))).ne', a.property.2⟩⟩)
  let g (a : J) : J := ⟨a.val.cof.ord,
    ord_lt_ord.mpr ((Ordinal.cof_le_card a.val).trans_lt (Cardinal.lt_ord.mp a.property))⟩
  have hg : {a : J | g a < a} ∈ V := Filter.mem_of_superset hS (by
    intro a ha
    change a.val.cof.ord < a.val
    apply lt_of_le_of_ne (Cardinal.ord_le.mpr (Ordinal.cof_le_card _))
    intro he
    have he' : a.val.cof = a.val.card := by simpa only [Cardinal.card_ord] using congrArg Ordinal.card he
    have he'' : a.val.card.ord = a.val := (congrArg Cardinal.ord he'.symm).trans he
    exact hreg ⟨a, ha⟩ ((isRegular_iff _).mpr ⟨(hμ.trans_le (hcard ⟨a, ha⟩)).le,
      by rw [he'', he']⟩))
  obtain ⟨b, hb⟩ := hn g hg
  let W : Set J := S ∩ {a | g a ≤ b}
  have hW : W ∈ V := Filter.inter_mem hS hb
  let θ := b.val.card
  have hθ (a : W) : a.val.val.cof ≤ θ := Cardinal.ord_le.mp a.property.2
  have hpos (a : W) : 0 < a.val.val := bot_le.trans_lt (show μ.ord < a.val.val from a.property.1.1)
  let enum (a : W) := (measure_cofinal_enum hc.isRegular.aleph0_le a.val (hpos a) θ (hθ a)).choose
  have henum (a : W) := (measure_cofinal_enum hc.isRegular.aleph0_le a.val (hpos a) θ (hθ a)).choose_spec
  let K := Iio θ.ord
  let f (j : K) (a : J) : J := if ha : a ∈ W then enum ⟨a, ha⟩ j else m
  have hf (j : K) : {a : J | f j a < a} ∈ V := Filter.mem_of_superset hW (by
    intro a ha
    change (f j a).val < a.val
    dsimp only [f]
    rw [dif_pos ha]
    exact (henum ⟨a, ha⟩).1 j)
  let p (j : K) : J := (hn (f j) (hf j)).choose
  have hp (j : K) : {a : J | f j a ≤ p j} ∈ V := (hn (f j) (hf j)).choose_spec
  have hK : #K < Cardinal.lift.{u+1} c := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.lift_lt]
    exact Cardinal.lt_ord.mp b.property
  obtain ⟨q, hq⟩ := measure_ord_bound hc.isRegular hK p
  let q' : J := ⟨Order.succ q.val, (isSuccLimit_ord hc.isRegular.aleph0_le).succ_lt q.property⟩
  have hI : (⋂ j : K, {a : J | f j a ≤ p j}) ∈ V := (Filter.cardinal_iInter_mem hK).mpr hp
  obtain ⟨a, ⟨ha, hfa⟩, hqa⟩ := Filter.nonempty_of_mem (f := (V : Filter J))
    (Filter.inter_mem (Filter.inter_mem hW hI) (ht q'))
  obtain ⟨j, hj⟩ := (henum ⟨a, ha⟩).2 q'.val hqa
  have hfj : (enum ⟨a, ha⟩ j).val ≤ (p j).val := by
    have h := mem_iInter.mp hfa j
    change (f j a).val ≤ (p j).val at h
    dsimp only [f] at h
    rwa [dif_pos ha] at h
  exact (Order.lt_succ q.val).not_ge ((hj.trans hfj).trans (hq j))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307571.main) := by
  rintro ⟨μ, κ, hμ, _, hκ, hsegment⟩
  have hδ : ℵ₀ < Order.succ μ := hμ.1.trans (Order.lt_succ μ)
  obtain ⟨c, U, hδc, hcb, hC, hU⟩ := measure_from_compact hκ hδ
  have hc : c.IsInaccessible := measure_inaccessible (hδ.trans_le hδc) U hU hC
  have hμc : μ < c := (Order.lt_succ μ).trans_le hδc
  have hdc : Order.succ μ < c := hc.isSuccLimit.succ_lt hμc
  have hcm : c ≤ max κ (Order.succ μ) := by
    by_contra! h
    exact (hc.isSuccLimit.succ_lt h).not_ge hcb
  have hck : c ≤ κ := (le_max_iff.mp hcm).resolve_right hdc.not_ge
  obtain ⟨ρ, hμρ, hρc, hρ⟩ := measure_below hc hμ.1 hμc U hU hC
  exact specker hρ (hsegment (Order.succ ρ) (isRegular_succ hρ.isRegular.aleph0_le)
    (hμρ.trans (Order.le_succ ρ)) ((hc.isSuccLimit.succ_lt hρc).trans_le hck))
