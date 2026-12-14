import OMAStatements.S_mo_428942

open OMA.S_mo_428942
open Cardinal Ordinal Order Set

namespace OMA.P_mo_428942

universe u

theorem smallClub (a b : Ordinal.{u}) (ha : ℵ₀ < a.cof) (hb : b < a) :
    ∃ C : Set (Iio a), IsClub C ∧ ∀ x ∈ C, b < x.val ∧ x.val.cof < a.cof := by
  classical
  have al : IsSuccLimit a := Ordinal.one_lt_cof_iff.mp (one_lt_aleph0.trans ha)
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := a) rfl
  let C : Set (Iio a) := {x | b < x.val ∧
    ∀ y < x.val, ∃ i : Iio a.cof.ord, y ≤ (f i).val ∧ (f i).val < x.val}
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · intro d hd hdn _ x hx
    obtain ⟨z, hz⟩ := hdn
    refine ⟨(hd hz).1.trans_le (hx.1 hz), fun y hy => ?_⟩
    have hya : y < a := hy.trans x.property
    have hny : ¬ ∀ z ∈ d, z ≤ (⟨y, hya⟩ : Iio a) :=
      fun h => hy.not_ge (hx.2 h)
    push_neg at hny
    obtain ⟨z, hz, hyz⟩ := hny
    obtain ⟨i, hi, hi'⟩ := (hd hz).2 y hyz
    exact ⟨i, hi, hi'.trans_le (hx.1 hz)⟩
  · intro x
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hf.isCofinal_range ⟨max x.val b, max_lt x.property hb⟩
    change max x.val b ≤ (f i).val at hi
    refine ⟨⟨(f i).val + 1, al.add_one_lt (f i).property⟩, ⟨?_, ?_⟩, ?_⟩
    · exact (le_max_right x.val b).trans_lt (hi.trans_lt (lt_add_one (f i).val))
    · intro y hy
      exact ⟨i, lt_add_one_iff.mp hy, lt_add_one _⟩
    · exact (le_max_left x.val b).trans (hi.trans (lt_add_one (f i).val).le)
  · intro x hx
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hf.isCofinal_range x
    let s : Set (Iio a.cof.ord) := {j | (f j).val < x.val}
    let g : s → Iio x.val := fun j => ⟨(f j.val).val, j.property⟩
    have hg : IsCofinal (range g) := by
      intro y
      obtain ⟨j, hj, hj'⟩ := hx.2 y.val y.property
      exact ⟨g ⟨j, hj'⟩, mem_range_self _, hj⟩
    have hji : ∀ j : s, j.val.val < i.val := by
      intro j
      exact hf.strictMono.lt_iff_lt.mp (j.property.trans_le hi)
    have hc : #s ≤ #(Iio i.val) :=
      mk_le_of_injective (f := fun j => (⟨j.val.val, hji j⟩ : Iio i.val)) (by
        intro j k h
        exact Subtype.ext (Subtype.ext (congrArg (fun x : Iio i.val => x.val) h)))
    have hco := (Order.cof_le hg).trans (mk_range_le.trans hc)
    rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, Cardinal.mk_Iio_ordinal, Cardinal.lift_le] at hco
    exact ⟨hx.1, hco.trans_lt (Cardinal.lt_ord.mp i.property)⟩

theorem stage0 (k : Cardinal.{u}) : mahloStage k 0 = {a | IsSuccLimit a.val} := by
  simp [mahloStage]

theorem stageSucc (k : Cardinal.{u}) (v : Ordinal.{u}) :
    mahloStage k (v + 1) = trace k (mahloStage k v) := by
  simp [mahloStage]

theorem stageLim (k : Cardinal.{u}) (v : Ordinal.{u}) (hv : IsSuccLimit v) :
    mahloStage k v = limitStage k v (fun w _ => mahloStage k w) := by
  simp [mahloStage, Ordinal.limitRecOn_limit, hv]

theorem rankBound (k : Cardinal.{u}) (v : Ordinal.{u}) :
    v < k.ord → ∀ a ∈ mahloStage k v, v ≤ a.val.cof.ord := by
  induction v using Ordinal.limitRecOn with
  | zero => simp
  | add_one v ih =>
    intro hv a ha
    rw [stageSucc] at ha
    change ℵ₀ < a.val.cof ∧ _ at ha
    have ap := Ordinal.one_lt_cof_iff.mp (one_lt_aleph0.trans ha.1)
    obtain ⟨C, hC, hsmall⟩ := smallClub a.val 0 ha.1 ap.bot_lt
    obtain ⟨x, hx, hxC⟩ := ha.2 hC
    have hx' := ih ((lt_add_one v).trans hv) _ hx
    exact add_one_le_iff.mpr (hx'.trans_lt (Cardinal.ord_lt_ord.mpr (hsmall x hxC).2))
  | limit v hv ih =>
    intro hvk a ha
    rw [stageLim k v hv, limitStage, if_pos hvk] at ha
    apply le_of_forall_lt
    intro w hw
    have hw' := hv.add_one_lt hw
    exact (lt_add_one w).trans_le (ih (w + 1) hw' (hw'.trans hvk) a (ha.2 (w + 1) hw'))

theorem rankAt (k : Cardinal.{u}) (hk : ℵ₀ < k) :
    ∀ a ∈ mahloStage k k.ord, a.val = a.val.cof.ord := by
  intro a ha
  rw [stageLim k k.ord (isSuccLimit_ord hk.le), limitStage, if_neg (lt_irrefl _), if_pos rfl] at ha
  refine le_antisymm (le_of_forall_lt fun w hw => ?_) (Ordinal.ord_cof_le _)
  have hw' := ha.1.add_one_lt hw
  exact (lt_add_one w).trans_le (rankBound k (w + 1) (hw'.trans a.property) a
    (ha.2 (w + 1) (hw'.trans a.property) hw'))

theorem later (k : Cardinal.{u}) (hk : ℵ₀ < k) (v : Ordinal.{u}) :
    k.ord ≤ v → ∃ b < k.ord, ∀ a ∈ mahloStage k v, b < a.val → a.val = a.val.cof.ord := by
  induction v using Ordinal.limitRecOn with
  | zero => intro hv; exact ((Cardinal.ord_pos.mpr (aleph0_pos.trans hk)).not_ge hv).elim
  | add_one v ih =>
    intro hv
    have hkv : k.ord ≤ v := by
      by_contra! h
      exact ((isSuccLimit_ord hk.le).add_one_lt h).not_ge hv
    obtain ⟨b, hb, hreg⟩ := ih hkv
    refine ⟨b, hb, fun a ha hab => ?_⟩
    rw [stageSucc] at ha
    change ℵ₀ < a.val.cof ∧ _ at ha
    by_contra hn
    have hca := lt_of_le_of_ne (Ordinal.ord_cof_le a.val) (Ne.symm hn)
    obtain ⟨C, hC, hc⟩ := smallClub a.val (max b a.val.cof.ord) ha.1 (max_lt hab hca)
    obtain ⟨x, hx, hxC⟩ := ha.2 hC
    have hxreg := hreg _ hx (lt_of_le_of_lt (le_max_left _ _) (hc x hxC).1)
    have hlt := Cardinal.ord_lt_ord.mpr (hc x hxC).2
    exact (not_lt_of_ge (le_max_right b a.val.cof.ord)) ((hc x hxC).1.trans (hxreg.trans_lt hlt))
  | limit v hv ih =>
    intro hkv
    rcases hkv.eq_or_lt with rfl | hkv
    · exact ⟨0, (Cardinal.ord_pos.mpr (aleph0_pos.trans hk)), fun a ha _ => rankAt k hk a ha⟩
    · classical
      rw [stageLim k v hv, limitStage, if_neg hkv.not_gt, if_neg hkv.ne']
      split
      next h =>
        let i := Classical.choice h ⟨k.ord, hkv⟩
        exact ⟨i.val, i.property, fun a ha hab => rankAt k hk a (ha.2 ⟨k.ord, hkv⟩ hab)⟩
      next h =>
        exact ⟨0, Cardinal.ord_pos.mpr (aleph0_pos.trans hk), by simp⟩

theorem stageLimitPoints (k : Cardinal.{u}) (v : Ordinal.{u}) :
    ∀ a ∈ mahloStage k v, IsSuccLimit a.val := by
  cases v using Ordinal.limitRecOn with
  | zero => simp [stage0]
  | add_one v =>
    intro a ha
    rw [stageSucc] at ha
    exact Ordinal.one_lt_cof_iff.mp (one_lt_aleph0.trans ha.1)
  | limit v hv =>
    intro a ha
    rw [stageLim k v hv, limitStage] at ha
    exact ha.1

end OMA.P_mo_428942

open OMA.P_mo_428942

theorem OMA.solution : type_of% @OMA.S_mo_428942.main := by
  intro k _ hk v hv _
  obtain ⟨b, hb, h⟩ := later k hk v hv
  let C : Set (Iio k.ord) := {a | b < a.val}
  refine ⟨C, ⟨?_, ?_⟩, fun a ha => ?_⟩
  · intro d hd hdn _ a ha
    obtain ⟨z, hz⟩ := hdn
    exact (show b < z.val from hd hz).trans_le (ha.1 hz)
  · intro a
    exact ⟨⟨max a.val (b+1), max_lt a.property ((isSuccLimit_ord hk.le).add_one_lt hb)⟩,
      (lt_add_one b).trans_le (le_max_right _ _), le_max_left a.val (b+1)⟩
  have he := h a ha.1 ha.2
  have hcard : a.val.card = a.val.cof := by
    conv_lhs => rw [he]
    exact card_ord _
  have hal := stageLimitPoints k v a ha.1
  exact ⟨by rwa [hcard], hcard.symm ▸ isRegular_cof hal⟩
