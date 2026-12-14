import OMAStatements.S_mo_275163

open OMA.S_mo_275163

theorem OMA.solution : type_of% @OMA.S_mo_275163.main := by
  intro Ω D _ _ dΩ dD i R AΩ AD hi hR hAΩ hAD p
  let fZ : (dΩ (p + 1)).ker →+ (dD (p + 1)).ker :=
    { toFun := fun z => ⟨i (p + 1) z.1, by
        show dD (p + 1) (i (p + 1) z.1) = 0
        rw [hi (p + 1) z.1, z.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  let gZ : (dD (p + 1)).ker →+ (dΩ (p + 1)).ker :=
    { toFun := fun z => ⟨R (p + 1) z.1, by
        show dΩ (p + 1) (R (p + 1) z.1) = 0
        rw [hR (p + 1) z.1, z.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  let fH : Cohom dΩ p →+ Cohom dD p :=
    QuotientAddGroup.lift (coboundarySubgroup dΩ p)
      ((QuotientAddGroup.mk' (coboundarySubgroup dD p)).comp fZ) (by
        rintro z ⟨y, hy⟩
        change QuotientAddGroup.mk (fZ z) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨i p y, ?_⟩
        change dD p (i p y) = i (p + 1) z.1
        rw [hi p y, hy])
  let gH : Cohom dD p →+ Cohom dΩ p :=
    QuotientAddGroup.lift (coboundarySubgroup dD p)
      ((QuotientAddGroup.mk' (coboundarySubgroup dΩ p)).comp gZ) (by
        rintro z ⟨y, hy⟩
        change QuotientAddGroup.mk (gZ z) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨R p y, ?_⟩
        change dΩ p (R p y) = R (p + 1) z.1
        rw [hR p y, hy])
  have hgf : ∀ c : Cohom dΩ p, gH (fH c) = c := by
    intro c
    refine QuotientAddGroup.induction_on c (fun z => ?_)
    change QuotientAddGroup.mk (gZ (fZ z)) = QuotientAddGroup.mk z
    rw [QuotientAddGroup.eq]
    refine ⟨AΩ p z.1, ?_⟩
    have h1 := hAΩ p z.1
    have hz0 : dΩ (p + 1) z.1 = 0 := z.2
    rw [hz0, map_zero, add_zero] at h1
    change dΩ p (AΩ p z.1) = -R (p + 1) (i (p + 1) z.1) + z.1
    rw [← h1, sub_eq_add_neg, add_comm]
  have hfg : ∀ c : Cohom dD p, fH (gH c) = c := by
    intro c
    refine QuotientAddGroup.induction_on c (fun z => ?_)
    change QuotientAddGroup.mk (fZ (gZ z)) = QuotientAddGroup.mk z
    rw [QuotientAddGroup.eq]
    refine ⟨AD p z.1, ?_⟩
    have h1 := hAD p z.1
    have hz0 : dD (p + 1) z.1 = 0 := z.2
    rw [hz0, map_zero, add_zero] at h1
    change dD p (AD p z.1) = -i (p + 1) (R (p + 1) z.1) + z.1
    rw [← h1, sub_eq_add_neg, add_comm]
  let e : Cohom dΩ p ≃+ Cohom dD p :=
    { toFun := fH
      invFun := gH
      left_inv := hgf
      right_inv := hfg
      map_add' := map_add fH }
  exact ⟨e, fun _ => rfl⟩
