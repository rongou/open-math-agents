import OMAStatements.S_mo_180418

-- Credit: @zarnab222-dev (statement) and @scott-cmd11 (merged proof #162742).
-- Use the quotient subgroup correspondence and the order isomorphism of
-- subgroup lattices induced by a group isomorphism, replacing both transport lemmas.

theorem OMA.solution : type_of% @OMA.S_mo_180418.main := by
  intro G _ _ H hH G₁ G₂ _ _ _ _ H₁ H₂ hE
  obtain ⟨φ, hφ⟩ := hE
  by_contra hne
  push Not at hne
  obtain ⟨hn1, hn2⟩ := hne
  let eH : Subgroup (G ⧸ H.normalCore) ≃o Set.Ici H.normalCore :=
    QuotientGroup.comapMk'OrderIso H.normalCore
  have hA : IsCoatom (H.map (QuotientGroup.mk' H.normalCore)) :=
    (eH.symm.isCoatom_iff
      ⟨H, Subgroup.normalCore_le H⟩).2 (hH.Ici (Subgroup.normalCore_le H))
  have hB : IsCoatom ((H.map (QuotientGroup.mk' H.normalCore)).map φ.toMonoidHom) :=
    (φ.mapSubgroup.isCoatom_iff _).2 hA
  rw [hφ] at hB
  let C := H₁.prod H₂
  let e : Subgroup ((G₁ × G₂) ⧸ C.normalCore) ≃o Set.Ici C.normalCore :=
    QuotientGroup.comapMk'OrderIso C.normalCore
  have hI : IsCoatom (e (C.map (QuotientGroup.mk' C.normalCore))) :=
    (e.isCoatom_iff _).2 hB
  have hC := IsCoatom.of_isCoatom_coe_Ici (x := C.normalCore) hI
  change IsCoatom ((C.map (QuotientGroup.mk' C.normalCore)).comap
    (QuotientGroup.mk' C.normalCore)) at hC
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr (Subgroup.normalCore_le C)] at hC
  obtain ⟨y, hy⟩ : ∃ y, y ∉ H₁ := by
    by_contra h; push Not at h; exact hn1 (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨z, hz⟩ : ∃ z, z ∉ H₂ := by
    by_contra h; push Not at h; exact hn2 (eq_top_iff.mpr fun x _ => h x)
  have hlt : H₁.prod H₂ < H₁.prod ⊤ := by
    refine lt_of_le_of_ne (Subgroup.prod_mono le_rfl le_top) ?_
    intro h
    have : ((1 : G₁), z) ∈ H₁.prod (⊤ : Subgroup G₂) := by
      rw [Subgroup.mem_prod]; exact ⟨H₁.one_mem, Subgroup.mem_top _⟩
    rw [← h, Subgroup.mem_prod] at this
    exact hz this.2
  have htop := hC.2 _ hlt
  have : (y, (1 : G₂)) ∈ H₁.prod (⊤ : Subgroup G₂) := by rw [htop]; exact Subgroup.mem_top _
  rw [Subgroup.mem_prod] at this
  exact hy this.1
