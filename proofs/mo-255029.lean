import OMAStatements.S_mo_255029

open OMA.S_mo_255029
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_255029.main := by
  intro D instCategory instZero A B e f
  letI := e.mono_i
  letI := f.mono_i
  letI := e.epi_p
  letI := f.epi_p
  have key : EndpointOrbit e f ↔ ∃ h : e.V ≅ f.V,
      e.i ≫ h.hom ≫ f.p = 0 ∧ f.i ≫ h.inv ≫ e.p = 0 := by
    constructor
    · rintro ⟨a, b, h, hi, hp⟩
      refine ⟨h, ?_, ?_⟩
      · rw [← Category.assoc, hi, Category.assoc, f.zero, comp_zero]
      · have hp' : h.inv ≫ e.p = f.p ≫ b.inv := by
          apply (cancel_mono b.hom).1
          rw [Category.assoc, ← hp, ← Category.assoc, h.inv_hom_id,
            Category.id_comp, Category.assoc, b.inv_hom_id, Category.comp_id]
        rw [hp', ← Category.assoc, f.zero, zero_comp]
    · rintro ⟨h, h₁, h₂⟩
      obtain ⟨a, ha⟩ := f.lift (e.i ≫ h.hom) (by
        simpa only [Category.assoc] using h₁)
      obtain ⟨a', ha'⟩ := e.lift (f.i ≫ h.inv) (by
        simpa only [Category.assoc] using h₂)
      obtain ⟨b, hb⟩ := e.desc (h.hom ≫ f.p) (by
        simpa only [Category.assoc] using h₁)
      obtain ⟨b', hb'⟩ := f.desc (h.inv ≫ e.p) (by
        simpa only [Category.assoc] using h₂)
      refine ⟨
        { hom := a
          inv := a'
          hom_inv_id := by
            apply (cancel_mono e.i).1
            rw [Category.assoc, ha', ← Category.assoc, ha, Category.assoc,
              h.hom_inv_id, Category.comp_id, Category.id_comp]
          inv_hom_id := by
            apply (cancel_mono f.i).1
            rw [Category.assoc, ha, ← Category.assoc, ha', Category.assoc,
              h.inv_hom_id, Category.comp_id, Category.id_comp] },
        { hom := b
          inv := b'
          hom_inv_id := by
            apply (cancel_epi e.p).1
            rw [← Category.assoc, hb, Category.assoc, hb', ← Category.assoc,
              h.hom_inv_id, Category.id_comp, Category.comp_id]
          inv_hom_id := by
            apply (cancel_epi f.p).1
            rw [← Category.assoc, hb', Category.assoc, hb, ← Category.assoc,
              h.inv_hom_id, Category.id_comp, Category.comp_id] },
        h, ha.symm, hb.symm⟩
  refine ⟨key, ?_⟩
  intro hAB
  constructor
  · rintro ⟨h⟩
    exact key.mpr ⟨h, hAB _, hAB _⟩
  · rintro ⟨_, _, h, _, _⟩
    exact ⟨h⟩
