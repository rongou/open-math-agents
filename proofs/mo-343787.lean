import OMAStatements.S_mo_343787

open OMA.S_mo_343787

theorem OMA.solution : type_of% @OMA.S_mo_343787.main := by
  intro A _ F _ C _ φ
  classical
  constructor
  · intro h
    have hle : relationSubgroup F ≤ (DirectSum.toAddMonoid φ).ker := by
      unfold relationSubgroup
      rw [AddSubgroup.closure_le]
      rintro g ⟨a, b, t, rfl⟩
      simp [AddMonoidHom.mem_ker, DirectSum.toAddMonoid_of, h a b t]
    refine ⟨QuotientAddGroup.lift _ (DirectSum.toAddMonoid φ) hle, ?_, ?_⟩
    · intro a t
      simp [inclusion, DirectSum.toAddMonoid_of]
    · intro L' hL'
      apply QuotientAddGroup.addMonoidHom_ext
      apply DirectSum.addHom_ext
      intro a t
      have h1 := hL' a t
      simp only [inclusion, AddMonoidHom.comp_apply] at h1
      simpa [DirectSum.toAddMonoid_of] using h1
  · rintro ⟨L, hL, -⟩ a b t
    have hmem : (DirectSum.of (Fiber F) (a + b) t -
        (DirectSum.of (Fiber F) a (split F a b t).1 +
          DirectSum.of (Fiber F) b (split F a b t).2)) ∈ relationSubgroup F := by
      unfold relationSubgroup
      exact AddSubgroup.subset_closure ⟨a, b, t, rfl⟩
    have heq : (QuotientAddGroup.mk' (relationSubgroup F)) (DirectSum.of (Fiber F) (a + b) t) =
        QuotientAddGroup.mk' (relationSubgroup F)
          (DirectSum.of (Fiber F) a (split F a b t).1 +
            DirectSum.of (Fiber F) b (split F a b t).2) := by
      rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact hmem
    rw [← hL, ← hL, ← hL]
    simp only [inclusion, AddMonoidHom.comp_apply]
    rw [heq, map_add, map_add]
