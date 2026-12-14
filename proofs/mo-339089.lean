import OMAStatements.S_mo_339089

-- Problem: Quotient of a seminormed space by zero-norm elements is a normed space (MathOverflow 339089)
-- Upstream: statements/mo-339089.lean (declaration OMA.S_mo_339089.main)
-- Credit: @yhay81

open OMA.S_mo_339089 in
theorem OMA.solution : type_of% @OMA.S_mo_339089.main := by
  intro E _ _
  have hmk_eq : ∀ x y : E, SeparationQuotient.mk x = SeparationQuotient.mk y ↔ ‖x - y‖ = 0 := by
    intro x y
    rw [← sub_eq_zero, ← SeparationQuotient.mk_sub, ← norm_eq_zero, SeparationQuotient.norm_mk]
  refine ⟨fun x => SeparationQuotient.norm_mk x, fun q => norm_eq_zero, hmk_eq, ?_, ?_⟩
  · exact isClosed_eq continuous_norm continuous_const
  · intro F _ _ f C hC hf
    have hwd : ∀ x y : E, SeparationQuotient.mk x = SeparationQuotient.mk y → f x = f y := by
      intro x y hxy
      have h0 : ‖x - y‖ = 0 := (hmk_eq x y).1 hxy
      have hsub : ‖f (x - y)‖ ≤ 0 := by
        simpa [h0] using hf (x - y)
      have hfn : ‖f (x - y)‖ = 0 := le_antisymm hsub (norm_nonneg _)
      rw [map_sub, norm_eq_zero, sub_eq_zero] at hfn
      exact hfn
    let gFun : SeparationQuotient E → F :=
      SeparationQuotient.lift f fun x y hxy => hwd x y (SeparationQuotient.mk_eq_mk.2 hxy)
    have hgmk : ∀ x : E, gFun (SeparationQuotient.mk x) = f x := fun x =>
      SeparationQuotient.lift_mk _ x
    let g : SeparationQuotient E →ₗ[ℝ] F :=
      { toFun := gFun
        map_add' := fun q₁ q₂ => by
          obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q₁
          obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q₂
          rw [← SeparationQuotient.mk_add, hgmk, hgmk, hgmk, map_add]
        map_smul' := fun c q => by
          obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
          rw [← SeparationQuotient.mk_smul, hgmk, hgmk, map_smul, RingHom.id_apply] }
    refine ⟨g, ⟨hgmk, fun q => ?_⟩, ?_⟩
    · obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
      rw [SeparationQuotient.norm_mk]
      exact hf x
    · rintro g' ⟨hg'mk, _⟩
      ext q
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
      rw [hg'mk x]
      exact (hgmk x).symm
