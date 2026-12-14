import OMAStatements.S_mo_37765

theorem OMA.solution : type_of% @OMA.S_mo_37765.main := by
  intro X₁ X₂ G₁ G₂ _ _ _ _ _ _ _ _ _ _ ρ f hf_emb hf_eq hf_orb
  let s₁ := MulAction.orbitRel G₁ X₁
  let s₂ := MulAction.orbitRel G₂ X₂
  let fbar : Quotient s₁ → Quotient s₂ :=
    Quotient.lift (fun x => Quotient.mk s₂ (f x)) (by
      intro a b hab
      apply Quotient.sound
      rcases hab with ⟨g, rfl⟩
      exact ⟨ρ g, (hf_eq g b).symm⟩)
  refine ⟨fbar, fun x => rfl, ?_⟩
  have hfbar_cont : Continuous fbar := by
    apply Continuous.quotient_lift
    exact continuous_quot_mk.comp hf_emb.continuous
  have hfbar_inj : Function.Injective fbar := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y h => ?_) hq
    apply Quotient.sound
    have hrel : s₂.r (f x) (f y) := Quotient.exact h
    rcases hrel with ⟨g₂, hg₂⟩
    exact hf_orb y x ⟨g₂, hg₂⟩
  have hfbar_closed : IsClosedMap fbar := by
    intro C hC
    rw [← isOpen_compl_iff]
    change IsOpen ((Quotient.mk s₂) ⁻¹' (fbar '' C)ᶜ)
    rw [Set.preimage_compl, isOpen_compl_iff]
    have hpre : (Quotient.mk s₂) ⁻¹' (fbar '' C) =
        Prod.snd '' ((fun p : G₂ × X₂ => (p.1, p.1 • p.2)) ''
          (Set.univ ×ˢ (f '' ((Quotient.mk s₁) ⁻¹' C)))) := by
      ext y
      constructor
      · intro hy
        rcases hy with ⟨q, hqC, hfq⟩
        refine Quotient.inductionOn q (fun x hxC hfx => ?_) hqC hfq
        have hrel : s₂.r (f x) y := Quotient.exact hfx
        rcases hrel with ⟨g₂, hg₂⟩
        refine ⟨(g₂⁻¹, y), ⟨(g₂⁻¹, f x), ⟨trivial, ⟨x, hxC, rfl⟩⟩, ?_⟩, rfl⟩
        exact Prod.ext rfl (inv_smul_eq_iff.mpr hg₂.symm)
      · rintro ⟨⟨g₂, y'⟩, ⟨⟨g, z⟩, ⟨_, ⟨x, hxC, rfl⟩⟩, hpair⟩, rfl⟩
        cases hpair
        refine ⟨Quotient.mk s₁ x, hxC, ?_⟩
        apply Quotient.sound
        exact ⟨g⁻¹, inv_smul_smul g (f x)⟩
    rw [hpre]
    have h1 : IsClosed (f '' ((Quotient.mk s₁) ⁻¹' C)) :=
      hf_emb.isClosedMap _ (hC.preimage continuous_quot_mk)
    have h2 : IsClosed ((Set.univ : Set G₂) ×ˢ (f '' ((Quotient.mk s₁) ⁻¹' C))) :=
      isClosed_univ.prod h1
    let φ : G₂ × X₂ ≃ₜ G₂ × X₂ :=
      { toFun := fun p => (p.1, p.1 • p.2)
        invFun := fun p => (p.1, p.1⁻¹ • p.2)
        left_inv := fun ⟨g, x⟩ => Prod.ext rfl (inv_smul_smul g x)
        right_inv := fun ⟨g, x⟩ => Prod.ext rfl (smul_inv_smul g x)
        continuous_toFun := continuous_fst.prodMk (continuous_fst.smul continuous_snd)
        continuous_invFun := continuous_fst.prodMk (continuous_fst.inv.smul continuous_snd) }
    have h3 : IsClosed (φ '' ((Set.univ : Set G₂) ×ˢ (f '' ((Quotient.mk s₁) ⁻¹' C)))) :=
      φ.isClosedMap _ h2
    exact isClosedMap_snd_of_compactSpace _ h3
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    hfbar_cont hfbar_inj hfbar_closed
