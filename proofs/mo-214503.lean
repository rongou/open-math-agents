import OMAStatements.S_mo_214503

open AlgebraicGeometry CategoryTheory Set OMA.S_mo_214503

private lemma generic_dense : DenseRange (generic : Spec (CommRingCat.of ℚ) → base) := by
  change DenseRange (PrimeSpectrum.comap (Int.castRingHom ℚ))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot _).mp Int.cast_injective]
  exact bot_le

private lemma generic_cancel {f g : base ⟶ line}
    (h : generic ≫ f = generic ≫ g) : f = g := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective f
  obtain ⟨b, rfl⟩ := Spec.map_surjective g
  rw [generic, ← Spec.map_comp, ← Spec.map_comp] at h
  have hab := Spec.map_injective h
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  have hx : ((a x : ℤ) : ℚ) = (b x : ℚ) :=
    congrArg (fun t : CommRingCat.of (Polynomial ℤ) ⟶ CommRingCat.of ℚ => t x) hab
  exact_mod_cast hx

theorem OMA.solution : type_of% @OMA.S_mo_214503.main := by
  intro X p j₀ j₁ h₀ h₁ hj hcover hdisj
  refine ⟨origin ≫ j₀, ⟨?_, rfl⟩, ?_⟩
  · rw [Category.assoc, hj, origin, lineProjection, ← Spec.map_comp, Spec.map_eq_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact Polynomial.eval_C
  · intro s hs
    have havoid (x : base) : s x ∉ range j₁ := by
      intro hx
      let U : Set base := (s : base → X) ⁻¹' range j₁
      have hU : IsOpen U := (IsOpenImmersion.isOpen_range j₁).preimage s.continuous
      obtain ⟨z, hz⟩ := generic_dense.exists_mem_open hU ⟨x, hx⟩
      have hz₀ : (generic ≫ origin ≫ j₀) z ∈ range (generic ≫ origin ≫ j₀) := ⟨z, rfl⟩
      have hz₁ : (generic ≫ origin ≫ j₀) z ∈ range j₁ := by
        rw [← hs.2, Scheme.Hom.comp_apply]
        exact hz
      exact Set.disjoint_left.mp hdisj hz₀ hz₁
    have hrange : range s ⊆ range j₀ := by
      rintro _ ⟨x, rfl⟩
      have hx : s x ∈ range j₀ ∪ range j₁ := hcover ▸ mem_univ _
      exact hx.resolve_right (havoid x)
    let f := IsOpenImmersion.lift j₀ s hrange
    have hf : f ≫ j₀ = s := IsOpenImmersion.lift_fac j₀ s hrange
    have heq : generic ≫ f = generic ≫ origin := by
      apply (cancel_mono j₀).mp
      simpa only [Category.assoc, hf] using hs.2
    rw [← hf, generic_cancel heq]
