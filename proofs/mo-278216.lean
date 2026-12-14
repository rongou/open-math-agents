import OMAStatements.S_mo_278216

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_278216.main := by
  intro A B _ _ _ _ hmax M N _ _ _ _ f g hfg
  have hff : Module.FaithfullyFlat A B := by
    rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
    refine ⟨inferInstance, fun m hm => ?_⟩
    rcases Ideal.exists_le_maximal m hm with ⟨M₀, hM₀, hmM₀⟩
    rcases hmax M₀ hM₀ with ⟨p, hp, hpM₀⟩
    intro htop
    have hle : m • (⊤ : Submodule A B) ≤ p.restrictScalars A := by
      rw [Submodule.smul_le]
      intro a ha b _
      change a • b ∈ p
      rw [Algebra.smul_def]
      have haM : a ∈ M₀ := hmM₀ ha
      rw [← hpM₀] at haM
      exact p.mul_mem_right b haM
    rw [htop] at hle
    have h1 : (1 : B) ∈ p := hle trivial
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one)
  ext x
  have hsub : LinearMap.lTensor B (f - g) = 0 := by
    refine TensorProduct.ext' (fun b m => ?_)
    have h1 := LinearMap.congr_fun hfg (b ⊗ₜ[A] m)
    simp only [LinearMap.lTensor_tmul] at h1
    simp [LinearMap.lTensor_tmul, TensorProduct.tmul_sub, h1]
  have hzero : (f - g) x = 0 := by
    by_contra hne
    have hsub_ne : Submodule.span A {(f - g) x} ≠ ⊥ := by
      intro hbot
      have hmem : (f - g) x ∈ (⊥ : Submodule A N) := by
        rw [← hbot]
        exact Submodule.subset_span (Set.mem_singleton _)
      exact hne (by simpa using hmem)
    have hnt : Nontrivial (Submodule.span A {(f - g) x}) :=
      Submodule.nontrivial_iff_ne_bot.mpr hsub_ne
    have hntB : Nontrivial (B ⊗[A] Submodule.span A {(f - g) x}) :=
      Module.FaithfullyFlat.lTensor_nontrivial A B (Submodule.span A {(f - g) x})
    have hinj : Function.Injective
        (LinearMap.lTensor B (Submodule.span A {(f - g) x}).subtype) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    have hmap_zero : ∀ z : B ⊗[A] Submodule.span A {(f - g) x},
        LinearMap.lTensor B (Submodule.span A {(f - g) x}).subtype z = 0 := by
      intro z
      refine TensorProduct.induction_on z ?_ ?_ ?_
      · simp
      · intro b ⟨y, hy⟩
        rw [Submodule.mem_span_singleton] at hy
        rcases hy with ⟨a, rfl⟩
        have h1 := LinearMap.congr_fun hsub (b ⊗ₜ[A] (a • x))
        simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype, LinearMap.zero_apply,
          map_smul] at h1 ⊢
        exact h1
      · intro z₁ z₂ hz₁ hz₂
        rw [map_add, hz₁, hz₂, add_zero]
    rcases exists_pair_ne (B ⊗[A] Submodule.span A {(f - g) x}) with ⟨z₁, z₂, hne12⟩
    exact hne12 (hinj (by rw [hmap_zero z₁, hmap_zero z₂]))
  exact sub_eq_zero.mp hzero
