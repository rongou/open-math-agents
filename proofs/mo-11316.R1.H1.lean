import OMAReductions.R_mo_11316_R1

/-!
Credit: @bigdegenenergy
-/

open AlgebraicGeometry CategoryTheory

private lemma locallyQuasiFinite_of_etale {X Y : Scheme} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.eq_affineLocally @LocallyQuasiFinite,
    affineLocally_iff_forall_isAffineOpen]
  intro U hU V hV e
  have hg : (f.appLE U V e).hom.Etale := Etale.etale_appLE f hU hV e
  algebraize [(f.appLE U V e).hom]
  have : Algebra.Etale _ _ := hg
  change @Algebra.QuasiFinite _ _ _ _ (f.appLE U V e).hom.toAlgebra
  infer_instance

theorem OMA.solution : OMA.R_mo_11316_R1.H1 := by
  intro X f he hp ⟨g⟩
  have hqf : LocallyQuasiFinite f := locallyQuasiFinite_of_etale f
  have hfin : IsFinite f := .of_isProper_of_locallyQuasiFinite f
  have haff : IsAffine X := isAffine_of_isAffineHom f
  let φ : CommRingCat.of ℤ ⟶ Γ(X, ⊤) := Spec.preimage (X.isoSpec.inv ≫ f)
  have hφ_eq : Spec.map φ = X.isoSpec.inv ≫ f := Spec.map_preimage _
  have hφ_et : Etale (Spec.map φ) := by
    rw [hφ_eq]; infer_instance
  have hφ_fin : IsFinite (Spec.map φ) := by
    rw [hφ_eq]; infer_instance
  have hφ_et' : φ.hom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp hφ_et
  have hφ_fin' : φ.hom.Finite :=
    (IsFinite.SpecMap_iff φ).mp hφ_fin
  have hφ_cast : φ.hom = algebraMap ℤ Γ(X, ⊤) := RingHom.ext_int _ _
  have h_unram_R : Algebra.FormallyUnramified ℤ Γ(X, ⊤) := by
    rw [← RingHom.formallyUnramified_algebraMap, ← hφ_cast]
    exact hφ_et'.formallyUnramified
  have h_fin_R : Module.Finite ℤ Γ(X, ⊤) := by
    rw [← RingHom.finite_algebraMap, ← hφ_cast]
    exact hφ_fin'
  let ψ : Γ(X, ⊤) ⟶ CommRingCat.of ℝ := Spec.preimage (g ≫ X.isoSpec.hom)
  let I : Ideal Γ(X, ⊤) := RingHom.ker ψ.hom
  let 𝒪 := Γ(X, ⊤) ⧸ I
  let q : Γ(X, ⊤) →ₐ[ℤ] 𝒪 :=
    { Ideal.Quotient.mk I with
      commutes' := fun n ↦ by simp }
  have h_unram_O : Algebra.FormallyUnramified ℤ 𝒪 :=
    Algebra.FormallyUnramified.of_surjective q Ideal.Quotient.mk_surjective
  have h_fin_O : Module.Finite ℤ 𝒪 :=
    Module.Finite.of_surjective q.toLinearMap Ideal.Quotient.mk_surjective
  have h_unram_O' : Algebra.Unramified ℤ 𝒪 := ⟨h_unram_O, inferInstance⟩
  have hinj_lift : Function.Injective (RingHom.kerLift ψ.hom) :=
    RingHom.kerLift_injective ψ.hom
  have hdom : IsDomain 𝒪 := hinj_lift.isDomain
  have hcz : CharZero 𝒪 := (RingHom.kerLift ψ.hom).charZero
  have hbij : Function.Bijective (algebraMap ℤ 𝒪) :=
    @bijective_algebraMap_int_of_finite_of_unramified 𝒪 _ h_fin_O h_unram_O' hdom _
  let e : ℤ ≃+* 𝒪 := RingEquiv.ofBijective (algebraMap ℤ 𝒪) hbij
  let η : Γ(X, ⊤) →+* ℚ :=
    (Int.castRingHom ℚ).comp (e.symm.toRingHom.comp (Ideal.Quotient.mk I))
  exact ⟨Spec.map (CommRingCat.ofHom η) ≫ X.isoSpec.inv⟩
