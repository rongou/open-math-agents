import OMAStatements.S_mo_347137

-- Crux. For every commutative local domain R of Krull dimension one, every
-- nonzero R-module M, and every t in the maximal ideal of R, if multiplication
-- by t on M is surjective, then no length-one list of elements of the maximal
-- ideal of R is regular on M.

open OMA.S_mo_347137 AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingTheory.Sequence
open scoped Pointwise nonZeroDivisors

universe u

private theorem fullRingCongr {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S)
    (h : HasFullRegularSequence R R) : HasFullRegularSequence S S := by
  letI := RingHomInvPair.of_ringEquiv e
  letI := RingHomInvPair.symm (e : R →+* S) (e.symm : S →+* R)
  obtain ⟨rs, hm, hr, hlen⟩ := h
  refine ⟨rs.map e, ?_, (e.toSemilinearEquiv.isRegular_congr' rs).mp hr, ?_⟩
  · intro r h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    change ¬ IsUnit (e q)
    exact fun hu => hm q hq (by simpa using hu.map e.symm)
  · simpa [← e.ringKrullDim] using hlen

private theorem noFull_of_surj {R M : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Nontrivial M] (hDim : ringKrullDim R = 1)
    (t : R) (ht : t ∈ IsLocalRing.maximalIdeal R)
    (hs : Function.Surjective (fun m : M => t • m)) : ¬ HasFullRegularSequence R M := by
  rintro ⟨rs, _, hr, hlen⟩
  cases rs with
  | nil => simpa [hDim] using hlen
  | cons r rs =>
    have hreg := (isRegular_cons_iff M r rs).mp hr
    have hne : r ≠ 0 := by
      rintro rfl
      obtain ⟨m, hm⟩ := exists_ne (0 : M)
      apply hm
      exact hreg.1 (by simp)
    have hrad := (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp hDim).2 r hne ht
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hn
    have hp (n : ℕ) : Function.Surjective (fun m : M => t ^ n • m) := by
      induction n with
      | zero =>
        intro m
        exact ⟨m, by simp⟩
      | succ n ih => simpa [pow_succ, mul_smul, Function.comp_def] using ih.comp hs
    apply hr.top_ne_smul
    symm
    apply top_unique
    intro m _
    obtain ⟨q, hq⟩ := hp n m
    change t ^ n • q = m at hq
    rw [← hq, ha, mul_smul, Ideal.ofList_cons, Submodule.sup_smul]
    apply Submodule.mem_sup_left
    rw [Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (by trivial)

private theorem fullDimOne (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R]
    (hd : ringKrullDim R ≤ 1) : HasFullRegularSequence R R := by
  by_cases h0 : ringKrullDim R = 0
  · exact ⟨[], by simp, IsRegular.nil R R, by simpa using h0.symm⟩
  have h1 : ringKrullDim R = 1 := by
    refine hd.antisymm (le_of_not_gt fun h => h0 ?_)
    exact le_antisymm (ENat.WithBot.lt_add_one_iff.mp (by simpa using h)) ringKrullDim_nonneg_of_nontrivial
  have hm : IsLocalRing.maximalIdeal R ≠ ⊥ := fun h =>
    ((ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp h1).1)
      (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
  obtain ⟨a, ham, ha⟩ := (IsLocalRing.maximalIdeal R).ne_bot_iff.mp hm
  refine ⟨[a], by simpa using ham, ?_, by simpa using h1.symm⟩
  exact IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R
    (by simpa using ham) (by simpa using IsSMulRegular.of_ne_zero (M := R) ha)

set_option maxHeartbeats 800000 in
private theorem fullDimTwo (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] (hd : ringKrullDim R ≤ 2) :
    HasFullRegularSequence R R := by
  by_cases h1 : ringKrullDim R ≤ 1
  · exact fullDimOne R h1
  have hm : IsLocalRing.maximalIdeal R ≠ ⊥ := fun h => h1 <| by
    rw [ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)]
    exact zero_le_one
  obtain ⟨a, ham, ha⟩ := (Ideal.IsPrime.exists_mem_prime_of_ne_bot inferInstance hm)
  let I : Ideal R := a • (⊤ : Ideal R)
  have he : I = Ideal.span {a} := by simp [I, ← Submodule.ideal_span_singleton_smul]
  haveI : I.IsPrime := he ▸ (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  haveI : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _
    Ideal.Quotient.mk_surjective
  have har : IsSMulRegular R a := IsSMulRegular.of_ne_zero ha.ne_zero
  have heq : ringKrullDim (R ⧸ I) + 1 = ringKrullDim R :=
    ringKrullDim_quotSMulTop_succ_eq_ringKrullDim har ham
  have hd' : ringKrullDim (R ⧸ I) ≤ 1 := by
    apply (ENat.WithBot.lt_add_one_iff (m := 1)).mp
    by_contra! hn
    have h := add_le_add_right hn (1 : WithBot ℕ∞)
    rw [add_comm 1 (ringKrullDim (R ⧸ I)), heq] at h
    exact (not_le_of_gt (by decide : (1 : WithBot ℕ∞) + 1 + 1 > 2)) (h.trans hd)
  obtain ⟨qs, hqs, hreg, hlen⟩ := fullDimOne (R ⧸ I) hd'
  obtain ⟨rs, rfl⟩ := List.map_surjective_iff.mpr
    (Ideal.Quotient.mk_surjective (I := I)) qs
  have hrs : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R := by
    intro r hr
    have h := hqs _ (List.mem_map_of_mem hr)
    exact (IsLocalRing.maximalIdeal_comap (Ideal.Quotient.mk I)) ▸ h
  have hmem : ∀ r ∈ a :: rs, r ∈ IsLocalRing.maximalIdeal R := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ham
    · exact hrs r hr
  refine ⟨a :: rs, hmem, ?_, ?_⟩
  · apply IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R hmem
    exact IsWeaklyRegular.cons har <| (isWeaklyRegular_map_algebraMap_iff (R ⧸ I) (QuotSMulTop a R) rs).mp
      hreg.toIsWeaklyRegular
  · simpa [List.length_cons, Nat.cast_add, ← heq] using
      congrArg (fun d : WithBot ℕ∞ => d + 1) hlen

private abbrev D : Type u := PowerSeries (ULift.{u} ℚ)
private abbrev A : Type u := Polynomial D.{u}
private noncomputable def f : A.{u} := Polynomial.C PowerSeries.X * Polynomial.X - 1

private theorem f_ne_zero : f.{u} ≠ 0 := by
  intro h
  have hh := congrArg (fun p : A => p.coeff 0) h
  simpa [f, Polynomial.coeff_mul_X] using hh

private theorem f_maximal : (Ideal.span ({f} : Set A.{u})).IsMaximal := by
  let B := AdjoinRoot f
  letI : IsLocalization.Away (PowerSeries.X : D) B := IsLocalization.adjoin_inv _
  letI : IsFractionRing D B := IsLocalization.of_le (Submonoid.powers (PowerSeries.X : D))
    _ (powers_le_nonZeroDivisors_of_noZeroDivisors PowerSeries.X_ne_zero) (by
      intro r hr
      have hr' : r ≠ 0 := by simpa using hr
      obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hr' PowerSeries.X_irreducible
      exact (hn.map (algebraMap D B)).isUnit_iff.mpr (by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit (S := B) _).pow n))
  letI : Field B := IsFractionRing.toField D
  exact Ideal.Quotient.maximal_of_isField _ (Field.toIsField B)

private theorem dim_A : ringKrullDim A.{u} = 2 := by
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, IsDiscreteValuationRing.ringKrullDim_eq_one]
  rfl

private theorem cmSpec : IsCohenMacaulayScheme (Spec (.of A.{u})) := by
  intro p
  let e := (Spec.stalkIso (.of A) p).commRingCatIsoToRingEquiv
  let q : PrimeSpectrum A.{u} := p
  let S := Localization.AtPrime q.asIdeal
  haveI : UniqueFactorizationMonoid S := UniqueFactorizationMonoid.of_isLocalization q.asIdeal.primeCompl S
  have hdim : ringKrullDim S ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal S, ← dim_A]
    exact Ideal.height_le_ringKrullDim_of_isPrime
  exact fullRingCongr e.symm (fullDimTwo S hdim)

private theorem sheafFinitePresentationOfGlobal {C : Type u} [CategoryTheory.Category.{u} C]
    [HasBinaryProducts C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ V, HasSheafify (J.over V) AddCommGrpCat.{u}]
    [∀ V, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M : SheafOfModules.{u} R} (P : M.Presentation) (hP : P.IsFinite) :
    M.IsFinitePresentation := by
  have hfinite (V : C) :
      (P.map (SheafOfModules.pushforward (𝟙 (R.over V))) (by rfl)).IsFinite := by
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · exact (P.map_generators_I (SheafOfModules.pushforward (𝟙 (R.over V)))
        (by rfl)).symm ▸ hP.isFiniteType_generators.finite
    · exact (P.map_relations_I (SheafOfModules.pushforward (𝟙 (R.over V)))
        (by rfl)).symm ▸ hP.isFiniteType_relations.finite
  apply SheafOfModules.IsFinitePresentation.mk
  refine ⟨P.quasicoherentData, ?_⟩
  constructor
  intro i
  exact hfinite i

set_option maxHeartbeats 700000 in
private theorem finitePresentationUnit (Y : Scheme.{u}) :
    (SheafOfModules.unit Y.ringCatSheaf).IsFinitePresentation := by
  let O := SheafOfModules.unit Y.ringCatSheaf
  let g : SheafOfModules.free (R := Y.ringCatSheaf) PUnit.{u+1} ≅ O :=
    coproductUniqueIso (fun _ : PUnit.{u+1} => O)
  let f : SheafOfModules.free (R := Y.ringCatSheaf) PEmpty.{u+1} ⟶
      SheafOfModules.free (R := Y.ringCatSheaf) PUnit.{u+1} := 0
  have hfg : f ≫ g.hom = 0 := by simp [f]
  let hg : IsColimit (CokernelCofork.ofπ g.hom hfg) :=
    Cofork.IsColimit.mk _ (fun s => g.inv ≫ s.π)
      (by intro s; simp) (by intro s m hm; simpa using congrArg (g.inv ≫ ·) hm)
  let P := SheafOfModules.presentationOfIsCokernelFree f g.hom hfg hg
  apply sheafFinitePresentationOfGlobal P
  exact ⟨⟨inferInstanceAs (Finite PUnit.{u+1})⟩, ⟨inferInstanceAs (Finite PEmpty.{u+1})⟩⟩

set_option maxHeartbeats 700000 in
private theorem unitMCM {Y : Scheme.{u}} (hcm : IsCohenMacaulayScheme Y) :
    IsMaximalCohenMacaulaySheaf (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) := by
  refine ⟨finitePresentationUnit Y, ?_⟩
  intro V hV p
  right
  have hp : hV.fromSpec p ∈ V := (hV.isoSpec.inv p).property
  let R := Γ(Y, V)
  let T := Y.presheaf.stalk (hV.fromSpec p)
  letI : Algebra R T := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨_, hp⟩
  letI : IsLocalization.AtPrime T p.asIdeal := hV.isLocalization_stalk' p hp
  let L := Localization.AtPrime p.asIdeal
  let e := (IsLocalization.algEquiv p.asIdeal.primeCompl L T).toRingEquiv
  obtain ⟨rs, hm, hr, hlen⟩ := fullRingCongr e.symm (hcm (hV.fromSpec p))
  let l : R →ₗ[R] L := Algebra.linearMap R L
  letI : IsLocalizedModule p.asIdeal.primeCompl l :=
    (isLocalizedModule_iff_isLocalization' p.asIdeal.primeCompl L).mpr inferInstance
  let e' := (IsLocalizedModule.iso p.asIdeal.primeCompl l).extendScalarsOfIsLocalization
    p.asIdeal.primeCompl L
  exact ⟨rs, hm, (e'.symm.isRegular_congr rs).mp hr, hlen⟩

private theorem cmOpen {Y : Scheme.{u}} (U : Y.Opens) (h : IsCohenMacaulayScheme Y) :
    IsCohenMacaulayScheme U.toScheme := by
  intro p
  exact fullRingCongr (U.stalkIso p).commRingCatIsoToRingEquiv.symm (h p.1)

private theorem sectionLocalization {X : Scheme.{u}} [IsAffine X] (s : Γ(X, ⊤)) :
    let U := X.basicOpen s
    letI := (U.ι.app ⊤).hom.toAlgebra
    IsLocalization.Away s Γ(U.toScheme, U.ι ⁻¹ᵁ ⊤) := by
  dsimp only
  let U := X.basicOpen s
  let W := U.ι ''ᵁ (U.ι ⁻¹ᵁ ⊤)
  letI : Algebra Γ(X, ⊤) Γ(X, W) := (U.ι.app ⊤).hom.toAlgebra
  have hW : W = U := by simp [W, Scheme.Hom.image_preimage_eq_opensRange_inf]
  let e := (X.presheaf.mapIso (eqToIso hW.symm).op).commRingCatIsoToRingEquiv
  apply (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers s) e).mpr
  convert (isLocalization_away_of_isAffine s) using 1
  apply Algebra.algebra_ext
  intro r
  change (((U.ι.app ⊤) ≫ (X.presheaf.mapIso (eqToIso hW.symm).op).hom).hom r) = _
  rw [Scheme.Opens.ι_app]
  change ((X.presheaf.map _ ≫ X.presheaf.map _).hom r) = _
  rw [← Functor.map_comp]
  rfl

set_option maxHeartbeats 700000 in
private theorem pushUnitNotMCM {X : Scheme.{u}} [IsAffine X]
    [IsDomain Γ(X, ⊤)] [IsNoetherianRing Γ(X, ⊤)] (s : Γ(X, ⊤)) (hs : s ≠ 0)
    (P : PrimeSpectrum Γ(X, ⊤)) (hP : P.asIdeal = Ideal.span {s}) :
    ¬ IsMaximalCohenMacaulaySheaf ((Scheme.Modules.pushforward (X.basicOpen s).ι).obj
      (SheafOfModules.unit (X.basicOpen s).toScheme.ringCatSheaf)) := by
  intro h
  let R := Γ(X, ⊤)
  let U := X.basicOpen s
  let B := Γ(U.toScheme, U.ι ⁻¹ᵁ ⊤)
  letI : Algebra R B := (U.ι.app ⊤).hom.toAlgebra
  letI : IsLocalization.Away s B := sectionLocalization s
  let L := Localization.AtPrime P.asIdeal
  let M := LocalizedModule.AtPrime P.asIdeal B
  have hinj : Function.Injective (algebraMap R B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  have hnontrivial : Nontrivial M := by
    refine ⟨⟨LocalizedModule.mk (1 : B) (1 : P.asIdeal.primeCompl), 0, ?_⟩⟩
    intro heq
    rw [← LocalizedModule.zero_mk (1 : P.asIdeal.primeCompl)] at heq
    obtain ⟨d, hd⟩ := LocalizedModule.mk_eq.mp heq
    have hdz : algebraMap R B (d : R) = 0 := by
      simpa only [Submonoid.smul_def, OneMemClass.coe_one, one_smul, smul_zero,
        Algebra.smul_def, mul_one, mul_zero] using hd
    exact d.property (hinj (hdz.trans (map_zero (algebraMap R B)).symm) ▸ P.asIdeal.zero_mem)
  letI : Nontrivial M := hnontrivial
  have hsurj : Function.Surjective (fun m : M => algebraMap R L s • m) := by
    obtain ⟨b, hb⟩ := (IsLocalization.Away.algebraMap_isUnit (S := B) s).exists_right_inv
    intro m
    induction m using LocalizedModule.induction_on with
    | h a d =>
      change B at a
      refine ⟨LocalizedModule.mk (b * a) d, ?_⟩
      change algebraMap R L s • _ = _
      rw [IsScalarTower.algebraMap_smul, LocalizedModule.smul'_mk]
      congr 1
      change algebraMap R B s * (b * a) = a
      rw [← mul_assoc, hb, one_mul]
  have hsmem : s ∈ P.asIdeal := hP.symm ▸ Ideal.subset_span (Set.mem_singleton s)
  have hsmax : algebraMap R L s ∈ IsLocalRing.maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hsmem
  have hs' : s ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_ne_zero.mpr hs
  have hnu : ¬ IsUnit s := fun hu =>
    P.isPrime.ne_top (hP.trans (Ideal.span_singleton_eq_top.mpr hu))
  have hdim : ringKrullDim L = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal L, hP,
      Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hs' hnu]
    rfl
  have hlocal : Subsingleton M ∨ HasFullRegularSequence L M := h.2 ⊤ (isAffineOpen_top X) P
  rcases hlocal with hsub | hreg
  · exact not_nontrivial_iff_subsingleton.mpr hsub hnontrivial
  · exact noFull_of_surj hdim _ hsmax hsurj hreg

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347137.main) := by
  intro H
  let X : Scheme := Spec (.of A)
  let x : PrimeSpectrum A := ⟨Ideal.span {f}, f_maximal.isPrime⟩
  have hx : IsClosed ({x} : Set X) := (x.isClosed_singleton_iff_isMaximal).mpr f_maximal
  have hdim : 2 ≤ topologicalKrullDim X := by
    change 2 ≤ topologicalKrullDim (PrimeSpectrum A)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, dim_A]
  let e := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  let s : Γ(X, ⊤) := e.symm f
  have hs : s ≠ 0 := by
    intro h
    have h' : e.symm f = 0 := h
    exact f_ne_zero (e.symm.injective (h'.trans (map_zero e.symm).symm))
  haveI : IsDomain Γ(X, ⊤) := e.toMulEquiv.isDomain A
  haveI : IsNoetherianRing Γ(X, ⊤) := isNoetherianRing_of_ringEquiv A e.symm
  have hm : (Ideal.span ({s} : Set Γ(X, ⊤))).IsMaximal := by
    have h := (Ideal.isMaximal_map_iff_of_bijective e.symm.toRingHom e.symm.bijective).mpr f_maximal
    simpa [Ideal.map_span, s] using h
  let P : PrimeSpectrum Γ(X, ⊤) := ⟨Ideal.span {s}, hm.isPrime⟩
  have hU : puncturedOpen X x hx = X.basicOpen s := by
    have he : (Scheme.ΓSpecIso (.of A)).hom s = f := e.apply_symm_apply f
    rw [basicOpen_eq_of_affine', he]
    ext y
    change y ≠ x ↔ f ∉ y.asIdeal
    constructor
    · intro hne hf
      apply hne
      apply PrimeSpectrum.ext
      exact (f_maximal.eq_of_le y.isPrime.ne_top
        ((Ideal.span_singleton_le_iff_mem y.asIdeal).mpr hf)).symm
    · rintro hf rfl
      exact hf (Ideal.subset_span (Set.mem_singleton f))
  have hp := H X cmSpec hdim x hx _ (unitMCM (cmOpen (puncturedOpen X x hx) cmSpec))
  rw [hU] at hp
  exact pushUnitNotMCM s hs P rfl hp
