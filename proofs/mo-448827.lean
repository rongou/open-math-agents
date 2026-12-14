import OMAStatements.S_mo_448827

/-
Crux. The projective nodal cubic xy z = (x + y)^3 has the following data.
    ∃ (X : ComplexScheme) (act : ModObj Gm X) (q r : AffineLine ⟶ X)
      (zero : 𝟙_ ComplexScheme ⟶ AffineLine) (a b : 𝟙_ ComplexScheme ⟶ X),
      OMA.S_mo_448827.Projective X ∧ IsReduced X.left ∧ Function.Surjective q.left ∧
      IsEquivariant act (μ[AffineLine] ≫ q) ∧ zero ≫ r = a ∧ a ≠ b ∧
      (lift (𝟙 Gm) (toUnit Gm ≫ a) ≫ act.smul = toUnit Gm ≫ a) ∧
      (lift (𝟙 Gm) (unitsInLine ≫ r) ≫ act.smul = toUnit Gm ≫ b)
The forward and reverse normalization charts are [t:t²:(1+t)^3]
and [t²:t:(1+t)^3]. The action scales the normalization parameter.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory OMA.S_mo_448827
open scoped MonObj

private theorem range_in_component {I : Type} (Y : I → ComplexScheme) {T : ComplexScheme}
    [ConnectedSpace T.left] (g : T ⟶ ∐ Y) :
    ∃ j, Set.range g.left ⊆ Set.range (Sigma.ι Y j).left := by
  let Z : I → Scheme := fun j ↦ (Y j).left
  let e := sigmaComparison (Over.forget Base) Y
  let w : (Σ j, (Y j).left) ≃ₜ (∐ Y).left :=
    (AlgebraicGeometry.sigmaMk Z).trans e.homeomorph
  have hw (j : I) (x : (Y j).left) : w ⟨j, x⟩ = (Sigma.ι Y j).left x := by
    change e (AlgebraicGeometry.sigmaMk Z ⟨j, x⟩) = _
    rw [AlgebraicGeometry.sigmaMk_mk Z j x]
    change ((Sigma.ι Z j) ≫ e) x = _
    exact congrArg (fun a : (Y j).left ⟶ (∐ Y).left ↦ a x)
      (ι_comp_sigmaComparison (Over.forget Base) Y j)
  letI : TopologicalSpace I := ⊥
  letI : DiscreteTopology I := ⟨rfl⟩
  let k : T.left → I := fun x ↦ (w.symm (g.left x)).1
  have hk : Continuous k :=
    continuous_def.2 fun U _ ↦
      ((isOpen_sigma_fst_preimage U).preimage w.symm.continuous).preimage g.left.continuous
  let x₀ : T.left := Classical.choice inferInstance
  refine ⟨k x₀, ?_⟩
  rintro _ ⟨x, rfl⟩
  generalize h : w.symm (g.left x) = p
  obtain ⟨j, y⟩ := p
  have hidx : j = k x₀ := by simpa [k, h] using PreconnectedSpace.constant inferInstance hk (x := x) (y := x₀)
  subst j
  refine ⟨y, ?_⟩
  rw [← hw, ← h, w.apply_symm_apply]

private theorem iso_of_surj_immersion {X Y : ComplexScheme} (i : Y ⟶ X)
    [IsReduced X.left] (hi : IsImmersion i.left) (hs : Function.Surjective i.left) :
    IsIso i := by
  haveI : IsClosedImmersion i.left :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [Set.range_eq_univ.mpr hs]; exact isClosed_univ)
  haveI : AlgebraicGeometry.Surjective i.left := ⟨hs⟩
  haveI : IsIso i.left := isIso_of_isClosedImmersion_of_surjective _
  haveI : IsIso ((Over.forget Base).map i) := ‹IsIso i.left›
  exact isIso_of_reflects_iso i (Over.forget Base)

private theorem full_extension_of_surj_family {X : ComplexScheme} [IsReduced X.left]
    (act : ModObj Gm X) {I : Type} (Y : I → ComplexScheme) (i : ∀ j, Y j ⟶ X)
    (hi : ∀ j, IsImmersion (i j).left) (hp : RepresentsExtensions act (Sigma.desc i))
    {T : ComplexScheme} [ConnectedSpace T.left] (q : T ⟶ X)
    (hs : Function.Surjective q.left) (F : AffineLine ⊗ T ⟶ X)
    (hF : IsEquivariant act F) (hslice : atOne T ≫ F = q) :
    ∃ U : AffineLine ⊗ X ⟶ X, IsEquivariant act U ∧ atOne X ≫ U = 𝟙 X := by
  obtain ⟨U, hU, hU1, hfactor⟩ := hp
  obtain ⟨g, ⟨hg, -⟩, -⟩ := hfactor T q F hF hslice
  obtain ⟨j, hj⟩ := range_in_component Y g
  have hjSurj : Function.Surjective (i j).left := by
    intro x
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨z, hz⟩ := hj (Set.mem_range_self y)
    refine ⟨z, ?_⟩
    have hw : Sigma.ι Y j ≫ Sigma.desc i = i j := Sigma.ι_desc _ _
    rw [← hw, Over.comp_left, Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply,
      ← Over.comp_left, hg]
  letI : IsIso (i j) := iso_of_surj_immersion _ (hi j) hjSurj
  let s : X ⟶ ∐ Y := inv (i j) ≫ Sigma.ι Y j
  have hs' : s ≫ Sigma.desc i = 𝟙 X := by simp [s]
  have hscalar : scalarOnProduct X ≫ (AffineLine ◁ s) =
      (Gm ◁ (AffineLine ◁ s)) ≫ scalarOnProduct (∐ Y) := by
    simp only [scalarOnProduct, lift_whiskerLeft, comp_lift, comp_lift_assoc,
      whiskerLeft_fst_assoc, whiskerLeft_snd_assoc, whiskerLeft_fst, whiskerLeft_snd,
      Category.assoc]
  refine ⟨(AffineLine ◁ s) ≫ U, ?_, ?_⟩
  · unfold IsEquivariant at hU ⊢
    rw [← Category.assoc, hscalar, Category.assoc, hU, ← whiskerLeft_comp_assoc]
  · have hnat : atOne X ≫ (AffineLine ◁ s) = s ≫ atOne (∐ Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [atOne, toUnit_unique (s ≫ toUnit (∐ Y)) (toUnit X)]
      · simp [atOne]
    rw [← Category.assoc, hnat, Category.assoc, hU1, hs']


private theorem unit_line :
    (η[Gm] ≫ unitsInLine : 𝟙_ ComplexScheme ⟶ AffineLine) = η[AffineLine] := by
  ext1
  rw [Over.comp_left, one_spec_asOver_spec_left, one_spec_asOver_spec_left]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  change ((Bialgebra.counitAlgHom ℂ (LaurentPolynomial ℂ)).comp
    (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ Int.ofNatHom)).toRingHom =
    (Bialgebra.counitAlgHom ℂ (AddMonoidAlgebra ℂ ℕ)).toRingHom
  congr 1
  apply AddMonoidAlgebra.algHom_ext
  · intro n
    change Coalgebra.counit (AddMonoidAlgebra.mapDomain (Int.ofNatHom : ℕ → ℤ)
      (AddMonoidAlgebra.single n (1 : ℂ))) = Coalgebra.counit (AddMonoidAlgebra.single n (1 : ℂ))
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.counit_single,
      AddMonoidAlgebra.counit_single]
  · ext

private theorem spec_dominant {A B : CommRingCat} (f : A ⟶ B)
    (h : Function.Injective f.hom) : IsDominant (Spec.map f) := by
  rw [isDominant_iff]
  change DenseRange (PrimeSpectrum.comap f.hom)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot f.hom).mp h]
  exact bot_le

private theorem units_dominant : IsDominant unitsInLine.left :=
  spec_dominant _ (AddMonoidAlgebra.mapDomain_injective Int.ofNat_injective)

private theorem affineLine_domain : IsDomain (AddMonoidAlgebra ℂ ℕ) :=
  (Polynomial.toFinsuppIso ℂ).isDomain_iff.mp inferInstance

private theorem cancel_units {X : ComplexScheme} [IsSeparated X.hom]
    {f g : AffineLine ⟶ X} (h : unitsInLine ≫ f = unitsInLine ≫ g) : f = g := by
  ext1
  haveI : IsDominant unitsInLine.left := units_dominant
  letI := affineLine_domain
  haveI : IsReduced AffineLine.left := by
    change IsReduced (Spec (CommRingCat.of (AddMonoidAlgebra ℂ ℕ)))
    infer_instance
  have hw : f.left ≫ X.hom = g.left ≫ X.hom := (Over.w f).trans (Over.w g).symm
  apply ext_of_isDominant_of_isSeparated X.hom hw unitsInLine.left
  exact congrArg (fun a : Gm ⟶ X ↦ a.left) h

private theorem restrict_extension {T X : ComplexScheme} (act : ModObj Gm X)
    (U : AffineLine ⊗ T ⟶ X) (hU : IsEquivariant act U) :
    (unitsInLine ▷ T) ≫ U = (Gm ◁ (atOne T ≫ U)) ≫ act.smul := by
  have he : (Gm ◁ atOne T) ≫ scalarOnProduct T = unitsInLine ▷ T := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [scalarOnProduct, atOne, Category.assoc, whiskerLeft_fst_assoc,
        whiskerLeft_fst, whiskerLeft_snd_assoc, lift_fst, lift_fst_assoc, comp_lift, comp_lift_assoc,
        whiskerRight_fst, unit_line]
      simpa only [Category.assoc] using
        MonObj.lift_comp_one_right (fst Gm T ≫ unitsInLine) (snd Gm T ≫ toUnit T)
    · simp [scalarOnProduct, atOne]
  unfold IsEquivariant at hU
  rw [← he, Category.assoc, hU, whiskerLeft_comp, Category.assoc]

private theorem no_full_extension {X : ComplexScheme} [IsSeparated X.hom] (act : ModObj Gm X)
    (zero : 𝟙_ ComplexScheme ⟶ AffineLine)
    (a b : 𝟙_ ComplexScheme ⟶ X) (r : AffineLine ⟶ X)
    (hz : zero ≫ r = a) (hne : a ≠ b)
    (hfix : lift (𝟙 Gm) (toUnit Gm ≫ a) ≫ act.smul = toUnit Gm ≫ a)
    (hrev : lift (𝟙 Gm) (unitsInLine ≫ r) ≫ act.smul = toUnit Gm ≫ b)
    (U : AffineLine ⊗ X ⟶ X) (hU : IsEquivariant act U) (hU1 : atOne X ≫ U = 𝟙 X) :
    False := by
  have hu : (unitsInLine ▷ X) ≫ U = act.smul := by
    rw [restrict_extension act U hU, hU1]
    simp
  have horbit (s : AffineLine ⟶ X) :
      unitsInLine ≫ lift (𝟙 AffineLine) s ≫ U =
        lift (𝟙 Gm) (unitsInLine ≫ s) ≫ act.smul := by
    simp only [← hu, comp_lift_assoc, Category.assoc, lift_whiskerRight_assoc, Category.comp_id, Category.id_comp]
  have h₁ : lift (𝟙 AffineLine) r ≫ U = toUnit AffineLine ≫ b := by
    apply cancel_units
    rw [horbit, hrev, ← Category.assoc, toUnit_unique (unitsInLine ≫ toUnit AffineLine) (toUnit Gm)]
  have h₂ : lift (𝟙 AffineLine) (toUnit AffineLine ≫ a) ≫ U = toUnit AffineLine ≫ a := by
    apply cancel_units
    rw [horbit, ← Category.assoc, toUnit_unique (unitsInLine ≫ toUnit AffineLine) (toUnit Gm), hfix]
  have hz' : zero ≫ toUnit AffineLine = 𝟙 _ := toUnit_unique _ _
  have e₁ := congrArg (fun f ↦ zero ≫ f) h₁
  have e₂ := congrArg (fun f ↦ zero ≫ f) h₂
  have ea : lift zero a ≫ U = a := by simpa [comp_lift, ← Category.assoc, hz'] using e₂
  have eb : lift zero a ≫ U = b := by
    simpa only [comp_lift_assoc, Category.comp_id, hz, reassoc_of% hz', Category.id_comp] using e₁
  exact hne (ea.symm.trans eb)

private theorem projective_separated {X : ComplexScheme} (h : OMA.S_mo_448827.Projective X) : IsSeparated X.hom := by
  obtain ⟨n, i, hi⟩ := h
  rw [← Over.w i]
  haveI : IsClosedImmersion i.left := hi
  haveI : IsSeparated (projectiveSpace n).hom := by
    letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
      MvPolynomial.gradedAlgebra
    change IsSeparated (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ _)))
    infer_instance
  infer_instance

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_448827

noncomputable section


private abbrev projGrading (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

private local instance (n : ℕ) : GradedAlgebra (projGrading n) :=
  MvPolynomial.gradedAlgebra

private def projEval {n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin (n + 1) → R) :
    MvPolynomial (Fin (n + 1)) ℂ →+* Γ(Spec (CommRingCat.of R), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.comp (MvPolynomial.aeval v).toRingHom

private theorem projEval_irrelevant {n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin (n + 1) → R) (hv : Ideal.span (Set.range v) = ⊤) :
    (HomogeneousIdeal.irrelevant (projGrading n)).toIdeal.map (projEval v) = ⊤ := by
  rw [projEval, ← Ideal.map_map]
  have h : Ideal.span (Set.range v) ≤
      (HomogeneousIdeal.irrelevant (projGrading n)).toIdeal.map
        (MvPolynomial.aeval v).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hx : MvPolynomial.X i ∈ (HomogeneousIdeal.irrelevant (projGrading n)).toIdeal :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (MvPolynomial.isHomogeneous_X _ _)
    have hm := Ideal.mem_map_of_mem (MvPolynomial.aeval v).toRingHom hx
    change MvPolynomial.aeval v (MvPolynomial.X i) ∈ _ at hm
    rw [MvPolynomial.aeval_X] at hm
    exact hm
  rw [hv, top_le_iff] at h
  rw [h, Ideal.map_top]

private def affineToProjective {n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin (n + 1) → R) (hv : Ideal.span (Set.range v) = ⊤) :
    (Spec (CommRingCat.of R)).asOver Base ⟶ projectiveSpace n := by
  refine Over.homMk (Proj.fromOfGlobalSections (projGrading n) (projEval v) (projEval_irrelevant v hv)) ?_
  change _ ≫ Proj.toSpecZero (projGrading n) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ ((projGrading n) 0))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  erw [Proj.fromOfGlobalSections_toSpecZero_assoc, ← Spec.map_comp]
  have hc :
      (CommRingCat.ofHom (algebraMap ℂ ((projGrading n) 0))) ≫
        CommRingCat.ofHom ((projEval v).comp (algebraMap ((projGrading n) 0) _)) =
      CommRingCat.ofHom (algebraMap ℂ R) ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
    apply CommRingCat.hom_ext
    ext1 c
    change (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
        (MvPolynomial.aeval v (algebraMap ((projGrading n) 0) _ (algebraMap ℂ _ c))) = _
    change (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
      (MvPolynomial.aeval v (MvPolynomial.C c)) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (algebraMap ℂ R c)
    rw [MvPolynomial.aeval_C]
  rw [hc, Spec.map_comp, toSpecΓ_SpecMap_ΓSpecIso_inv_assoc]

open Polynomial

private def forwardCoordinates (i : Fin 3) : ℂ[X] :=
  ![X, X ^ 2, (1 + X) ^ 3] i

private def reverseCoordinates (i : Fin 3) : ℂ[X] :=
  ![X ^ 2, X, (1 + X) ^ 3] i

private theorem span_nodal_coordinates (v : Fin 3 → ℂ[X])
    (hv : X ∈ Set.range v) (hz : (1 + X) ^ 3 ∈ Set.range v) :
    Ideal.span (Set.range v) = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
  have hp := Ideal.subset_span hv
  have hq := Ideal.subset_span hz
  convert (Ideal.span (Set.range v)).sub_mem hq
    ((Ideal.span (Set.range v)).mul_mem_left (3 + 3 * X + X ^ 2) hp) using 1
  ring

private def forwardProjective :
    (Spec (CommRingCat.of ℂ[X])).asOver Base ⟶ projectiveSpace 2 :=
  affineToProjective forwardCoordinates
    (span_nodal_coordinates _ ⟨0, rfl⟩ ⟨2, rfl⟩)

private def reverseProjective :
    (Spec (CommRingCat.of ℂ[X])).asOver Base ⟶ projectiveSpace 2 :=
  affineToProjective reverseCoordinates
    (span_nodal_coordinates _ ⟨1, rfl⟩ ⟨2, rfl⟩)

open HomogeneousLocalization

private def chartEval {n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin (n + 1) → R) {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hu : IsUnit (MvPolynomial.aeval v f)) :
    Away (projGrading n) f →+* R :=
  (IsLocalization.Away.lift f hu).comp
    (algebraMap (Away (projGrading n) f) (Localization.Away f))

private lemma chartEval_mk_mul {n d : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin (n + 1) → R) {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hu : IsUnit (MvPolynomial.aeval v f)) (hf : f ∈ projGrading n d)
    (k : ℕ) (a : MvPolynomial (Fin (n + 1)) ℂ) (ha : a ∈ projGrading n (k • d)) :
    chartEval v hu (Away.mk _ hf k a ha) * (MvPolynomial.aeval v f) ^ k =
      MvPolynomial.aeval v a := by
  change (IsLocalization.Away.lift f hu) ((Away.mk (projGrading n) hf k a ha).val) * _ = _
  rw [Away.val_mk, Localization.mk_eq_mk']
  have e := congrArg (IsLocalization.Away.lift (S := Localization.Away f) f hu)
    (IsLocalization.mk'_spec (Localization.Away f) a
      (⟨f ^ k, k, rfl⟩ : Submonoid.powers f))
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at e
  change _ * MvPolynomial.aeval v (f ^ k) = MvPolynomial.aeval v a at e
  rw [map_pow] at e
  exact e

private lemma chartEval_mk_one {n d : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin (n + 1) → R) {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hu : MvPolynomial.aeval v f = 1) (hf : f ∈ projGrading n d)
    (k : ℕ) (a : MvPolynomial (Fin (n + 1)) ℂ) (ha : a ∈ projGrading n (k • d)) :
    chartEval v (show IsUnit (MvPolynomial.aeval v f) from hu.symm ▸ isUnit_one) (Away.mk _ hf k a ha) = MvPolynomial.aeval v a := by
  have h := chartEval_mk_mul v (show IsUnit (MvPolynomial.aeval v f) by rw [hu]; exact isUnit_one)
    hf k a ha
  have hk : (MvPolynomial.aeval v f) ^ k = 1 := by rw [hu, one_pow]
  simpa only [hk, mul_one] using h

private def chartMap {n d : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin (n + 1) → R) {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hu : IsUnit (MvPolynomial.aeval v f)) (hf : f ∈ projGrading n d)
    (hd : 0 < d) : Spec (CommRingCat.of R) ⟶ (projectiveSpace n).left :=
  Spec.map (CommRingCat.ofHom (chartEval v hu)) ≫ Proj.awayι _ f hf hd

private theorem chartEval_comp {n d : ℕ} {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (v : Fin (n + 1) → R)
    (g : R →ₐ[ℂ] S) {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hu : IsUnit (MvPolynomial.aeval v f)) (hf : f ∈ projGrading n d) :
    g.toRingHom.comp (chartEval v hu) =
      chartEval (fun i ↦ g (v i)) (by rw [← MvPolynomial.comp_aeval_apply g (f := v)]; exact hu.map g) := by
  ext1 z
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (projGrading n) hf z
  have hu' : IsUnit (MvPolynomial.aeval (fun i ↦ g (v i)) f) := by
    rw [← MvPolynomial.comp_aeval_apply g (f := v)]
    exact hu.map g
  apply (hu'.pow k).mul_right_cancel
  change g (chartEval v hu (Away.mk _ hf k a ha)) * _ =
    chartEval (fun i ↦ g (v i)) hu' (Away.mk _ hf k a ha) * _
  rw [chartEval_mk_mul (fun i ↦ g (v i)) hu' hf k a ha]
  have e := congrArg g (chartEval_mk_mul v hu hf k a ha)
  simpa only [map_mul, map_pow, MvPolynomial.comp_aeval_apply v g] using e

private theorem projEval_scale_homogeneous {n d : ℕ} {R : Type} [CommRing R]
    [Algebra ℂ R] (v : Fin (n + 1) → R) (c : R)
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f ∈ projGrading n d) :
    MvPolynomial.aeval (fun i ↦ c * v i) f = c ^ d * MvPolynomial.aeval v f := by
  classical
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hd := (MvPolynomial.mem_homogeneousSubmodule d f).mp hf
  rw [← hd.degree_eq_sum_deg_support hk]
  ring

private theorem chartEval_scale {n d : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin (n + 1) → R) (c : Rˣ) {f : MvPolynomial (Fin (n + 1)) ℂ}
    (hu : IsUnit (MvPolynomial.aeval v f)) (hf : f ∈ projGrading n d) :
    chartEval (fun i ↦ (c : R) * v i)
      (by rw [projEval_scale_homogeneous v _ hf]; exact (c.isUnit.pow d).mul hu) =
      chartEval v hu := by
  ext1 z
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (projGrading n) hf z
  let w : Fin (n + 1) → R := fun i ↦ (c : R) * v i
  have hw : IsUnit (MvPolynomial.aeval w f) := by
    rw [projEval_scale_homogeneous v _ hf]
    exact (c.isUnit.pow d).mul hu
  apply (hw.pow k).mul_right_cancel
  change chartEval w hw (Away.mk _ hf k a ha) * _ = _
  rw [chartEval_mk_mul, projEval_scale_homogeneous v _ ha,
    projEval_scale_homogeneous v _ hf, mul_pow, ← pow_mul]
  rw [show k • d = d * k from Nat.mul_comm _ _]
  rw [mul_left_comm, chartEval_mk_mul]

set_option maxHeartbeats 400000 in
private lemma isIso_restrict_of_isIso {S T : Scheme} (f : S ⟶ T) (h : IsIso f)
    (U : T.Opens) : IsIso (f ∣_ U) := by
  letI := h
  infer_instance

private lemma affineToProjective_chart {n d : ℕ} {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (v : Fin (n + 1) → R)
    (hv : Ideal.span (Set.range v) = ⊤) (g : R →ₐ[ℂ] S)
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f ∈ projGrading n d) (hd : 0 < d)
    (hu : IsUnit (MvPolynomial.aeval (fun i ↦ g (v i)) f)) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (affineToProjective v hv).left =
      chartMap (fun i ↦ g (v i)) hu hf hd := by
  let T := Spec (CommRingCat.of R)
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  let m := projEval v
  let F := Proj.fromOfGlobalSections (projGrading n) m (projEval_irrelevant v hv)
  let l : Γ(T, ⊤) →+* S := g.toRingHom.comp e.hom.hom
  have hlf : l (m f) = MvPolynomial.aeval (fun i ↦ g (v i)) f := by
    change g (e.hom.hom (e.inv.hom (MvPolynomial.aeval v f))) = _
    rw [← CommRingCat.comp_apply, e.inv_hom_id, CommRingCat.id_apply,
      MvPolynomial.comp_aeval_apply]
  let L := IsLocalization.Away.lift (S := Localization.Away (m f)) (g := l) (m f)
    (hlf.symm ▸ hu)
  let V := T.basicOpen (m f)
  letI : IsIso (T.toSpecΓ ∣_ PrimeSpectrum.basicOpen (m f)) :=
    isIso_restrict_of_isIso T.toSpecΓ
      (inferInstanceAs (IsIso (Spec (CommRingCat.of R)).toSpecΓ)) _
  let k := (T.isoOfEq (T.toSpecΓ_preimage_basicOpen (m f))).symm ≪≫
    asIso (T.toSpecΓ ∣_ PrimeSpectrum.basicOpen (m f)) ≪≫ basicOpenIsoSpecAway (m f)
  have hk : k.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) _)) =
      V.ι ≫ T.toSpecΓ := by
    simp only [k, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Scheme.isoOfEq_inv]
    rw [basicOpenIsoSpecAway_hom_SpecMap]
    erw [morphismRestrict_ι T.toSpecΓ (PrimeSpectrum.basicOpen (m f)), Scheme.homOfLE_ι_assoc]
  have hgj : Spec.map (CommRingCat.ofHom L) ≫ k.inv ≫ V.ι =
      Spec.map (CommRingCat.ofHom g.toRingHom) := by
    rw [← cancel_mono T.toSpecΓ]
    simp only [Category.assoc, ← hk, Iso.inv_hom_id_assoc]
    rw [← Spec.map_comp]
    rw [← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext1 x
    exact IsLocalization.Away.lift_eq (m f) (hlf.symm ▸ hu) x
  have hvf : V.ι ≫ F = Proj.toBasicOpenOfGlobalSections (projGrading n) m
      (t := f) rfl hd hf ≫ (Proj.basicOpen (projGrading n) f).ι := by
    unfold F Proj.fromOfGlobalSections
    exact (Proj.openCoverOfMapIrrelevantEqTop _ _ _).ι_glueMorphisms _ _ ⟨d, f, hd, hf⟩
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫ F = _
  rw [← hgj, Category.assoc, Category.assoc, hvf]
  simp only [Proj.toBasicOpenOfGlobalSections, Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  let A : Localization.Away f →+* Localization.Away (m f) := IsLocalization.map (M := .powers f) (T := .powers (m f))
    (Localization.Away (m f)) m (by rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])
  let B := algebraMap (Away (projGrading n) f) (Localization.Away f)
  have hk' : k.hom ≫ Spec.map (CommRingCat.ofHom (A.comp B)) ≫ Proj.awayι _ f hf hd =
      (T.isoOfEq (T.toSpecΓ_preimage_basicOpen (m f))).inv ≫
        T.toSpecΓ ∣_ PrimeSpectrum.basicOpen (m f) ≫
        (basicOpenIsoSpecAway (m f)).hom ≫
        Spec.map (CommRingCat.ofHom (A.comp B)) ≫ Proj.awayι _ f hf hd := by
    simp only [k, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  rw [← hk']
  rw [Iso.inv_hom_id_assoc, ← Spec.map_comp_assoc]
  have he : L.comp A = IsLocalization.Away.lift (S := Localization.Away f) f hu := by
    apply IsLocalization.ringHom_ext (M := .powers f)
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, A, IsLocalization.map_eq, L, IsLocalization.Away.lift_eq]
    change g (e.hom.hom (e.inv.hom (MvPolynomial.aeval v x))) = _
    rw [← CommRingCat.comp_apply, e.inv_hom_id, CommRingCat.id_apply,
      MvPolynomial.comp_aeval_apply]
    rfl
  have he' : (CommRingCat.ofHom (A.comp B)) ≫ (CommRingCat.ofHom L) =
      CommRingCat.ofHom (chartEval (fun i ↦ g (v i)) hu) := by
    apply CommRingCat.hom_ext
    change L.comp (A.comp B) = _
    rw [← RingHom.comp_assoc, he]
    rfl
  rw [he']
  rfl
open Polynomial

private noncomputable def nodeRing (R : Type*) [CommRing R] : Subalgebra R R[X] :=
  AlgHom.equalizer (aeval (0 : R)) (aeval (1 : R))

private noncomputable def nodeP (R : Type*) [CommRing R] : R[X] := X * (1 - X)

private lemma mem_nodeRing {R : Type*} [CommRing R] (f : R[X]) :
    f ∈ nodeRing R ↔ f.eval 0 = f.eval 1 := by
  change f.eval₂ (algebraMap R R) 0 = f.eval₂ (algebraMap R R) 1 ↔ _
  rw [Algebra.algebraMap_self]
  rfl

private lemma nodeRing_adjoin (R : Type*) [CommRing R] :
    nodeRing R = Algebra.adjoin R ({nodeP R, nodeP R * X} : Set R[X]) := by
  let p := nodeP R
  let A := Algebra.adjoin R ({p, p * X} : Set R[X])
  have hp : p ∈ A := Algebra.subset_adjoin (by simp)
  have hb : p * X ∈ A := Algebra.subset_adjoin (by simp)
  have step (f : R[X]) : p * f ∈ A ∧ (p * X) * f ∈ A := by
    induction f using Polynomial.induction_on with
    | C a =>
      exact ⟨A.mul_mem hp (A.algebraMap_mem a), A.mul_mem hb (A.algebraMap_mem a)⟩
    | add f g hf hg =>
      simpa only [mul_add] using
        And.intro (A.add_mem hf.1 hg.1) (A.add_mem hf.2 hg.2)
    | monomial n a ih =>
      constructor
      · convert ih.2 using 1
        rw [pow_succ]
        ring
      · convert A.sub_mem ih.2 (A.mul_mem hp ih.1) using 1
        rw [pow_succ]
        simp only [p, nodeP]
        ring
  apply le_antisymm
  · intro f hf
    rw [mem_nodeRing] at hf
    have hd : X ∣ f - C (f.eval 0) := by
      simpa using (X_sub_C_dvd_sub_C_eval (a := 0) (p := f))
    obtain ⟨g, hg⟩ := hd
    have hvg : g.eval 1 = 0 := by
      have h := congrArg (fun k : R[X] ↦ k.eval 1) hg
      simpa [← hf] using h.symm
    obtain ⟨k, hk⟩ := dvd_iff_isRoot.mpr (show g.IsRoot 1 from hvg)
    have hform : f = C (f.eval 0) + p * (-k) := by
      calc
        f = C (f.eval 0) + (f - C (f.eval 0)) := by ring
        _ = C (f.eval 0) + p * (-k) := by rw [hg, hk]; simp only [p, nodeP, map_one]; ring
    rw [hform]
    exact A.add_mem (A.algebraMap_mem _) (step (-k)).1
  · apply Algebra.adjoin_le
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl <;> simp [mem_nodeRing, nodeP]

private noncomputable def nodeParameter (R : Type*) [CommRing R] : nodeRing R :=
  ⟨nodeP R, (mem_nodeRing _).mpr (by simp [nodeP])⟩

private noncomputable def nodeLocalizationEquiv (R : Type*) [CommRing R] :
    Localization.Away (nodeParameter R) ≃+* Localization.Away (nodeP R) := by
  let B := nodeRing R
  let f : B →+* R[X] := B.val.toRingHom
  let p := nodeParameter R
  letI : IsLocalization.Away (f p) (Localization.Away (nodeP R)) := by
    change IsLocalization.Away (nodeP R) (Localization.Away (nodeP R))
    infer_instance
  let g := IsLocalization.Away.map (Localization.Away p)
    (Localization.Away (nodeP R)) f p
  refine RingEquiv.ofBijective g ⟨?_, ?_⟩
  · exact IsLocalization.map_injective_of_injective _ _ _
      (show Function.Injective f from Subtype.val_injective)
  · apply (IsLocalization.Away.map_surjective_iff _ _ f p).mpr
    intro a
    refine ⟨⟨nodeP R * a, (mem_nodeRing _).mpr (by simp [nodeP])⟩, 1, ?_⟩
    change nodeP R * a = (nodeP R) ^ 1 * a
    rw [pow_one]

open scoped TensorProduct

private noncomputable def nodeRingMap (K R : Type*) [CommRing K] [CommRing R] [Algebra K R] :
    nodeRing K →ₐ[K] nodeRing R :=
  ((aeval (R := K) (X : R[X])).comp (nodeRing K).val).codRestrict
    ((nodeRing R).restrictScalars K) fun f ↦ by
      change (f.val.map (algebraMap K R)) ∈ nodeRing R
      rw [mem_nodeRing]
      have hf := (mem_nodeRing _).mp f.property
      rw [← (algebraMap K R).map_zero, eval_map_apply,
        ← (algebraMap K R).map_one, eval_map_apply, hf]

private noncomputable def nodeRingBaseChangeHom (K R : Type*) [CommRing K] [CommRing R]
    [Algebra K R] : R ⊗[K] nodeRing K →ₐ[R] nodeRing R :=
  AlgHom.liftEquiv K R _ _ (nodeRingMap K R)

private theorem nodeRingBaseChangeHom_apply_one_tmul (K R : Type*) [CommRing K] [CommRing R]
    [Algebra K R] (f : nodeRing K) :
    (nodeRingBaseChangeHom K R ((1 : R) ⊗ₜ[K] f) : R[X]) =
      aeval (R := K) (X : R[X]) (f : K[X]) := by
  change ((1 : R) • nodeRingMap K R f : nodeRing R).val = _
  rw [one_smul]
  rfl

private theorem nodeRingBaseChangeHom_injective (K R : Type*) [CommRing K] [CommRing R]
    [Algebra K R] [Module.Flat K R] : Function.Injective (nodeRingBaseChangeHom K R) := by
  have H : (nodeRing R).val.comp (nodeRingBaseChangeHom K R) =
      (polyEquivTensor' K R).symm.toAlgHom.comp
        (AlgHom.liftEquiv K R _ _
          ((Algebra.TensorProduct.includeRight : K[X] →ₐ[K] R ⊗[K] K[X]).comp
            (nodeRing K).val)) := by
    apply Algebra.TensorProduct.ext_ring (R := K)
    apply AlgHom.ext
    intro f
    change (((nodeRing R).val.comp (nodeRingBaseChangeHom K R)) ((1 : R) ⊗ₜ[K] f)) = _
    change (nodeRingBaseChangeHom K R ((1 : R) ⊗ₜ[K] f) : R[X]) = _
    rw [nodeRingBaseChangeHom_apply_one_tmul]
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, AlgHom.liftEquiv_tmul, one_smul,
      AlgEquiv.coe_algHom, coe_polyEquivTensor'_symm,
      polyEquivTensor_symm_apply_tmul_eq_smul]
    rfl
  have Hl : ∀ z, (AlgHom.liftEquiv K R _ _
        ((Algebra.TensorProduct.includeRight : K[X] →ₐ[K] R ⊗[K] K[X]).comp
          (nodeRing K).val)) z = ((nodeRing K).val.toLinearMap.lTensor R) z := by
    intro z
    induction z with
    | zero => simp
    | tmul a b => simp [Algebra.smul_def]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y h
  have h' := congrArg (nodeRing R).val h
  change ((nodeRing R).val.comp (nodeRingBaseChangeHom K R)) x =
    ((nodeRing R).val.comp (nodeRingBaseChangeHom K R)) y at h'
  rw [H] at h'
  apply Module.Flat.lTensor_preserves_injective_linearMap (nodeRing K).val.toLinearMap
    (show Function.Injective (nodeRing K).val from Subtype.val_injective)
  have he := (polyEquivTensor' K R).symm.injective h'
  exact (Hl x).symm.trans (he.trans (Hl y))

private theorem nodeRingBaseChangeHom_surjective (K R : Type*) [CommRing K] [CommRing R]
    [Algebra K R] : Function.Surjective (nodeRingBaseChangeHom K R) := by
  let f := (nodeRing R).val.comp (nodeRingBaseChangeHom K R)
  have hle : nodeRing R ≤ f.range := by
    rw [nodeRing_adjoin]
    apply Algebra.adjoin_le
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · refine ⟨(1 : R) ⊗ₜ[K] nodeParameter K, ?_⟩
      change (((nodeRingBaseChangeHom K R) ((1 : R) ⊗ₜ[K] nodeParameter K) :
        nodeRing R) : R[X]) = nodeP R
      rw [nodeRingBaseChangeHom_apply_one_tmul]
      simp [nodeParameter, nodeP]
    · let b : nodeRing K := ⟨nodeP K * X, (mem_nodeRing _).mpr (by simp [nodeP])⟩
      refine ⟨(1 : R) ⊗ₜ[K] b, ?_⟩
      change (((nodeRingBaseChangeHom K R) ((1 : R) ⊗ₜ[K] b) :
        nodeRing R) : R[X]) = nodeP R * X
      rw [nodeRingBaseChangeHom_apply_one_tmul]
      simp [b, nodeP]
  intro y
  obtain ⟨x, hx⟩ := hle y.property
  exact ⟨x, Subtype.ext hx⟩

private noncomputable def nodeRingBaseChange (K R : Type*) [CommRing K] [CommRing R]
    [Algebra K R] [Module.Flat K R] : R ⊗[K] nodeRing K ≃ₐ[R] nodeRing R :=
  AlgEquiv.ofBijective (nodeRingBaseChangeHom K R)
    ⟨nodeRingBaseChangeHom_injective K R, nodeRingBaseChangeHom_surjective K R⟩

private noncomputable def nodeMoment (R : Type*) [CommRing R] : nodeRing R :=
  ⟨nodeP R * X, (mem_nodeRing _).mpr (by simp [nodeP])⟩

private lemma nodeRing_hom_ext {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {f g : nodeRing R →ₐ[R] S}
    (hp : f (nodeParameter R) = g (nodeParameter R))
    (hb : f (nodeMoment R) = g (nodeMoment R)) : f = g := by
  apply AlgHom.ext_of_eq_adjoin (nodeRing_adjoin R)
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · exact hp
  · exact hb

private lemma nodeRelation (R : Type*) [CommRing R] :
    nodeMoment R ^ 2 - nodeParameter R * nodeMoment R + nodeParameter R ^ 3 = 0 := by
  apply Subtype.ext
  change (nodeP R * X) ^ 2 - nodeP R * (nodeP R * X) + nodeP R ^ 3 = 0
  simp only [nodeP]
  ring

private lemma nodeProduct (R : Type*) [CommRing R] :
    (nodeParameter R - nodeMoment R) * nodeMoment R = nodeParameter R ^ 3 := by
  linear_combination -(nodeRelation R)

private noncomputable def nodeEvalZero (R : Type*) [CommRing R] : nodeRing R →ₐ[R] R :=
  (aeval (0 : R)).comp (nodeRing R).val

private lemma nodeEvalZero_surjective (R : Type*) [CommRing R] :
    Function.Surjective (nodeEvalZero R) :=
  fun r ↦ ⟨algebraMap R (nodeRing R) r, (nodeEvalZero R).commutes r⟩

private lemma nodePrime_eq (K : Type*) [Field K] (q : PrimeSpectrum (nodeRing K))
    (hp : nodeParameter K ∈ q.asIdeal) :
    q.asIdeal = RingHom.ker (nodeEvalZero K).toRingHom := by
  have hb : nodeMoment K ∈ q.asIdeal := by
    have hsq : nodeMoment K ^ 2 = nodeParameter K * nodeMoment K - nodeParameter K ^ 3 := by
      linear_combination nodeRelation K
    apply q.isPrime.mem_of_pow_mem 2
    rw [hsq]
    exact q.asIdeal.sub_mem (q.asIdeal.mul_mem_right _ hp) (q.asIdeal.pow_mem_of_mem hp 3 (by decide))
  let f : nodeRing K →ₐ[K] (nodeRing K ⧸ q.asIdeal) := Ideal.Quotient.mkₐ K q.asIdeal
  have he : f = (Algebra.ofId K (nodeRing K ⧸ q.asIdeal)).comp (nodeEvalZero K) := by
    apply nodeRing_hom_ext (R := K) (S := nodeRing K ⧸ q.asIdeal) (f := f)
    · change Ideal.Quotient.mk q.asIdeal (nodeParameter K) = algebraMap K _ (nodeEvalZero K (nodeParameter K))
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
      simp [nodeEvalZero, nodeParameter, nodeP]
    · change Ideal.Quotient.mk q.asIdeal (nodeMoment K) = algebraMap K _ (nodeEvalZero K (nodeMoment K))
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
      simp [nodeEvalZero, nodeMoment, nodeP]
  have hmax : (RingHom.ker (nodeEvalZero K).toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (nodeEvalZero_surjective K)
  symm
  apply hmax.eq_of_le q.isPrime.ne_top
  intro z hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have e := DFunLike.congr_fun he z
  change Ideal.Quotient.mk q.asIdeal z = algebraMap K _ (nodeEvalZero K z) at e
  rw [(show nodeEvalZero K z = 0 from hz), map_zero] at e
  exact e
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

private theorem reduced_image {T P : Scheme} (f : T ⟶ P) [IsReduced T] [QuasiCompact f] :
    IsReduced f.image := by
  refine @IsReduced.of_openCover _ f.ker.subschemeCover.openCover ?_
  intro U
  change P.affineOpens at U
  change IsReduced (Spec (CommRingCat.of (Γ(P, U.1) ⧸ f.ker.ideal U)))
  apply (affine_isReduced_iff _).mpr
  let e := f.ker.subschemeObjIso U
  let g := e.inv ≫ f.toImage.app (f.imageι ⁻¹ᵁ U)
  exact isReduced_of_injective g.hom
    ((f.toImage_app_injective U).comp e.symm.commRingCatIsoToRingEquiv.injective)

private def factor_of_dense {D Y X P : Scheme} [IsReduced Y]
    (d : D ⟶ Y) [IsDominant d] (m : X ⟶ P) [IsClosedImmersion m]
    (f : Y ⟶ P) (g : D ⟶ X) (h : d ≫ f = g ≫ m) : Y ⟶ X := by
  haveI : IsClosedImmersion (pullback.fst f m) := inferInstance
  haveI : AlgebraicGeometry.Surjective (pullback.fst f m) := by
    constructor
    apply Set.range_eq_univ.mp
    apply Set.eq_univ_of_univ_subset
    rw [← d.denseRange.closure_range]
    apply closure_minimal _ (pullback.fst f m).isClosedEmbedding.isClosed_range
    rintro _ ⟨z, rfl⟩
    exact ⟨pullback.lift d g h z, by
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst]⟩
  haveI : IsIso (pullback.fst f m) := isIso_of_isClosedImmersion_of_surjective _
  exact inv (pullback.fst f m) ≫ pullback.snd f m

private theorem factor_of_dense_fac {D Y X P : Scheme} [IsReduced Y]
    (d : D ⟶ Y) [IsDominant d] (m : X ⟶ P) [IsClosedImmersion m]
    (f : Y ⟶ P) (g : D ⟶ X) (h : d ≫ f = g ≫ m) :
    factor_of_dense d m f g h ≫ m = f := by
  unfold factor_of_dense
  rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]

private def image_chart_map {T P J B V : Scheme}
    (f : T ⟶ P) (j : J ⟶ P) [IsOpenImmersion j]
    (i : B ⟶ J) [IsClosedImmersion i] [IsReduced B]
    (v : V ⟶ T) (d : V ⟶ B) [IsDominant d]
    (h : v ≫ f = d ≫ i ≫ j) :
    B ⟶ pullback f.imageι j := by
  have hd : d ≫ (i ≫ j) = (v ≫ f.toImage) ≫ f.imageι := by
    simpa only [Category.assoc, Scheme.Hom.toImage_imageι] using h.symm
  let g := factor_of_dense d f.imageι (i ≫ j) (v ≫ f.toImage) hd
  exact pullback.lift g i (factor_of_dense_fac d f.imageι (i ≫ j) (v ≫ f.toImage) hd)

private lemma image_chart_map_snd {T P J B V : Scheme}
    (f : T ⟶ P) (j : J ⟶ P) [IsOpenImmersion j]
    (i : B ⟶ J) [IsClosedImmersion i] [IsReduced B]
    (v : V ⟶ T) (d : V ⟶ B) [IsDominant d]
    (h : v ≫ f = d ≫ i ≫ j) :
    image_chart_map f j i v d h ≫ pullback.snd f.imageι j = i := by
  unfold image_chart_map
  exact pullback.lift_snd _ _ _

private theorem image_chart_isIso {T P J B V : Scheme} [IsReduced T]
    (f : T ⟶ P) [QuasiCompact f] (j : J ⟶ P) [IsOpenImmersion j]
    (i : B ⟶ J) [IsClosedImmersion i] [IsReduced B]
    (v : V ⟶ T) (d : V ⟶ B) [IsDominant d]
    (h : v ≫ f = d ≫ i ≫ j) (hv : Set.range v = f ⁻¹' Set.range j) :
    IsIso (image_chart_map f j i v d h) := by
  let g := image_chart_map f j i v d h
  let p := pullback.fst f.imageι j
  let k := pullback.snd f.imageι j
  have hgk : g ≫ k = i := image_chart_map_snd f j i v d h
  haveI : IsOpenImmersion p := inferInstance
  haveI : IsClosedImmersion k := inferInstance
  haveI : IsClosedImmersion (g ≫ k) := hgk.symm ▸ ‹IsClosedImmersion i›
  haveI : IsClosedImmersion g := IsClosedImmersion.of_comp_isClosedImmersion g k
  have hp : IsOpen (Set.range p) := p.isOpenEmbedding.isOpen_range
  have hq : DenseRange f.toImage := f.toImage.denseRange
  have hs : Set.range p ∩ Set.range f.toImage ⊆ Set.range (g ≫ p) := by
    rintro x ⟨⟨y, hy⟩, ⟨w, hw⟩⟩
    have ht : f w ∈ Set.range j := by
      refine ⟨k y, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hy,
        ← hw, ← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
    obtain ⟨z, hz⟩ := (Set.ext_iff.mp hv w).mpr ht
    refine ⟨d z, f.imageι.isClosedEmbedding.injective ?_⟩
    have he : (g ≫ p) ≫ f.imageι = i ≫ j := by
      change (g ≫ pullback.fst f.imageι j) ≫ f.imageι = _
      rw [Category.assoc, pullback.condition, ← Category.assoc, hgk]
    rw [← Scheme.Hom.comp_apply, he]
    change (d ≫ i ≫ j) z = f.imageι x
    rw [← h, Scheme.Hom.comp_apply, hz, ← hw,
      ← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
  have ht : Set.range p ⊆ closure (Set.range (g ≫ p)) := by
    intro x hx
    apply closure_mono hs
    exact hp.inter_closure ⟨hx, hq x⟩
  haveI : AlgebraicGeometry.Surjective g := by
    constructor
    intro x
    have hpx := ht (Set.mem_range_self x)
    rw [show Set.range (g ≫ p) = p '' Set.range g from Set.range_comp p g] at hpx
    change x ∈ p ⁻¹' closure (p '' Set.range g) at hpx
    have hx : x ∈ closure (Set.range g) := by
      rw [p.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
      exact hpx
    rwa [g.isClosedEmbedding.isClosed_range.closure_eq] at hx
  haveI : IsReduced f.image := reduced_image f
  haveI : IsReduced (pullback f.imageι j) := isReduced_of_isOpenImmersion p
  exact isIso_of_isClosedImmersion_of_surjective g

private abbrev K := ℂ
private abbrev Pol := Polynomial K
private abbrev Tor := LaurentPolynomial K
private abbrev Plane := Proj (projGrading 2)
private abbrev PolySpec := Spec (CommRingCat.of Pol)
private abbrev projQ : PolySpec ⟶ Plane := forwardProjective.left

private def planeVar (i : Fin 3) : MvPolynomial (Fin 3) K := MvPolynomial.X i

private lemma planeVar_mem (i : Fin 3) : planeVar i ∈ projGrading 2 1 :=
  MvPolynomial.isHomogeneous_X _ _

private abbrev planeChart (i : Fin 3) :=
  Spec (CommRingCat.of (HomogeneousLocalization.Away (projGrading 2) (planeVar i)))

private def planeChartι (i : Fin 3) : planeChart i ⟶ Plane :=
  Proj.awayι _ _ (planeVar_mem i) Nat.zero_lt_one

private instance (i : Fin 3) : IsOpenImmersion (planeChartι i) := by
  unfold planeChartι
  infer_instance

private theorem planeChart_range (i : Fin 3) :
    Set.range (planeChartι i) = {x | x ∈ (Proj.basicOpen (projGrading 2) (planeVar i))} := by
  unfold planeChartι
  exact congrArg (fun U : Plane.Opens ↦ (U : Set Plane)) (Proj.opensRange_awayι _ _ _ _)

private def planeRatio (i j : Fin 3) :
    HomogeneousLocalization.Away (projGrading 2) (planeVar i) :=
  Away.mk _ (planeVar_mem i) 1 (planeVar j) (by simpa using planeVar_mem j)

private lemma chartEval_ratio {R : Type} [CommRing R] [Algebra K R]
    (v : Fin 3 → R) (i j : Fin 3) (hv : v i = 1) :
    chartEval v (f := planeVar i)
      (show IsUnit (MvPolynomial.aeval v (planeVar i)) by simpa [planeVar, hv] using isUnit_one)
      (planeRatio i j) = v j := by
  unfold planeRatio
  rw [chartEval_mk_one]
  · simp [planeVar]
  · simp [planeVar, hv]

private lemma chartEval_C {R : Type} [CommRing R] [Algebra K R]
    (v : Fin 3 → R) (i : Fin 3) (c : K)
    (hu : IsUnit (MvPolynomial.aeval v (planeVar i))) :
    chartEval v hu (Away.mk _ (planeVar_mem i) 0 (MvPolynomial.C c)
      (MvPolynomial.isHomogeneous_C _ c)) = algebraMap K R c := by
  simpa using chartEval_mk_mul v hu (planeVar_mem i) 0
    (MvPolynomial.C c) (MvPolynomial.isHomogeneous_C _ c)

private def nodeCoordinates (i : Fin 3) : nodeRing K :=
  ![nodeParameter K - nodeMoment K, nodeMoment K, 1] i

private def torCoordinates (i : Fin 3) : Tor :=
  ![1, LaurentPolynomial.T 1, (1 + LaurentPolynomial.T 1) ^ 3 * LaurentPolynomial.T (-1)] i

private lemma nodeCoord_unit : IsUnit (MvPolynomial.aeval nodeCoordinates (planeVar 2)) := by
  simp [planeVar, nodeCoordinates]

private lemma torCoord_unit : IsUnit (MvPolynomial.aeval torCoordinates (planeVar 0)) := by
  simp [planeVar, torCoordinates]

private def nodeChartMap : Spec (CommRingCat.of (nodeRing K)) ⟶ planeChart 2 :=
  Spec.map (CommRingCat.ofHom (chartEval nodeCoordinates nodeCoord_unit))

private def torChartMap : Spec (CommRingCat.of Tor) ⟶ planeChart 0 :=
  Spec.map (CommRingCat.ofHom (chartEval torCoordinates torCoord_unit))

private lemma nodeEval_surjective : Function.Surjective (chartEval nodeCoordinates nodeCoord_unit) := by
  let g := chartEval nodeCoordinates nodeCoord_unit
  let S : Subalgebra K (nodeRing K) :=
    { g.range with
      algebraMap_mem' := fun c ↦ ⟨_, chartEval_C nodeCoordinates 2 c nodeCoord_unit⟩ }
  have hP : nodeParameter K ∈ S := by
    refine ⟨planeRatio 2 0 + planeRatio 2 1, ?_⟩
    rw [map_add, chartEval_ratio _ _ _ rfl, chartEval_ratio _ _ _ rfl]
    simp [nodeCoordinates]
  have hB : nodeMoment K ∈ S := ⟨planeRatio 2 1, chartEval_ratio _ _ _ rfl⟩
  intro z
  change z ∈ S
  have ht : nodeRing K ≤ S.map (nodeRing K).val := by
    refine (nodeRing_adjoin K).le.trans ?_
    apply Algebra.adjoin_le
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨nodeParameter K, hP, rfl⟩
    · exact ⟨nodeMoment K, hB, rfl⟩
  obtain ⟨y, hy, he⟩ := ht z.property
  exact (Subtype.coe_injective he) ▸ hy

private lemma torEval_surjective : Function.Surjective (chartEval torCoordinates torCoord_unit) := by
  let g := chartEval torCoordinates torCoord_unit
  let S : Subalgebra K Tor :=
    { g.range with
      algebraMap_mem' := fun c ↦ ⟨_, chartEval_C torCoordinates 0 c torCoord_unit⟩ }
  have hT : LaurentPolynomial.T (1 : ℤ) ∈ S :=
    ⟨planeRatio 0 1, chartEval_ratio _ _ _ rfl⟩
  have hZ : torCoordinates 2 ∈ S :=
    ⟨planeRatio 0 2, chartEval_ratio _ _ _ rfl⟩
  have hneg : LaurentPolynomial.T (-1 : ℤ) ∈ S := by
    convert S.sub_mem hZ (S.add_mem (S.add_mem
      (S.algebraMap_mem (3 : K)) (S.mul_mem (S.algebraMap_mem (3 : K)) hT))
      (S.mul_mem hT hT)) using 1
    have h : (LaurentPolynomial.T (1 : ℤ) : Tor) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    change LaurentPolynomial.T (-1) =
      (1 + LaurentPolynomial.T (1 : ℤ)) ^ 3 * LaurentPolynomial.T (-1) -
      (algebraMap K Tor 3 + algebraMap K Tor 3 * LaurentPolynomial.T (1 : ℤ) +
        LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (1 : ℤ))
    simp only [map_ofNat]
    linear_combination -(3 + 3 * LaurentPolynomial.T (1 : ℤ) +
      LaurentPolynomial.T (1 : ℤ) ^ 2) * h
  intro z
  change z ∈ S
  induction z using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact S.add_mem hp hq
  | C_mul_T n a =>
    apply S.mul_mem (S.algebraMap_mem a)
    cases n with
    | ofNat n =>
      change LaurentPolynomial.T (n : ℤ) ∈ S
      simpa only [LaurentPolynomial.T_pow, mul_one] using S.pow_mem hT n
    | negSucc n =>
      simpa only [LaurentPolynomial.T_pow, Int.natCast_succ, mul_neg, mul_one,
        Int.negSucc_eq, neg_add_rev, Int.cast_one] using S.pow_mem hneg (n + 1)

private abbrev shift := (1 + (X : Pol))
private abbrev FiniteNode := Localization.Away shift
private abbrev shiftMap := algebraMap Pol FiniteNode
private abbrev shiftInv : FiniteNode := IsLocalization.Away.invSelf shift
private abbrev shiftX := shiftMap (X : Pol)
private abbrev nodeU := shiftX * shiftInv

private lemma shiftInv_spec : (1 + shiftX) * shiftInv = 1 := by
  simpa only [map_add, map_one] using IsLocalization.Away.mul_invSelf (S := FiniteNode) shift

private lemma nodeU_compl : 1 - nodeU = shiftInv := by
  linear_combination -shiftInv_spec

private def polyToFiniteNode : Pol →ₐ[K] FiniteNode := aeval nodeU

private def nodeToFiniteNode : nodeRing K →ₐ[K] FiniteNode :=
  polyToFiniteNode.comp (nodeRing K).val

private lemma polyToFiniteNode_injective : Function.Injective polyToFiniteNode := by
  let Q := Localization.Away (1 - (X : Pol))
  let j : Pol →ₐ[K] Q := IsScalarTower.toAlgHom K Pol Q
  let y : Q := IsLocalization.Away.invSelf (1 - (X : Pol))
  have hy : (1 - j X) * y = 1 := by
    change (1 - algebraMap Pol Q X) * _ = _
    simpa only [map_sub, map_one] using IsLocalization.Away.mul_invSelf (S := Q) (1 - (X : Pol))
  let a : Pol →ₐ[K] Q := aeval (j X * y)
  have ha : a shift = y := by
    simp only [a, map_add, map_one, aeval_X]
    linear_combination -hy
  have hu : IsUnit (a shift) := by
    rw [ha]
    exact ⟨⟨y, 1 - j X, (mul_comm _ _).trans hy, hy⟩, rfl⟩
  let b : FiniteNode →+* Q := IsLocalization.Away.lift (g := a.toRingHom) shift hu
  have hb : b.comp polyToFiniteNode.toRingHom = j.toRingHom := by
    let b' : FiniteNode →ₐ[K] Q :=
      { toRingHom := b
        commutes' := fun c ↦ by
          change b (shiftMap (algebraMap K Pol c)) = algebraMap K Q c
          rw [show b (shiftMap (algebraMap K Pol c)) = a (algebraMap K Pol c) from
            IsLocalization.Away.lift_eq _ _ _]
          exact a.commutes c }
    have h : b'.comp polyToFiniteNode = j := by
      apply Polynomial.algHom_ext
      change b (polyToFiniteNode X) = j X
      rw [show polyToFiniteNode X = nodeU from aeval_X _]
      rw [map_mul, IsLocalization.Away.lift_eq]
      change a X * b shiftInv = _
      have hb' : b shiftInv = 1 - j X := by
        apply hu.mul_right_cancel
        have e := congrArg b (IsLocalization.Away.mul_invSelf (S := FiniteNode) shift)
        rw [map_mul, map_one, IsLocalization.Away.lift_eq] at e
        change a shift * b shiftInv = 1 at e
        rw [mul_comm (b shiftInv), e, ha, hy]
      rw [hb', show a X = j X * y from aeval_X _]
      rw [mul_assoc, mul_comm y, hy, mul_one]
    exact congrArg AlgHom.toRingHom h
  apply Function.Injective.of_comp (f := b)
  change Function.Injective (b.comp polyToFiniteNode.toRingHom)
  rw [hb]
  change Function.Injective (algebraMap Pol Q)
  apply IsLocalization.injective (M := .powers (1 - (X : Pol))) Q
    (powers_le_nonZeroDivisors_of_noZeroDivisors ?_)
  apply sub_ne_zero.mpr
  intro h
  have e := congrArg (fun p : Pol ↦ p.coeff 1) h
  simpa [Polynomial.coeff_one] using e

private def polyToTor : Pol →ₐ[K] Tor where
  toRingHom := Polynomial.toLaurent
  commutes' := Polynomial.toLaurent_C

private lemma polyToTor_X : polyToTor X = LaurentPolynomial.T 1 := Polynomial.toLaurent_X

private lemma polyToTor_isLocalization : IsLocalization.Away (X : Pol) Tor := by
  infer_instance

private lemma torCoord_scale :
    (fun i ↦ polyToTor (forwardCoordinates i)) =
      fun i ↦ (LaurentPolynomial.T (1 : ℤ) : Tor) * torCoordinates i := by
  funext i
  fin_cases i
  · change polyToTor X = LaurentPolynomial.T 1 * 1
    rw [mul_one, polyToTor_X]
  · change polyToTor (X ^ 2) = LaurentPolynomial.T 1 * LaurentPolynomial.T 1
    rw [map_pow, polyToTor_X, pow_two]
  · have h : (LaurentPolynomial.T (1 : ℤ) : Tor) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    change polyToTor ((1 + X) ^ 3) = LaurentPolynomial.T (1 : ℤ) *
      ((1 + LaurentPolynomial.T 1) ^ 3 * LaurentPolynomial.T (-1))
    rw [map_pow, map_add, map_one, polyToTor_X]
    linear_combination -((1 + LaurentPolynomial.T (1 : ℤ) : Tor) ^ 3) * h

private lemma nodeCoord_scale :
    (fun i ↦ shiftMap (forwardCoordinates i)) =
      fun i ↦ (1 + shiftX) ^ 3 * nodeToFiniteNode (nodeCoordinates i) := by
  have h := shiftInv_spec
  funext i
  fin_cases i
  · change shiftX = (1 + shiftX) ^ 3 *
      (polyToFiniteNode (nodeP K - nodeP K * X))
    simp only [nodeP, polyToFiniteNode, map_sub, map_mul, map_one, aeval_X, nodeU_compl]
    calc
      shiftX = shiftX * ((1 + shiftX) * shiftInv) ^ 3 := by rw [h, one_pow, mul_one]
      _ = (1 + shiftX) ^ 3 * (nodeU * shiftInv * (1 - nodeU)) := by
        rw [nodeU_compl]
        unfold nodeU
        ring
      _ = _ := by ring
  · change shiftMap ((X : Pol) ^ 2) = (1 + shiftX) ^ 3 *
      polyToFiniteNode (nodeP K * X)
    simp only [nodeP, polyToFiniteNode, map_pow, map_sub, map_mul, map_one, aeval_X, nodeU_compl]
    calc
      shiftX ^ 2 = shiftX ^ 2 * ((1 + shiftX) * shiftInv) ^ 3 := by rw [h, one_pow, mul_one]
      _ = _ := by unfold nodeU; ring
  · change shiftMap ((1 + (X : Pol)) ^ 3) = (1 + shiftX) ^ 3 * nodeToFiniteNode 1
    simp

private lemma projective_preimage {n d : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (v : Fin (n + 1) → R) (hv : Ideal.span (Set.range v) = ⊤)
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f ∈ projGrading n d) (hd : 0 < d) :
    (affineToProjective v hv).left ⁻¹ᵁ Proj.basicOpen (projGrading n) f =
      PrimeSpectrum.basicOpen (MvPolynomial.aeval v f) := by
  change Proj.fromOfGlobalSections _ (projEval v) (projEval_irrelevant v hv) ⁻¹ᵁ _ = _
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ hd hf]
  exact basicOpen_eq_of_affine _

private def torUnit : Torˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

private def shiftUnit : FiniteNodeˣ where
  val := 1 + shiftX
  inv := shiftInv
  val_inv := shiftInv_spec
  inv_val := (mul_comm shiftInv (1 + shiftX)).trans shiftInv_spec

private abbrev shiftAlg : Pol →ₐ[K] FiniteNode := IsScalarTower.toAlgHom K Pol FiniteNode

private lemma affineToProjective_factor_chart {n d : ℕ} {R S B : Type}
    [CommRing R] [CommRing S] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K B]
    (v : Fin (n + 1) → R) (hv : Ideal.span (Set.range v) = ⊤) (g : R →ₐ[K] S)
    (w : Fin (n + 1) → B) (h : B →ₐ[K] S) (c : Sˣ)
    (hw : (fun i ↦ g (v i)) = fun i ↦ (c : S) * h (w i))
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f ∈ projGrading n d) (hd : 0 < d)
    (hu : IsUnit (MvPolynomial.aeval w f)) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (affineToProjective v hv).left =
      Spec.map (CommRingCat.ofHom h.toRingHom) ≫ chartMap w hu hf hd := by
  have hu' : IsUnit (MvPolynomial.aeval (fun i ↦ h (w i)) f) := by
    rw [← MvPolynomial.comp_aeval_apply w h]
    exact hu.map h
  have hvg : IsUnit (MvPolynomial.aeval (fun i ↦ g (v i)) f) := by
    rw [hw, projEval_scale_homogeneous _ _ hf]
    exact (c.isUnit.pow d).mul hu'
  rw [affineToProjective_chart v hv g hf hd hvg]
  unfold chartMap
  erw [← Spec.map_comp_assoc]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change chartEval (fun i ↦ g (v i)) hvg = h.toRingHom.comp (chartEval w hu)
  rw [chartEval_comp _ _ _ hf]
  have e := chartEval_scale (fun i ↦ h (w i)) c hu' hf
  have e' (v' : Fin (n + 1) → S) (hu'' : IsUnit (MvPolynomial.aeval v' f))
      (h' : v' = fun i ↦ (c : S) * h (w i)) :
      chartEval v' hu'' = chartEval (fun i ↦ h (w i)) hu' := by
    subst v'
    exact e
  exact e' _ _ hw

private lemma forward_tor :
    Spec.map (CommRingCat.ofHom polyToTor.toRingHom) ≫ forwardProjective.left =
      torChartMap ≫ planeChartι 0 := by
  have e := affineToProjective_factor_chart forwardCoordinates
    (span_nodal_coordinates _ ⟨0, rfl⟩ ⟨2, rfl⟩) polyToTor torCoordinates (AlgHom.id K Tor) torUnit
    torCoord_scale (planeVar_mem 0) Nat.zero_lt_one torCoord_unit
  change _ = (Spec.map (𝟙 (CommRingCat.of Tor))) ≫ torChartMap ≫ planeChartι 0 at e
  rw [Spec.map_id, Category.id_comp] at e
  exact e

private lemma forward_node :
    Spec.map (CommRingCat.ofHom shiftMap) ≫ forwardProjective.left =
      Spec.map (CommRingCat.ofHom nodeToFiniteNode.toRingHom) ≫ nodeChartMap ≫ planeChartι 2 :=
  affineToProjective_factor_chart _ _ shiftAlg nodeCoordinates nodeToFiniteNode (shiftUnit ^ 3)
    nodeCoord_scale (planeVar_mem 2) Nat.zero_lt_one nodeCoord_unit

private lemma forward_tor_range :
    Set.range (Spec.map (CommRingCat.ofHom polyToTor.toRingHom)) =
      projQ ⁻¹' Set.range (planeChartι 0) := by
  rw [planeChart_range]
  change _ = ((projQ ⁻¹ᵁ Proj.basicOpen (projGrading 2) (planeVar 0)) : Set PolySpec)
  rw [show projQ ⁻¹ᵁ Proj.basicOpen (projGrading 2) (planeVar 0) =
      PrimeSpectrum.basicOpen (X : Pol) by
    unfold projQ
    rw [show forwardProjective = affineToProjective forwardCoordinates
      (span_nodal_coordinates _ ⟨0, rfl⟩ ⟨2, rfl⟩) from rfl]
    erw [projective_preimage _ _ (planeVar_mem 0) Nat.zero_lt_one]
    simp [planeVar, forwardCoordinates, shift] <;> rfl]
  change Set.range (PrimeSpectrum.comap (algebraMap Pol Tor)) = _
  exact PrimeSpectrum.localization_away_comap_range Tor (X : Pol)

private lemma forward_node_range :
    Set.range (Spec.map (CommRingCat.ofHom shiftMap)) =
      projQ ⁻¹' Set.range (planeChartι 2) := by
  rw [planeChart_range]
  change _ = ((projQ ⁻¹ᵁ Proj.basicOpen (projGrading 2) (planeVar 2)) : Set PolySpec)
  rw [show projQ ⁻¹ᵁ Proj.basicOpen (projGrading 2) (planeVar 2) =
      PrimeSpectrum.basicOpen (shift ^ 3) by
    unfold projQ
    rw [show forwardProjective = affineToProjective forwardCoordinates
      (span_nodal_coordinates _ ⟨0, rfl⟩ ⟨2, rfl⟩) from rfl]
    erw [projective_preimage _ _ (planeVar_mem 2) Nat.zero_lt_one]
    simp [planeVar, forwardCoordinates, shift] <;> rfl]
  change Set.range (PrimeSpectrum.comap shiftMap) = _
  rw [PrimeSpectrum.basicOpen_pow shift 3 (by decide)]
  exact PrimeSpectrum.localization_away_comap_range FiniteNode shift

private abbrev curve := projQ.image

private def nodalScheme : ComplexScheme := Over.mk (projQ.imageι ≫ (projectiveSpace 2).hom)

private def nodalInPlane : nodalScheme ⟶ projectiveSpace 2 := Over.homMk projQ.imageι rfl

private lemma nodalProjective : OMA.S_mo_448827.Projective nodalScheme :=
  ⟨2, nodalInPlane, inferInstanceAs (IsClosedImmersion projQ.imageι)⟩

private local instance : IsReduced PolySpec := (affine_isReduced_iff _).mpr inferInstance

private instance : IsReduced curve := reduced_image projQ

private local instance : AlgebraicGeometry.IsDominant
    (Spec.map (CommRingCat.ofHom nodeToFiniteNode.toRingHom)) :=
  spec_dominant _ (polyToFiniteNode_injective.comp Subtype.coe_injective)

private local instance : IsClosedImmersion torChartMap :=
  IsClosedImmersion.spec_of_surjective _ torEval_surjective

private local instance : IsClosedImmersion nodeChartMap :=
  IsClosedImmersion.spec_of_surjective _ nodeEval_surjective

private def nodePullback : Spec (CommRingCat.of (nodeRing K)) ⟶
    pullback projQ.imageι (planeChartι 2) :=
  image_chart_map projQ (planeChartι 2) nodeChartMap _ _ forward_node

private def torPullback : Spec (CommRingCat.of Tor) ⟶ pullback projQ.imageι (planeChartι 0) :=
  image_chart_map projQ (planeChartι 0) torChartMap _
    (𝟙 _) (by rw [Category.id_comp]; exact forward_tor)

private instance : IsIso nodePullback :=
  image_chart_isIso _ _ _ _ _ _ forward_node_range

private instance : IsIso torPullback :=
  image_chart_isIso _ _ _ _ _ _ forward_tor_range

private def nodeInCurve : Spec (CommRingCat.of (nodeRing K)) ⟶ curve :=
  nodePullback ≫ pullback.fst _ _

private def torInCurve : Spec (CommRingCat.of Tor) ⟶ curve :=
  torPullback ≫ pullback.fst _ _

private instance : IsOpenImmersion nodeInCurve := by unfold nodeInCurve; infer_instance

private instance : IsOpenImmersion torInCurve := by unfold torInCurve; infer_instance

private lemma nodeInPlane : nodeInCurve ≫ projQ.imageι = nodeChartMap ≫ planeChartι 2 := by
  unfold nodeInCurve
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ planeChartι 2) (image_chart_map_snd ..)

private lemma torInPlane : torInCurve ≫ projQ.imageι = torChartMap ≫ planeChartι 0 := by
  unfold torInCurve
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ planeChartι 0) (image_chart_map_snd ..)

private lemma forward_lift_tor :
    Spec.map (CommRingCat.ofHom polyToTor.toRingHom) ≫ projQ.toImage = torInCurve := by
  rw [← cancel_mono projQ.imageι, Category.assoc, Scheme.Hom.toImage_imageι, torInPlane]
  exact forward_tor

private lemma forward_lift_node :
    Spec.map (CommRingCat.ofHom shiftMap) ≫ projQ.toImage =
      Spec.map (CommRingCat.ofHom nodeToFiniteNode.toRingHom) ≫ nodeInCurve := by
  rw [← cancel_mono projQ.imageι, Category.assoc, Category.assoc, Scheme.Hom.toImage_imageι,
    nodeInPlane]
  exact forward_node

private lemma plane_cover :
    (⨆ i, Proj.basicOpen (projGrading 2) (planeVar i)) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' _ planeVar (fun i ↦ ⟨1, planeVar_mem i⟩)
  apply top_unique
  intro p hp
  clear hp
  let S := Algebra.adjoin (projGrading 2 0) (Set.range planeVar)
  change p ∈ S
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact S.algebraMap_mem ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
  | add p q hp hq => exact S.add_mem hp hq
  | mul_X p i hp => exact S.mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

private def cubic := planeVar 0 * planeVar 1 * planeVar 2 - (planeVar 0 + planeVar 1)^3

private lemma cubic_mem : cubic ∈ projGrading 2 3 := by
  unfold cubic
  refine Submodule.sub_mem _ (SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (planeVar_mem 0) (planeVar_mem 1)) (planeVar_mem 2)) ?_
  exact SetLike.pow_mem_graded 3 (Submodule.add_mem _ (planeVar_mem 0) (planeVar_mem 1))

private lemma cubic_vanishes (x : curve) : projQ.imageι x ∉ Proj.basicOpen (projGrading 2) cubic := by
  let U : Plane.Opens := Proj.basicOpen (projGrading 2) cubic
  change x ∈ projQ.imageι ⁻¹' ((U : Set Plane)ᶜ)
  have hpre : projQ ⁻¹ᵁ U = ⊥ := by
    change forwardProjective.left ⁻¹ᵁ _ = _
    rw [show forwardProjective = affineToProjective forwardCoordinates
      (span_nodal_coordinates _ ⟨0, rfl⟩ ⟨2, rfl⟩) from rfl,
      projective_preimage _ _ cubic_mem (by decide)]
    have h : MvPolynomial.aeval forwardCoordinates cubic = 0 := by
      simp [cubic, planeVar, forwardCoordinates]
      ring
    rw [h, PrimeSpectrum.basicOpen_zero]
    rfl
  apply closure_minimal _ (U.isOpen.isClosed_compl.preimage projQ.imageι.continuous)
    (projQ.toImage.denseRange x)
  rintro _ ⟨z, rfl⟩
  change projQ.imageι (projQ.toImage z) ∉ U
  rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
  change z ∉ projQ ⁻¹ᵁ U
  rw [hpre]
  exact fun h ↦ h

private lemma curve_chart_range {V : Scheme} (i : Fin 3)
    (f : V ⟶ pullback projQ.imageι (planeChartι i)) [IsIso f] :
    Set.range (f ≫ pullback.fst _ _) = projQ.imageι ⁻¹' Set.range (planeChartι i) := by
  rw [show Set.range (f ≫ pullback.fst _ _) = (pullback.fst projQ.imageι (planeChartι i)) ''
    Set.range f from Set.range_comp (pullback.fst projQ.imageι (planeChartι i)) f,
    Set.range_eq_univ.mpr (show Function.Surjective f from f.homeomorph.surjective),
    Set.image_univ, IsOpenImmersion.range_pullbackFst]
  rfl

private lemma curve_cover (x : curve) :
    x ∈ Set.range torInCurve ∨ x ∈ Set.range nodeInCurve := by
  rw [torInCurve, nodeInCurve, curve_chart_range, curve_chart_range, planeChart_range, planeChart_range]
  change projQ.imageι x ∈ Proj.basicOpen (projGrading 2) (planeVar 0) ∨
    projQ.imageι x ∈ Proj.basicOpen (projGrading 2) (planeVar 2)
  by_contra! H
  let p := (projQ.imageι x : Proj (projGrading 2)).asHomogeneousIdeal.toIdeal
  have hx : planeVar 0 ∈ p := Classical.not_not.mp H.1
  have hz : planeVar 2 ∈ p := Classical.not_not.mp H.2
  have hc : cubic ∈ p := Classical.not_not.mp (cubic_vanishes x)
  have hp : p.IsPrime := (projQ.imageι x : Proj (projGrading 2)).isPrime
  have hxy : (planeVar 0 + planeVar 1)^3 ∈ p := by
    have e := p.sub_mem (p.mul_mem_left (planeVar 0 * planeVar 1) hz) hc
    convert e using 1
    unfold cubic
    ring
  have hy : planeVar 1 ∈ p := by
    have e := p.sub_mem (hp.mem_of_pow_mem 3 hxy) hx
    simpa using e
  obtain ⟨i, hi⟩ : ∃ i, projQ.imageι x ∈ Proj.basicOpen (projGrading 2) (planeVar i) := by
    apply TopologicalSpace.Opens.mem_iSup.mp
    rw [plane_cover]
    trivial
  change planeVar i ∉ p at hi
  exact hi (by fin_cases i <;> assumption)

private lemma node_preimage_tor :
    nodeInCurve ⁻¹' Set.range torInCurve =
      {x | nodeParameter K ∉ x.asIdeal} := by
  rw [torInCurve, curve_chart_range, planeChart_range, ← Set.preimage_comp,
    ← show ⇑(nodeInCurve ≫ projQ.imageι) = projQ.imageι ∘ nodeInCurve from rfl,
    nodeInPlane]
  let V := Spec (CommRingCat.of (nodeRing K))
  change ((nodeChartMap ≫ planeChartι 2) ⁻¹ᵁ Proj.basicOpen (projGrading 2) (planeVar 0) : Set V) = _
  rw [Scheme.Hom.comp_preimage]
  unfold planeChartι
  rw [Proj.awayι_preimage_basicOpen _ (planeVar_mem 2) Nat.zero_lt_one (planeVar_mem 0) Nat.zero_lt_one]
  have he : Away.isLocalizationElem (planeVar_mem 2) (planeVar_mem 0) = planeRatio 2 0 := by
    unfold Away.isLocalizationElem planeRatio
    simp only [pow_one]
  rw [he]
  have he' := PrimeSpectrum.comap_basicOpen (chartEval nodeCoordinates nodeCoord_unit) (planeRatio 2 0)
  change nodeChartMap ⁻¹ᵁ PrimeSpectrum.basicOpen (planeRatio 2 0) = _ at he'
  rw [he', show chartEval nodeCoordinates nodeCoord_unit (planeRatio 2 0) =
    nodeParameter K - nodeMoment K from chartEval_ratio _ _ _ rfl]
  ext x
  change (nodeParameter K - nodeMoment K ∉ x.asIdeal) ↔ nodeParameter K ∉ x.asIdeal
  constructor
  · intro hx h
    have he := nodePrime_eq K x h
    apply hx
    rw [he, RingHom.mem_ker]
    simp [nodeEvalZero, nodeParameter, nodeMoment, nodeP]
  · intro hp hx
    have he := x.asIdeal.mul_mem_right (nodeMoment K) hx
    rw [nodeProduct] at he
    exact hp (x.isPrime.mem_of_pow_mem _ he)

private lemma forward_eval_zero :
    Spec.map (CommRingCat.ofHom (aeval (0 : K) : Pol →ₐ[K] K).toRingHom) ≫ projQ.toImage =
      Spec.map (CommRingCat.ofHom (nodeEvalZero K).toRingHom) ≫ nodeInCurve := by
  rw [← cancel_mono projQ.imageι, Category.assoc, Category.assoc, Scheme.Hom.toImage_imageι,
    nodeInPlane]
  apply affineToProjective_factor_chart forwardCoordinates _ (aeval (0 : K))
    nodeCoordinates (nodeEvalZero K) 1 _ (planeVar_mem 2) Nat.zero_lt_one nodeCoord_unit
  funext i
  fin_cases i
  · change (aeval (0 : K) : Pol →ₐ[K] K) X =
      (1 : K) * aeval (0 : K) (nodeP K - nodeP K * X)
    simp [nodeP]
  · change (aeval (0 : K) : Pol →ₐ[K] K) (X ^ 2) =
      (1 : K) * aeval (0 : K) (nodeP K * X)
    simp [nodeP]
  · change (aeval (0 : K) : Pol →ₐ[K] K) ((1 + X)^3) =
      (1 : K) * aeval (0 : K) (1 : Pol)
    simp

private lemma curve_surjective : Function.Surjective projQ.toImage := by
  intro x
  by_cases h : x ∈ Set.range torInCurve
  · obtain ⟨y, rfl⟩ := h
    exact ⟨Spec.map (CommRingCat.ofHom polyToTor.toRingHom) y, by
      rw [← Scheme.Hom.comp_apply, forward_lift_tor]⟩
  · obtain ⟨y, rfl⟩ := (curve_cover x).resolve_left h
    have hp : nodeParameter K ∈ y.asIdeal := by
      change y ∉ nodeInCurve ⁻¹' Set.range torInCurve at h
      rw [node_preimage_tor] at h
      exact not_not.mp h
    let z : Base := ⟨⊥, Ideal.bot_prime⟩
    have hz : Spec.map (CommRingCat.ofHom (nodeEvalZero K).toRingHom) z = y := by
      apply PrimeSpectrum.ext
      change Ideal.comap (nodeEvalZero K).toRingHom ⊥ = y.asIdeal
      exact (nodePrime_eq K y hp).symm
    refine ⟨Spec.map (CommRingCat.ofHom (aeval (0 : K) : Pol →ₐ[K] K).toRingHom) z, ?_⟩
    change (Spec.map (CommRingCat.ofHom (aeval (0 : K) : Pol →ₐ[K] K).toRingHom) ≫ projQ.toImage) z = nodeInCurve y
    rw [forward_eval_zero, Scheme.Hom.comp_apply, hz]

private abbrev overSpec (R : Type) [CommRing R] [Algebra K R] : ComplexScheme :=
  (Spec (CommRingCat.of R)).asOver Base

private def specAlg {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (g : R →ₐ[K] S) : overSpec S ⟶ overSpec R :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact g.comp_algebraMap)


private abbrev torInv := LaurentPolynomial.invert (R := K)

private def invertGm : Gm ⟶ Gm :=
  specAlg torInv.toAlgHom

private lemma reverseCoord_scale :
    (fun i ↦ polyToTor (reverseCoordinates i)) =
      fun i ↦ ((torUnit ^ 2 : Torˣ) : Tor) * torInv (torCoordinates i) := by
  have h : (LaurentPolynomial.T (1 : ℤ) : Tor) * LaurentPolynomial.T (-1) = 1 :=
    torUnit.val_inv
  funext i
  fin_cases i
  · change polyToTor (X ^ 2) = LaurentPolynomial.T (1 : ℤ) ^ 2 * torInv 1
    rw [map_pow, polyToTor_X, map_one, mul_one]
  · change polyToTor X = LaurentPolynomial.T (1 : ℤ) ^ 2 * torInv (LaurentPolynomial.T 1)
    rw [polyToTor_X, LaurentPolynomial.invert_T, pow_two, mul_assoc, h, mul_one]
  · change polyToTor ((1 + X) ^ 3) = LaurentPolynomial.T (1 : ℤ) ^ 2 *
      torInv ((1 + LaurentPolynomial.T 1) ^ 3 * LaurentPolynomial.T (-1))
    simp only [map_pow, map_add, map_one, polyToTor_X, map_mul, LaurentPolynomial.invert_T,
      neg_neg]
    have e : ((LaurentPolynomial.T (1 : ℤ) : Tor) *
        (1 + LaurentPolynomial.T (-1))) = 1 + LaurentPolynomial.T 1 := by
      rw [mul_add, mul_one, h, add_comm]
    rw [← e, mul_pow]
    ring

private lemma reverse_tor :
    Spec.map (CommRingCat.ofHom polyToTor.toRingHom) ≫ reverseProjective.left =
      invertGm.left ≫ torChartMap ≫ planeChartι 0 :=
  affineToProjective_factor_chart reverseCoordinates
    (span_nodal_coordinates _ ⟨1, rfl⟩ ⟨2, rfl⟩) polyToTor torCoordinates torInv.toAlgHom (torUnit ^ 2)
    reverseCoord_scale (planeVar_mem 0) Nat.zero_lt_one torCoord_unit

private local instance : IsDominant (Spec.map (CommRingCat.ofHom polyToTor.toRingHom)) :=
  spec_dominant _ Polynomial.toLaurent_injective

private def reverseToCurve : PolySpec ⟶ curve :=
  factor_of_dense (Spec.map (CommRingCat.ofHom polyToTor.toRingHom))
    projQ.imageι reverseProjective.left (invertGm.left ≫ torInCurve) (by
      erw [Category.assoc, torInPlane]
      exact reverse_tor)

private lemma reverseInPlane : reverseToCurve ≫ projQ.imageι = reverseProjective.left :=
  factor_of_dense_fac ..

private def liftToCurve : PolySpec.asOver Base ⟶ nodalScheme :=
  Over.homMk projQ.toImage (by
    change projQ.toImage ≫ projQ.imageι ≫ (projectiveSpace 2).hom = _
    erw [Scheme.Hom.toImage_imageι_assoc]
    exact Over.w forwardProjective)

private def reverseLiftToCurve : PolySpec.asOver Base ⟶ nodalScheme :=
  Over.homMk reverseToCurve (by
    change reverseToCurve ≫ projQ.imageι ≫ (projectiveSpace 2).hom = _
    erw [← Category.assoc, reverseInPlane]
    exact Over.w reverseProjective)

private abbrev affineLineToPoly : AffineLine ⟶ PolySpec.asOver Base :=
  specAlg (Polynomial.toFinsuppIsoAlg K).toAlgHom

private abbrev torToPoly : Gm ⟶ PolySpec.asOver Base :=
  specAlg polyToTor

private lemma inclusion_poly : unitsInLine ≫ affineLineToPoly = torToPoly := by
  ext1
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change ((AddMonoidAlgebra.mapDomainAlgHom K K Int.ofNatHom).comp
    (Polynomial.toFinsuppIsoAlg K).toAlgHom).toRingHom = polyToTor.toRingHom
  rfl

private def nodalForward : AffineLine ⟶ nodalScheme := affineLineToPoly ≫ liftToCurve
private def nodalReverse : AffineLine ⟶ nodalScheme := affineLineToPoly ≫ reverseLiftToCurve
private def nodalOpen : Gm ⟶ nodalScheme := torToPoly ≫ liftToCurve

private lemma nodalOpen_left : nodalOpen.left = torInCurve := forward_lift_tor

private def zeroPoly : Base.asOver Base ⟶ PolySpec.asOver Base :=
  specAlg (aeval (0 : K))

private def polyToLine : PolySpec.asOver Base ⟶ AffineLine :=
  specAlg (Polynomial.toFinsuppIsoAlg K).symm.toAlgHom

private lemma polyToLine_comp : polyToLine ≫ affineLineToPoly = 𝟙 _ := by
  ext1
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro f
  exact (Polynomial.toFinsuppIsoAlg K).symm_apply_apply f

private def nodalZero : 𝟙_ ComplexScheme ⟶ AffineLine :=
  (show 𝟙_ ComplexScheme ⟶ Base.asOver Base from
    Over.homMk (𝟙 Base) (by change 𝟙 Base ≫ Spec.map (𝟙 _) = 𝟙 Base; simp)) ≫ zeroPoly ≫ polyToLine

private def nodalA : 𝟙_ ComplexScheme ⟶ nodalScheme := nodalZero ≫ nodalForward
private def nodalB : 𝟙_ ComplexScheme ⟶ nodalScheme := η[Gm] ≫ nodalOpen

private lemma reverse_eval_zero :
    Spec.map (CommRingCat.ofHom (aeval (0 : K) : Pol →ₐ[K] K).toRingHom) ≫ reverseToCurve =
      Spec.map (CommRingCat.ofHom (nodeEvalZero K).toRingHom) ≫ nodeInCurve := by
  rw [← cancel_mono projQ.imageι, Category.assoc, Category.assoc, reverseInPlane,
    nodeInPlane]
  apply affineToProjective_factor_chart reverseCoordinates _ (aeval (0 : K))
    nodeCoordinates (nodeEvalZero K) 1 _ (planeVar_mem 2) Nat.zero_lt_one nodeCoord_unit
  funext i
  fin_cases i
  · change (aeval (0 : K) : Pol →ₐ[K] K) (X ^ 2) =
      (1 : K) * aeval (0 : K) (nodeP K - nodeP K * X)
    simp [nodeP]
  · change (aeval (0 : K) : Pol →ₐ[K] K) X =
      (1 : K) * aeval (0 : K) (nodeP K * X)
    simp [nodeP]
  · change (aeval (0 : K) : Pol →ₐ[K] K) ((1 + X)^3) =
      (1 : K) * aeval (0 : K) (1 : Pol)
    simp

private lemma nodalReverse_zero : nodalZero ≫ nodalReverse = nodalA := by
  unfold nodalA nodalForward nodalReverse nodalZero
  simp only [Category.assoc, reassoc_of% polyToLine_comp, Category.id_comp]
  ext1
  simp only [Over.comp_left, Category.assoc]
  exact congrArg (fun f : Base ⟶ curve ↦ (𝟙 Base) ≫ f)
    (reverse_eval_zero.trans forward_eval_zero.symm)

private lemma nodalForward_surjective : Function.Surjective nodalForward.left := by
  refine curve_surjective.comp ?_
  have h : IsIso affineLineToPoly.left := by
    change IsIso (Spec.map (Polynomial.toFinsuppIso K).toCommRingCatIso.hom)
    infer_instance
  exact affineLineToPoly.left.homeomorph.surjective

private lemma nodalA_left : nodalA.left =
    Spec.map (CommRingCat.ofHom (nodeEvalZero K).toRingHom) ≫ nodeInCurve := by
  unfold nodalA nodalZero nodalForward
  simp only [Category.assoc, reassoc_of% polyToLine_comp, Over.comp_left]
  change 𝟙 Base ≫ zeroPoly.left ≫ projQ.toImage = _
  rw [Category.id_comp]
  exact forward_eval_zero

private lemma nodalA_ne_B : nodalA ≠ nodalB := by
  intro h
  let z : PrimeSpectrum K := ⟨⊥, Ideal.bot_prime⟩
  have hb : nodalB.left z ∈ Set.range torInCurve := by
    exact ⟨(η[Gm]).left z, by
      change torInCurve ((η[Gm]).left z) = _
      rw [← nodalOpen_left]
      rfl⟩
  rw [← h] at hb
  erw [nodalA_left, Scheme.Hom.comp_apply] at hb
  change Spec.map (CommRingCat.ofHom (nodeEvalZero K).toRingHom) z ∈
    nodeInCurve ⁻¹' Set.range torInCurve at hb
  rw [node_preimage_tor] at hb
  apply hb
  change nodeEvalZero K (nodeParameter K) ∈ (⊥ : Ideal K)
  simp [nodeEvalZero, nodeParameter, nodeP]

private noncomputable def actionD {R : Type*} [CommRing R] (s : Rˣ) : nodeRing R :=
  algebraMap R (nodeRing R) (s : R) +
    algebraMap R (nodeRing R) ((s : R) - 1) ^ 2 * nodeParameter R

private noncomputable def actionE {R : Type*} [CommRing R] (s : Rˣ) : R[X] :=
  C (s : R) + (1 - C (s : R)) * X

private noncomputable def actionP {R : Type*} [CommRing R] (s : Rˣ) : nodeRing R :=
  ⟨C (s : R) * nodeP R * actionE s ^ 2, (mem_nodeRing _).mpr (by simp [nodeP])⟩

private noncomputable def actionB {R : Type*} [CommRing R] (s : Rˣ) : nodeRing R :=
  ⟨C (s : R) ^ 2 * nodeP R * X * actionE s ^ 3, (mem_nodeRing _).mpr (by simp [nodeP])⟩

noncomputable section Action

variable {R : Type*} [CommRing R] (s : Rˣ)

private abbrev actionLocal := Localization.Away (actionD s)
private abbrev actionPoly := Localization.Away ((nodeRing R).val (actionD s))
private abbrev actionPolyI := algebraMap R[X] (actionPoly s)
private abbrev actionI := algebraMap (nodeRing R) (actionLocal s)
private abbrev actionJ : actionLocal s := IsLocalization.Away.invSelf (actionD s)
private abbrev actionPolyJ : actionPoly s :=
  IsLocalization.Away.invSelf ((nodeRing R).val (actionD s))

private noncomputable def actionInclude : actionLocal s →ₐ[R] actionPoly s :=
  IsLocalization.Away.mapₐ _ _ (nodeRing R).val (actionD s)

private lemma actionInclude_injective : Function.Injective (actionInclude s) :=
  IsLocalization.Away.mapₐ_injective_of_injective (actionD s)
    (show Function.Injective (nodeRing R).val from Subtype.val_injective)

private lemma actionInclude_I (z : nodeRing R) :
    actionInclude s (actionI s z) = actionPolyI s z.val := by
  simp only [actionInclude, IsLocalization.Away.mapₐ_apply, IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

private lemma actionInclude_J : actionInclude s (actionJ s) = actionPolyJ s := by
  have h := congrArg (actionInclude s) (IsLocalization.Away.mul_invSelf (S := actionLocal s) (actionD s))
  rw [map_mul, map_one, actionInclude_I] at h
  exact (IsUnit.mul_left_cancel (IsLocalization.Away.algebraMap_isUnit
      (S := actionPoly s) ((nodeRing R).val (actionD s)))) (h.trans (IsLocalization.Away.mul_invSelf ((nodeRing R).val (actionD s))).symm)

private abbrev actionW : actionPoly s :=
  actionPolyI s (C (s : R) * X * actionE s) * actionPolyJ s

private lemma one_sub_actionW :
    1 - actionW s = actionPolyI s ((1 - X) * actionE s) * actionPolyJ s := by
  have e : (actionD s).val = C (s : R) * X * actionE s + (1 - X) * actionE s := by
    change C (s : R) + C ((s : R) - 1) ^ 2 * nodeP R = _
    simp only [actionE, nodeP, map_sub, map_one]
    ring
  have h := IsLocalization.Away.mul_invSelf (S := actionPoly s) ((nodeRing R).val (actionD s))
  change actionPolyI s (actionD s).val * actionPolyJ s = 1 at h
  have he := congrArg (actionPolyI s) e
  rw [he, map_add, add_mul] at h
  linear_combination -h

private noncomputable def actionEvaluate : nodeRing R →ₐ[R] actionPoly s :=
  (aeval (actionW s)).comp (nodeRing R).val

private lemma actionEvaluate_P :
    actionEvaluate s (nodeParameter R) = actionInclude s
      (actionI s (actionP s) * actionJ s ^ 2) := by
  change aeval (R := R) (actionW s) (X * (1 - X)) = _
  rw [map_mul, map_sub, map_one, aeval_X, one_sub_actionW, map_mul (actionInclude s),
    map_pow (actionInclude s), actionInclude_I, actionInclude_J]
  change _ = actionPolyI s (C (s : R) * nodeP R * actionE s ^ 2) * actionPolyJ s ^ 2
  simp only [actionW, nodeP, map_mul, map_pow]
  ring

private lemma actionEvaluate_B :
    actionEvaluate s (nodeMoment R) = actionInclude s
      (actionI s (actionB s) * actionJ s ^ 3) := by
  have h : actionEvaluate s (nodeMoment R) = actionEvaluate s (nodeParameter R) * actionW s := by
    change aeval (R := R) (actionW s) (nodeP R * X) =
      aeval (R := R) (actionW s) (nodeP R) * actionW s
    rw [map_mul, aeval_X]
  simp only [h, actionEvaluate_P, map_mul (actionInclude s), map_pow (actionInclude s),
    actionInclude_I, actionInclude_J]
  change _ = actionPolyI s (C (s : R) ^ 2 * nodeP R * X * actionE s ^ 3) * actionPolyJ s ^ 3
  simp only [actionP, actionW, map_mul, map_pow]
  ring

private lemma actionEvaluate_range (f : nodeRing R) :
    actionEvaluate s f ∈ (actionInclude s).range := by
  let C : Subalgebra R R[X] :=
    ((actionInclude s).range.comap (aeval (actionW s)))
  have hC : nodeRing R ≤ C := by
    rw [nodeRing_adjoin]
    apply Algebra.adjoin_le
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨_, (actionEvaluate_P s).symm⟩
    · exact ⟨_, (actionEvaluate_B s).symm⟩
  exact hC f.property

private noncomputable def actionOnNode : nodeRing R →ₐ[R] actionLocal s :=
  (AlgEquiv.ofInjective (actionInclude s) (actionInclude_injective s)).symm.toAlgHom.comp
    ((actionEvaluate s).codRestrict _ (actionEvaluate_range s))

private lemma actionOnNode_include (f : nodeRing R) :
    actionInclude s (actionOnNode s f) = actionEvaluate s f := by
  change ((AlgEquiv.ofInjective (actionInclude s) (actionInclude_injective s))
    ((AlgEquiv.ofInjective (actionInclude s) (actionInclude_injective s)).symm
      ((actionEvaluate s).codRestrict _ (actionEvaluate_range s) f))).val = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

private lemma actionOnNode_parameter :
    actionOnNode s (nodeParameter R) = actionI s (actionP s) * actionJ s ^ 2 := by
  apply actionInclude_injective s
  rw [actionOnNode_include, actionEvaluate_P]

private lemma actionOnNode_moment :
    actionOnNode s (nodeMoment R) = actionI s (actionB s) * actionJ s ^ 3 := by
  apply actionInclude_injective s
  rw [actionOnNode_include, actionEvaluate_B]

end Action


private lemma whisker_pullback (A : ComplexScheme) {X Y : ComplexScheme} (f : X ⟶ Y) :
    IsPullback (snd A X).left (A ◁ f).left f.left (snd A Y).left := by
  have h : IsPullback (snd A X) (A ◁ f) f (snd A Y) := by
    refine ⟨⟨(whiskerLeft_snd A f).symm⟩, ⟨?_⟩⟩
    apply PullbackCone.isLimitAux'
    intro s
    refine ⟨lift (s.snd ≫ fst A Y) s.fst, ?_, ?_, ?_⟩
    · exact lift_snd _ _
    · apply CartesianMonoidalCategory.hom_ext
      · exact (Category.assoc _ _ _).trans
          ((congrArg (fun k ↦ lift (s.snd ≫ fst A Y) s.fst ≫ k) (whiskerLeft_fst A f)).trans
            (lift_fst _ _))
      · exact (Category.assoc _ _ _).trans
          ((congrArg (fun k ↦ lift (s.snd ≫ fst A Y) s.fst ≫ k) (whiskerLeft_snd A f)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (fun k ↦ k ≫ f) (lift_snd _ _)).trans s.condition)))
    · intro m h₁ h₂
      change m ≫ snd A X = s.fst at h₁
      change m ≫ (A ◁ f) = s.snd at h₂
      apply CartesianMonoidalCategory.hom_ext
      · exact (congrArg (fun k : A ⊗ X ⟶ A ↦ m ≫ k) (whiskerLeft_fst A f).symm).trans
          ((Category.assoc m (A ◁ f) (fst A Y)).symm.trans
            ((congrArg (fun k : s.pt ⟶ A ⊗ Y ↦ k ≫ fst A Y) h₂).trans (lift_fst _ _).symm))
      · exact h₁.trans (lift_snd _ _).symm
  exact h.map (Over.forget Base)

private lemma whisker_open (A : ComplexScheme) {X Y : ComplexScheme}
    (f : X ⟶ Y) [IsOpenImmersion f.left] : IsOpenImmersion (A ◁ f).left :=
  MorphismProperty.of_isPullback (whisker_pullback A f) inferInstance

private lemma range_whisker (A : ComplexScheme) {X Y : ComplexScheme}
    (f : X ⟶ Y) [IsOpenImmersion f.left] :
    Set.range (A ◁ f).left = (snd A Y).left ⁻¹' Set.range f.left := by
  let e := (whisker_pullback A f).isoPullback
  rw [← show e.hom ≫ pullback.snd _ _ = (A ◁ f).left from
    (whisker_pullback A f).isoPullback_hom_snd]
  rw [show Set.range (e.hom ≫ pullback.snd f.left (snd A Y).left) =
    pullback.snd f.left (snd A Y).left '' Set.range e.hom from
      Set.range_comp (pullback.snd f.left (snd A Y).left) e.hom]
  rw [Set.range_eq_univ.mpr (show Function.Surjective e.hom from e.hom.homeomorph.surjective),
    Set.image_univ, IsOpenImmersion.range_pullbackSnd]
  rfl

private lemma specAlg_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] (f : R →ₐ[K] S) (g : S →ₐ[K] T) :
    specAlg (g.comp f) = specAlg g ≫ specAlg f := by
  ext1
  exact Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)

private def nodeOver : overSpec (nodeRing K) ⟶ nodalScheme :=
  Over.homMk (U := overSpec (nodeRing K)) (V := nodalScheme) nodeInCurve (by
    have hw : nodeInCurve ≫ nodalScheme.hom = (overSpec (nodeRing K)).hom := by
      refine ext_of_isDominant
        (Spec.map (CommRingCat.ofHom nodeToFiniteNode.toRingHom)) ?_
      erw [← Category.assoc, ← forward_lift_node, Category.assoc]
      change (specAlg shiftAlg).left ≫ liftToCurve.left ≫ nodalScheme.hom =
        (specAlg nodeToFiniteNode).left ≫ (overSpec (nodeRing K)).hom
      rw [Over.w liftToCurve]
      exact (Over.w (specAlg shiftAlg)).trans (Over.w (specAlg nodeToFiniteNode)).symm
    exact hw)

private local instance : IsOpenImmersion nodeOver.left :=
  inferInstanceAs (IsOpenImmersion nodeInCurve)

private abbrev actionRing := nodeRing Tor
private abbrev actionDom := overSpec (actionLocal torUnit)
private abbrev actionAffine := overSpec actionRing

private def actionProdIso : actionAffine.left ≅ (Gm ⊗ overSpec (nodeRing K)).left :=
  Scheme.Spec.mapIso (nodeRingBaseChange K Tor).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso K Tor (nodeRing K)).symm

private def actionAffineMap : actionAffine.left ⟶ (Gm ⊗ nodalScheme).left :=
  actionProdIso.hom ≫ (Gm ◁ nodeOver).left

private def actionLocalize : actionDom ⟶ actionAffine :=
  specAlg (IsScalarTower.toAlgHom K actionRing (actionLocal torUnit))

private def actionNodeIn : actionDom.left ⟶ (Gm ⊗ nodalScheme).left :=
  actionLocalize.left ≫ actionAffineMap

private def actionTorusIn : (Gm ⊗ Gm).left ⟶ (Gm ⊗ nodalScheme).left := (Gm ◁ nodalOpen).left

private def actionNodeOut : actionDom ⟶ nodalScheme :=
  specAlg (((actionOnNode torUnit).restrictScalars K).comp (nodeRingMap K Tor)) ≫ nodeOver

private def actionTorusOut : Gm ⊗ Gm ⟶ nodalScheme := μ[Gm] ≫ nodalOpen

private local instance : IsOpenImmersion (Gm ◁ nodeOver).left :=
  whisker_open Gm nodeOver

private local instance : IsOpenImmersion nodalOpen.left := nodalOpen_left.symm ▸ (inferInstance : IsOpenImmersion torInCurve)

private local instance : IsOpenImmersion actionTorusIn := whisker_open Gm nodalOpen

private local instance : IsOpenImmersion actionAffineMap := by
  unfold actionAffineMap
  infer_instance

set_option maxHeartbeats 800000 in
private local instance : IsOpenImmersion actionLocalize.left :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of actionRing) (actionD torUnit)

private local instance : IsOpenImmersion actionNodeIn := by
  exact IsOpenImmersion.comp actionLocalize.left actionAffineMap

private lemma actionAffine_snd :
    actionProdIso.hom ≫ (snd Gm (overSpec (nodeRing K))).left = (specAlg (nodeRingMap K Tor)).left := by
  change (Spec.map (CommRingCat.ofHom (nodeRingBaseChange K Tor).toAlgHom.toRingHom) ≫
    (pullbackSpecIso K Tor (nodeRing K)).inv) ≫
    pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K Tor)))
      (Spec.map (CommRingCat.ofHom (algebraMap K (nodeRing K)))) = _
  rw [Category.assoc, pullbackSpecIso_inv_snd]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext1 z
  exact one_smul Tor (nodeRingMap K Tor z)

private lemma actionAffine_fst :
    actionProdIso.hom ≫ (fst Gm (overSpec (nodeRing K))).left =
      (specAlg (IsScalarTower.toAlgHom K Tor actionRing)).left := by
  change (Spec.map (CommRingCat.ofHom (nodeRingBaseChange K Tor).toAlgHom.toRingHom) ≫
    (pullbackSpecIso K Tor (nodeRing K)).inv) ≫
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K Tor)))
      (Spec.map (CommRingCat.ofHom (algebraMap K (nodeRing K)))) = _
  rw [Category.assoc, pullbackSpecIso_inv_fst']
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (nodeRingBaseChange K Tor).toAlgHom.comp_algebraMap

private lemma actionNode_cover (x : (Gm ⊗ nodalScheme).left) :
    x ∈ Set.range actionTorusIn ∨ x ∈ Set.range actionNodeIn := by
  change x ∈ Set.range (Gm ◁ nodalOpen).left ∨ _
  rw [range_whisker, nodalOpen_left]
  by_cases h : (snd Gm nodalScheme).left x ∈ Set.range torInCurve
  · exact Or.inl h
  · right
    have hx : x ∈ Set.range (Gm ◁ nodeOver).left := by
      rw [range_whisker]
      exact (curve_cover _).resolve_left h
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨z, rfl⟩ := actionProdIso.hom.homeomorph.surjective y
    have hz : nodeParameter Tor ∈ z.asIdeal := by
      have he : (Gm ◁ nodeOver).left ≫ (snd Gm nodalScheme).left =
          (snd Gm (overSpec (nodeRing K))).left ≫ nodeInCurve :=
        congrArg (fun f : Gm ⊗ overSpec (nodeRing K) ⟶ nodalScheme ↦ f.left)
          (whiskerLeft_snd Gm nodeOver)
      have he' : actionProdIso.hom ≫ ((Gm ◁ nodeOver).left ≫ (snd Gm nodalScheme).left) =
          (specAlg (nodeRingMap K Tor)).left ≫ nodeInCurve := by
        erw [he, ← Category.assoc, actionAffine_snd]; rfl
      have ht := congrArg (fun f : actionAffine.left ⟶ curve ↦ f z) he'
      change (snd Gm nodalScheme).left ((Gm ◁ nodeOver).left (actionProdIso.hom z)) =
        nodeInCurve ((specAlg (nodeRingMap K Tor)).left z) at ht
      have hn : (specAlg (nodeRingMap K Tor)).left z ∉
          nodeInCurve ⁻¹' Set.range torInCurve := by
        intro hm
        exact h (ht ▸ hm)
      rw [node_preimage_tor] at hn
      have he : nodeRingMap K Tor (nodeParameter K) = nodeParameter Tor := by
        apply Subtype.coe_injective
        change aeval (R := K) (X : Tor[X]) (nodeP K) = nodeP Tor
        simp [nodeP]
      exact he ▸ Classical.not_not.mp hn
    have hf : actionD torUnit ∉ z.asIdeal := by
      intro he
      have ht := z.asIdeal.sub_mem he (z.asIdeal.mul_mem_left
        (algebraMap Tor actionRing ((torUnit : Tor) - 1) ^ 2) hz)
      change _ + _ - _ ∈ z.asIdeal at ht
      rw [add_sub_cancel_right] at ht
      exact z.isPrime.ne_top (z.asIdeal.eq_top_of_isUnit_mem ht (torUnit.isUnit.map (algebraMap Tor actionRing)))
    have hpre : z ∈ Set.range actionLocalize.left := by
      change z ∈ Set.range (PrimeSpectrum.comap (algebraMap actionRing (actionLocal torUnit)))
      rw [PrimeSpectrum.localization_away_comap_range (actionLocal torUnit) (actionD torUnit)]
      exact hf
    obtain ⟨w, hw⟩ := hpre
    exact ⟨w, by rw [actionNodeIn, Scheme.Hom.comp_apply, hw]; rfl⟩


private def nodeAt {R : Type} [CommRing R] [Algebra K R] (u : R) : nodeRing K →ₐ[K] R :=
  (aeval u).comp (nodeRing K).val

private def torAt {R : Type} [CommRing R] [Algebra K R] (t : Rˣ) : Tor →ₐ[K] R where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap K R) t
  commutes' := LaurentPolynomial.eval₂_C _ _

private lemma torAt_T {R : Type} [CommRing R] [Algebra K R] (t : Rˣ) (n : ℤ) :
    torAt t (LaurentPolynomial.T n) = ↑(t ^ n) :=
  LaurentPolynomial.eval₂_T _ _ _

private lemma compare_node_torus {R : Type} [CommRing R] [Algebra K R]
    (u v : Rˣ) (hv : (u : R) + v = 1) :
    specAlg (nodeAt (u : R)) ≫ nodeOver = specAlg (torAt (u / v)) ≫ nodalOpen := by
  ext1
  change (specAlg (nodeAt (u : R))).left ≫ nodeInCurve =
    (specAlg (torAt (u / v))).left ≫ nodalOpen.left
  rw [nodalOpen_left]
  apply (cancel_mono projQ.imageι).mp
  change (Spec.map (CommRingCat.ofHom (nodeAt (u : R)).toRingHom) ≫ nodeInCurve) ≫ projQ.imageι =
    (Spec.map (CommRingCat.ofHom (torAt (u / v)).toRingHom) ≫ torInCurve) ≫ projQ.imageι
  rw [Category.assoc, Category.assoc, nodeInPlane, torInPlane]
  let t : Rˣ := u / v
  let r : Pol →ₐ[K] R := aeval (t : R)
  have htu : (t : R) * (v : R) = u := by
    simp [t, div_eq_mul_inv, mul_assoc]
  have hv' : 1 - (u : R) = v := by linear_combination -hv
  have htv : (1 + (t : R)) = ↑v⁻¹ := by
    apply v.isUnit.mul_right_cancel
    rw [add_mul, one_mul, htu, add_comm, hv, Units.inv_mul]
  have hn : (fun i ↦ r (forwardCoordinates i)) =
      fun i ↦ (((v⁻¹)^3 : Rˣ) : R) * nodeAt (u : R) (nodeCoordinates i) := by
    have h := v.inv_val
    change ↑v⁻¹ * (v : R) = 1 at h
    have ht : (t : R) = (u : R) * ↑v⁻¹ := by simp [t, div_eq_mul_inv]
    have h₀ : nodeAt (u : R) (nodeCoordinates 0) = (u : R) * (v : R)^2 := by
      change aeval (u : R) (nodeP K - nodeP K * X) = _
      simp only [nodeP, map_mul, map_sub, map_one, aeval_X, hv']
      linear_combination -(u : R) * (v : R) * hv
    have h₁ : nodeAt (u : R) (nodeCoordinates 1) = (u : R)^2 * (v : R) := by
      change aeval (u : R) (nodeP K * X) = _
      simp only [nodeP, map_mul, map_sub, map_one, aeval_X, hv']
      ring
    funext i
    fin_cases i
    · change r X = (↑v⁻¹ : R)^3 * nodeAt (u : R) (nodeCoordinates 0)
      rw [aeval_X, ht, h₀]
      linear_combination -(u : R) * (↑v⁻¹ : R) * (1 + (↑v⁻¹ : R) * (v : R)) * h
    · change r (X ^ 2) = (↑v⁻¹ : R)^3 * nodeAt (u : R) (nodeCoordinates 1)
      rw [map_pow, aeval_X, ht, h₁]
      linear_combination -((u : R)^2 * (↑v⁻¹ : R)^2) * h
    · change r ((1 + X) ^ 3) = (↑v⁻¹ : R)^3 * nodeAt (u : R) 1
      rw [map_pow, map_add, map_one, aeval_X, htv, map_one, mul_one]
  have ht : (fun i ↦ r (forwardCoordinates i)) =
      fun i ↦ (t : R) * torAt t (torCoordinates i) := by
    funext i
    fin_cases i
    · change r X = (t : R) * torAt t 1
      rw [aeval_X, map_one, mul_one]
    · change r (X ^ 2) = (t : R) * torAt t (LaurentPolynomial.T 1)
      rw [map_pow, aeval_X, torAt_T, zpow_one, pow_two]
    · change r ((1 + X) ^ 3) = (t : R) *
        torAt t ((1 + LaurentPolynomial.T 1) ^ 3 * LaurentPolynomial.T (-1))
      simp only [map_pow, map_add, map_one, map_mul, torAt_T, zpow_one, zpow_neg_one]
      rw [aeval_X]
      have h := t.val_inv
      change (t : R) * ↑t⁻¹ = 1 at h
      linear_combination -((1 + (t : R)) ^ 3) * h
  exact (affineToProjective_factor_chart forwardCoordinates
    (span_nodal_coordinates _ ⟨0, rfl⟩ ⟨2, rfl⟩) r nodeCoordinates (nodeAt (u : R))
    (v⁻¹ ^ 3) hn (planeVar_mem 2) Nat.zero_lt_one nodeCoord_unit).symm.trans
    (affineToProjective_factor_chart forwardCoordinates
      (span_nodal_coordinates _ ⟨0, rfl⟩ ⟨2, rfl⟩) r torCoordinates (torAt t)
      t ht (planeVar_mem 0) Nat.zero_lt_one torCoord_unit)

open scoped TensorProduct

private lemma torAt_mul {R : Type} [CommRing R] [Algebra K R] (s t : Rˣ) :
    lift (specAlg (torAt s)) (specAlg (torAt t)) ≫ μ[Gm] = specAlg (torAt (s * t)) := by
  let g := Algebra.TensorProduct.lift (torAt s) (torAt t) (fun _ _ ↦ Commute.all _ _)
  have he : (lift (specAlg (torAt s)) (specAlg (torAt t))).left ≫
      (pullbackSpecIso K Tor Tor).hom = Spec.map (CommRingCat.ofHom g.toRingHom) := by
    erw [← cancel_mono (pullbackSpecIso K Tor Tor).inv, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    apply pullback.hom_ext
    · change _ ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K Tor)))
          (Spec.map (CommRingCat.ofHom (algebraMap K Tor))) =
        Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (pullbackSpecIso K Tor Tor).inv ≫
          pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K Tor)))
            (Spec.map (CommRingCat.ofHom (algebraMap K Tor)))
      rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
      have h := congrArg (fun f : overSpec R ⟶ Gm ↦ f.left)
        (lift_fst (specAlg (torAt s)) (specAlg (torAt t)))
      change _ ≫ pullback.fst _ _ = _ at h
      erw [h]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      change torAt s r = g (r ⊗ₜ[K] (1 : Tor))
      simp [g, Algebra.TensorProduct.lift_tmul]
    · change _ ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K Tor)))
          (Spec.map (CommRingCat.ofHom (algebraMap K Tor))) =
        Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (pullbackSpecIso K Tor Tor).inv ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K Tor)))
            (Spec.map (CommRingCat.ofHom (algebraMap K Tor)))
      rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
      have h := congrArg (fun f : overSpec R ⟶ Gm ↦ f.left)
        (lift_snd (specAlg (torAt s)) (specAlg (torAt t)))
      change _ ≫ pullback.snd _ _ = _ at h
      erw [h]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      change torAt t r = g ((1 : Tor) ⊗ₜ[K] r)
      simp [g, Algebra.TensorProduct.lift_tmul]
  ext1
  rw [Over.comp_left, mul_spec_asOver_spec_left]
  erw [← Category.assoc, he, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (g.comp (Bialgebra.comulAlgHom K Tor)).toRingHom = (torAt (s*t)).toRingHom
  congr 1
  apply AddMonoidAlgebra.algHom_ext
  · intro n
    change g (Coalgebra.comul (AddMonoidAlgebra.single n (1 : K))) = torAt (s * t) (LaurentPolynomial.T n)
    rw [AddMonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
    change (Algebra.TensorProduct.lift (torAt s) (torAt t) _) (_ ⊗ₜ[K] _) = _
    rw [Algebra.TensorProduct.lift_tmul]
    change torAt s (LaurentPolynomial.T n) * torAt t (LaurentPolynomial.T n) = _
    rw [torAt_T, torAt_T, torAt_T, mul_zpow]
    rfl
  · ext


private abbrev ActionFunctionField := FractionRing Tor[X]

private abbrev actionPolyDenominator : Tor[X] := (nodeRing Tor).val (actionD torUnit)

private def actionFunction (r : Tor[X]) : ActionFunctionField :=
  algebraMap Tor[X] ActionFunctionField r

private lemma actionFunction_injective : Function.Injective actionFunction :=
  IsFractionRing.injective Tor[X] ActionFunctionField

private lemma actionD_ne_zero : actionPolyDenominator ≠ 0 := by
  intro h
  have he := congrArg (fun f : Tor[X] ↦ f.eval 0) h
  have he' : (C (torUnit : Tor) + C ((torUnit : Tor) - 1)^2 * nodeP Tor).eval 0 =
      (0 : Tor[X]).eval 0 := he
  simp only [eval_add, eval_C, eval_mul, eval_pow, nodeP, eval_X, eval_sub, eval_one,
    zero_mul, mul_zero, add_zero, eval_zero] at he'
  exact torUnit.ne_zero he'

private lemma actionD_function_unit : IsUnit (actionFunction actionPolyDenominator) :=
  isUnit_iff_ne_zero.mpr fun h ↦ actionD_ne_zero (actionFunction_injective
    (h.trans (map_zero (algebraMap Tor[X] ActionFunctionField)).symm))

private def actionPolyFunction : actionPoly torUnit →ₐ[Tor] ActionFunctionField where
  toRingHom := IsLocalization.Away.lift (S := actionPoly torUnit) (actionPolyDenominator) actionD_function_unit
  commutes' r := by
    change IsLocalization.Away.lift (S := actionPoly torUnit) (actionPolyDenominator) actionD_function_unit
      (algebraMap Tor[X] (actionPoly torUnit) (algebraMap Tor Tor[X] r)) = _
    exact (IsLocalization.Away.lift_eq (S := actionPoly torUnit) actionPolyDenominator
      actionD_function_unit (algebraMap Tor Tor[X] r)).trans
      (IsScalarTower.algebraMap_apply Tor Tor[X] ActionFunctionField r).symm

private lemma actionPolyFunction_I (r : Tor[X]) :
    actionPolyFunction (actionPolyI torUnit r) = actionFunction r :=
  IsLocalization.Away.lift_eq (S := actionPoly torUnit) (actionPolyDenominator) actionD_function_unit r

private lemma actionPolyFunction_injective : Function.Injective actionPolyFunction := by
  change Function.Injective (IsLocalization.Away.lift (S := actionPoly torUnit) (actionPolyDenominator) actionD_function_unit :
    actionPoly torUnit →+* ActionFunctionField)
  unfold IsLocalization.Away.lift
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  have h := IsLocalization.injective (actionPoly torUnit) (M := Submonoid.powers actionPolyDenominator)
    (powers_le_nonZeroDivisors_of_noZeroDivisors actionD_ne_zero)
  exact ⟨fun hxy ↦ congrArg actionFunction (h hxy),
    fun hxy ↦ congrArg (actionPolyI torUnit) (actionFunction_injective hxy)⟩

private def actionGenericAlg : actionLocal torUnit →ₐ[K] ActionFunctionField :=
  (actionPolyFunction.comp (actionInclude torUnit)).restrictScalars K

private def actionGeneric : overSpec ActionFunctionField ⟶ actionDom := specAlg actionGenericAlg

private local instance : IsDominant actionGeneric.left :=
  spec_dominant _ (actionPolyFunction_injective.comp (actionInclude_injective torUnit))

private local instance : IsReduced actionDom.left :=
  (affine_isReduced_iff _).mpr (isReduced_of_injective actionGenericAlg
    (actionPolyFunction_injective.comp (actionInclude_injective torUnit)))

private def genericU : ActionFunctionFieldˣ :=
  Units.mk0 (actionFunction X) (fun h ↦ X_ne_zero (actionFunction_injective
    (h.trans (map_zero (algebraMap Tor[X] ActionFunctionField)).symm)))

private def genericV : ActionFunctionFieldˣ :=
  Units.mk0 (actionFunction (1 - X)) (fun h ↦ by
    have he := actionFunction_injective
      (h.trans (map_zero (algebraMap Tor[X] ActionFunctionField)).symm)
    simpa using congrArg (fun f : Tor[X] ↦ f.eval 0) he)

private def genericS : ActionFunctionFieldˣ := Units.map (algebraMap Tor ActionFunctionField) torUnit

private lemma genericUV : (genericU : ActionFunctionField) + genericV = 1 := by
  change actionFunction X + actionFunction (1 - X) = 1
  change algebraMap _ _ X + algebraMap _ _ (1 - X) = (1 : ActionFunctionField)
  simp

private def genericDenom : ActionFunctionField := (genericS : ActionFunctionField) * genericU + genericV

private lemma genericD_eq :
    actionFunction actionPolyDenominator = actionFunction (actionE torUnit) * genericDenom := by
  change algebraMap Tor[X] ActionFunctionField
      (C (torUnit : Tor) + C ((torUnit : Tor) - 1)^2 * (X * (1 - X))) =
    algebraMap Tor[X] ActionFunctionField (C (torUnit : Tor) + (1 - C (torUnit : Tor)) * X) *
      (algebraMap Tor ActionFunctionField (torUnit : Tor) * algebraMap Tor[X] ActionFunctionField X +
        algebraMap Tor[X] ActionFunctionField (1 - X))
  rw [show algebraMap Tor ActionFunctionField (torUnit : Tor) =
      algebraMap Tor[X] ActionFunctionField (C (torUnit : Tor)) from
    IsScalarTower.algebraMap_apply Tor Tor[X] ActionFunctionField _]
  simp only [map_sub, map_one, map_mul, map_add, map_pow]
  ring

private def genericE : ActionFunctionFieldˣ :=
  Units.mk0 genericDenom (fun h ↦ by
    have he := actionD_function_unit.ne_zero
    rw [genericD_eq, h, mul_zero] at he
    exact he rfl)

private lemma genericActionW :
    actionPolyFunction (actionW torUnit) = ↑(genericS * genericU / genericE) := by
  rw [map_mul, actionPolyFunction_I]
  have hj := congrArg actionPolyFunction
    (IsLocalization.Away.mul_invSelf (S := actionPoly torUnit) actionPolyDenominator)
  rw [map_mul, map_one] at hj
  change actionPolyFunction (actionPolyI torUnit actionPolyDenominator) *
    actionPolyFunction (actionPolyJ torUnit) = 1 at hj
  rw [actionPolyFunction_I, genericD_eq] at hj
  have hcoeff : actionFunction (C (torUnit : Tor)) = (genericS : ActionFunctionField) :=
    (IsScalarTower.algebraMap_apply Tor Tor[X] ActionFunctionField _).symm
  simp only [actionFunction, map_mul] at *
  rw [show algebraMap Tor[X] ActionFunctionField (C (torUnit : Tor)) = ↑genericS from hcoeff]
  change ((genericS : ActionFunctionField) * (genericU : ActionFunctionField) *
    actionFunction (actionE torUnit)) * actionPolyFunction (actionPolyJ torUnit) =
      (genericS : ActionFunctionField) * (genericU : ActionFunctionField) / (genericE : ActionFunctionField)
  apply (eq_div_iff (Units.ne_zero _)).mpr
  change actionFunction (actionE torUnit) * (genericE : ActionFunctionField) *
    actionPolyFunction (actionPolyJ torUnit) = 1 at hj
  linear_combination ((genericS : ActionFunctionField) * (genericU : ActionFunctionField)) * hj

private lemma genericActionV :
    actionPolyFunction (1 - actionW torUnit) = ↑(genericV / genericE) := by
  rw [map_sub, map_one, genericActionW]
  change 1 - (genericS : ActionFunctionField) * genericU / genericE =
    (genericV : ActionFunctionField) / genericE
  have hE : (genericE : ActionFunctionField) = (genericS : ActionFunctionField) * genericU + genericV :=
    rfl
  field_simp [genericE.ne_zero]
  linear_combination hE

private lemma generic_scaled_uv :
    (↑(genericS * genericU / genericE) : ActionFunctionField) + ↑(genericV / genericE) = 1 := by
  rw [← genericActionW, ← genericActionV, ← map_add, add_sub_cancel, map_one]

private lemma generic_actionNode_output :
    actionGeneric ≫ actionNodeOut =
      specAlg (nodeAt (↑(genericS * genericU / genericE) : ActionFunctionField)) ≫ nodeOver := by
  unfold actionNodeOut actionGeneric
  rw [← Category.assoc, ← specAlg_comp]
  congr 2
  let f : Pol →ₐ[K] actionPoly torUnit :=
    ((aeval (actionW torUnit)).restrictScalars K).comp (aeval (X : Tor[X]))
  have hf : (actionPolyFunction.restrictScalars K).comp f =
      aeval (↑(genericS * genericU / genericE) : ActionFunctionField) := by
    apply Polynomial.algHom_ext
    change actionPolyFunction (aeval (actionW torUnit) (aeval (X : Tor[X]) X)) = _
    rw [aeval_X, aeval_X, aeval_X, genericActionW]
  ext z
  change actionPolyFunction (actionInclude torUnit
    (actionOnNode torUnit (nodeRingMap K Tor z))) = _
  rw [actionOnNode_include]
  exact DFunLike.congr_fun hf z.val

private lemma generic_actionNode_second :
    actionGeneric ≫ actionLocalize ≫ specAlg (nodeRingMap K Tor) =
      specAlg (nodeAt (genericU : ActionFunctionField)) := by
  unfold actionGeneric actionLocalize
  rw [← specAlg_comp, ← specAlg_comp]
  congr 1
  have h : (IsScalarTower.toAlgHom K Tor[X] ActionFunctionField).comp (aeval (X : Tor[X])) =
      aeval (genericU : ActionFunctionField) := by
    apply Polynomial.algHom_ext
    change actionFunction (aeval (X : Tor[X]) X) = _
    rw [aeval_X, aeval_X]
    rfl
  ext z
  change actionPolyFunction (actionInclude torUnit (actionI torUnit (nodeRingMap K Tor z))) = _
  rw [actionInclude_I, actionPolyFunction_I]
  exact DFunLike.congr_fun h z.val

set_option maxHeartbeats 500000 in
private lemma generic_actionNode_first :
    actionGeneric ≫ actionLocalize ≫ specAlg (IsScalarTower.toAlgHom K Tor actionRing) =
      specAlg (torAt genericS) := by
  unfold actionGeneric actionLocalize
  rw [← specAlg_comp, ← specAlg_comp]
  congr 1
  have h : (IsScalarTower.toAlgHom K Tor ActionFunctionField) = torAt genericS := by
    apply AddMonoidAlgebra.algHom_ext
    · intro n
      change algebraMap Tor ActionFunctionField (LaurentPolynomial.T n) =
        torAt genericS (LaurentPolynomial.T n)
      have hp (k : ℕ) : (↑(torUnit ^ k) : Tor) = LaurentPolynomial.T (k : ℤ) := by
        change (LaurentPolynomial.T 1 : Tor) ^ k = _
        rw [LaurentPolynomial.T_pow, mul_one]
      have hn (k : ℕ) : (↑(torUnit⁻¹ ^ k) : Tor) = LaurentPolynomial.T (-(k : ℤ)) := by
        change (LaurentPolynomial.T (-1) : Tor) ^ k = _
        rw [LaurentPolynomial.T_pow, mul_neg_one]
      have hz : (↑(torUnit ^ n) : Tor) = LaurentPolynomial.T n := by
        cases n with
        | ofNat k =>
          rw [show Int.ofNat k = (k : ℤ) from rfl, zpow_natCast]
          exact hp k
        | negSucc k =>
          rw [show Int.negSucc k = -(↑(k + 1) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow]
          exact hn (k + 1)
      rw [torAt_T, ← hz]
      change algebraMap Tor ActionFunctionField (↑(torUnit ^ n) : Tor) =
        (((Units.map (algebraMap Tor ActionFunctionField) torUnit) ^ n : ActionFunctionFieldˣ) : ActionFunctionField)
      rw [← map_zpow]
      rfl
    · ext
  rw [← h]
  apply AlgHom.ext
  intro z
  exact (actionPolyFunction.comp (actionInclude torUnit)).commutes z


private lemma actionAffineMap_fst :
    actionAffineMap ≫ (fst Gm nodalScheme).left =
      (specAlg (IsScalarTower.toAlgHom K Tor actionRing)).left := by
  have h : (Gm ◁ nodeOver).left ≫ (fst Gm nodalScheme).left =
      (fst Gm (overSpec (nodeRing K))).left :=
    congrArg (fun f : Gm ⊗ overSpec (nodeRing K) ⟶ Gm ↦ f.left) (whiskerLeft_fst Gm nodeOver)
  unfold actionAffineMap
  erw [Category.assoc, h, actionAffine_fst]

private lemma actionAffineMap_snd :
    actionAffineMap ≫ (snd Gm nodalScheme).left =
      (specAlg (nodeRingMap K Tor)).left ≫ nodeOver.left := by
  have h : (Gm ◁ nodeOver).left ≫ (snd Gm nodalScheme).left =
      (snd Gm (overSpec (nodeRing K))).left ≫ nodeOver.left :=
    congrArg (fun f : Gm ⊗ overSpec (nodeRing K) ⟶ nodalScheme ↦ f.left)
      (whiskerLeft_snd Gm nodeOver)
  unfold actionAffineMap
  erw [Category.assoc, h, ← Category.assoc, actionAffine_snd]

private def actionNodeOver : actionDom ⟶ Gm ⊗ nodalScheme :=
  Over.homMk actionNodeIn (by
    rw [← Over.w (fst Gm nodalScheme)]
    unfold actionNodeIn
    erw [Category.assoc, ← Category.assoc actionAffineMap, actionAffineMap_fst,
      Over.w (specAlg (IsScalarTower.toAlgHom K Tor actionRing)), Over.w actionLocalize])

private lemma actionNodeOver_fst :
    actionNodeOver ≫ fst Gm nodalScheme =
      actionLocalize ≫ specAlg (IsScalarTower.toAlgHom K Tor actionRing) := by
  ext1
  change (actionLocalize.left ≫ actionAffineMap) ≫ (fst Gm nodalScheme).left =
    actionLocalize.left ≫ (specAlg (IsScalarTower.toAlgHom K Tor actionRing)).left
  erw [Category.assoc, actionAffineMap_fst]

private lemma actionNodeOver_snd :
    actionNodeOver ≫ snd Gm nodalScheme =
      actionLocalize ≫ specAlg (nodeRingMap K Tor) ≫ nodeOver := by
  ext1
  change (actionLocalize.left ≫ actionAffineMap) ≫ (snd Gm nodalScheme).left =
    actionLocalize.left ≫ (specAlg (nodeRingMap K Tor)).left ≫ nodeOver.left
  erw [Category.assoc, actionAffineMap_snd]

private def genericTorus : overSpec ActionFunctionField ⟶ Gm ⊗ Gm :=
  lift (specAlg (torAt genericS)) (specAlg (torAt (genericU / genericV)))

private lemma generic_inputs :
    actionGeneric ≫ actionNodeOver = genericTorus ≫ (Gm ◁ nodalOpen) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, actionNodeOver_fst, generic_actionNode_first,
      Category.assoc, whiskerLeft_fst]
    exact (lift_fst _ _).symm
  · rw [Category.assoc, actionNodeOver_snd, ← Category.assoc actionLocalize,
      ← Category.assoc actionGeneric, generic_actionNode_second, Category.assoc,
      whiskerLeft_snd, ← Category.assoc, genericTorus, lift_snd]
    exact compare_node_torus genericU genericV genericUV

private lemma generic_outputs :
    actionGeneric ≫ actionNodeOut = genericTorus ≫ actionTorusOut := by
  rw [generic_actionNode_output, compare_node_torus _ _ generic_scaled_uv,
    actionTorusOut, ← Category.assoc, genericTorus, torAt_mul]
  congr 3
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

private abbrev actionOverlap := pullback actionNodeIn actionTorusIn

private def genericOverlap : (overSpec ActionFunctionField).left ⟶ actionOverlap :=
  pullback.lift actionGeneric.left genericTorus.left
    (congrArg (fun f : overSpec ActionFunctionField ⟶ Gm ⊗ nodalScheme ↦ f.left) generic_inputs)

private lemma action_overlap_eq :
    pullback.fst actionNodeIn actionTorusIn ≫ actionNodeOut.left =
      pullback.snd actionNodeIn actionTorusIn ≫ actionTorusOut.left := by
  have : IsReduced actionOverlap :=
    isReduced_of_isOpenImmersion (pullback.fst actionNodeIn actionTorusIn)
  have hf : genericOverlap ≫ pullback.fst actionNodeIn actionTorusIn = actionGeneric.left :=
    pullback.lift_fst .. 
  have hg : genericOverlap ≫ pullback.snd actionNodeIn actionTorusIn = genericTorus.left :=
    pullback.lift_snd ..
  have : IsDominant (genericOverlap ≫ pullback.fst actionNodeIn actionTorusIn) := hf.symm ▸
    (inferInstance : IsDominant actionGeneric.left)
  have : IsDominant genericOverlap :=
    IsDominant.of_comp_of_isOpenImmersion genericOverlap (pullback.fst actionNodeIn actionTorusIn)
  have hs : IsSeparated nodalScheme.hom := projective_separated nodalProjective
  have hc : pullback.fst actionNodeIn actionTorusIn ≫ actionNodeIn =
      pullback.snd actionNodeIn actionTorusIn ≫ actionTorusIn :=
    pullback.condition
  have hbase (f : actionOverlap ⟶ actionDom.left) :
      f ≫ actionNodeOut.left ≫ nodalScheme.hom = f ≫ actionNodeIn ≫ (Gm ⊗ nodalScheme).hom :=
    congrArg (fun k ↦ f ≫ k) ((Over.w actionNodeOut).trans (Over.w actionNodeOver).symm)
  have hbase' (f : actionOverlap ⟶ (Gm ⊗ Gm).left) :
      f ≫ actionTorusOut.left ≫ nodalScheme.hom = f ≫ actionTorusIn ≫ (Gm ⊗ nodalScheme).hom :=
    congrArg (fun k ↦ f ≫ k) ((Over.w actionTorusOut).trans (Over.w (Gm ◁ nodalOpen)).symm)
  refine ext_of_isDominant_of_isSeparated nodalScheme.hom ?_ genericOverlap ?_
  · exact (Category.assoc _ _ _).trans ((hbase _).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun k ↦ k ≫ (Gm ⊗ nodalScheme).hom) hc).trans
          ((Category.assoc _ _ _).trans ((hbase' _).symm.trans (Category.assoc _ _ _).symm)))))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ k ≫ actionNodeOut.left) hf).trans
        ((congrArg (fun f : overSpec ActionFunctionField ⟶ nodalScheme ↦ f.left) generic_outputs).trans
          ((congrArg (fun k ↦ k ≫ actionTorusOut.left) hg.symm).trans (Category.assoc _ _ _))))

private def actionCoverObj : Bool → ComplexScheme
  | false => actionDom
  | true => Gm ⊗ Gm

private def actionCoverIn : ∀ j, actionCoverObj j ⟶ Gm ⊗ nodalScheme
  | false => actionNodeOver
  | true => Gm ◁ nodalOpen

private def actionCoverOut : ∀ j, actionCoverObj j ⟶ nodalScheme
  | false => actionNodeOut
  | true => actionTorusOut

private def actionCover : (Gm ⊗ nodalScheme).left.OpenCover where
  I₀ := Bool
  X j := (actionCoverObj j).left
  f j := (actionCoverIn j).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, ?_⟩
    · intro x
      rcases actionNode_cover x with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    · intro j
      cases j
      · exact (inferInstance : IsOpenImmersion actionNodeIn)
      · exact (inferInstance : IsOpenImmersion actionTorusIn)

private lemma action_cover_eq (i j : Bool) :
    pullback.fst (actionCover.f i) (actionCover.f j) ≫ (actionCoverOut i).left =
      pullback.snd (actionCover.f i) (actionCover.f j) ≫ (actionCoverOut j).left := by
  cases i <;> cases j
  · congr 1
    exact (cancel_mono actionNodeIn).mp pullback.condition
  · exact action_overlap_eq
  · let e := pullbackSymmetry actionTorusIn actionNodeIn
    change pullback.fst actionTorusIn actionNodeIn ≫ actionTorusOut.left =
      pullback.snd actionTorusIn actionNodeIn ≫ actionNodeOut.left
    have h := congrArg (fun k : actionOverlap ⟶ nodalScheme.left ↦ e.hom ≫ k)
      action_overlap_eq.symm
    simpa only [e, ← Category.assoc, pullbackSymmetry_hom_comp_fst,
      pullbackSymmetry_hom_comp_snd] using h
  · congr 1
    exact (cancel_mono actionTorusIn).mp pullback.condition

private def nodalAction : Gm ⊗ nodalScheme ⟶ nodalScheme :=
  Over.homMk (actionCover.glueMorphisms (fun j ↦ (actionCoverOut j).left) action_cover_eq) (by
    apply actionCover.hom_ext
    intro j
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ k ≫ nodalScheme.hom) (actionCover.ι_glueMorphisms _ action_cover_eq j)).trans
        ((Over.w (actionCoverOut j)).trans (Over.w (actionCoverIn j)).symm)))

private lemma nodalAction_node : actionNodeOver ≫ nodalAction = actionNodeOut := by
  ext1
  exact actionCover.ι_glueMorphisms _ action_cover_eq false

private lemma nodalAction_torus : (Gm ◁ nodalOpen) ≫ nodalAction = μ[Gm] ≫ nodalOpen := by
  ext1
  exact actionCover.ι_glueMorphisms _ action_cover_eq true


private local instance : IsSeparated nodalScheme.hom := projective_separated nodalProjective

private lemma nodalForward_units : unitsInLine ≫ nodalForward = nodalOpen := by
  unfold nodalForward nodalOpen
  rw [← Category.assoc, inclusion_poly]

private lemma nodalReverse_units : unitsInLine ≫ nodalReverse = invertGm ≫ nodalOpen := by
  unfold nodalReverse
  rw [← Category.assoc, inclusion_poly]
  ext1
  change (Spec.map (CommRingCat.ofHom polyToTor.toRingHom) ≫ reverseToCurve) =
    invertGm.left ≫ nodalOpen.left
  rw [nodalOpen_left]
  apply (cancel_mono projQ.imageι).mp
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k : PolySpec ⟶ Plane ↦ Spec.map (CommRingCat.ofHom polyToTor.toRingHom) ≫ k)
      reverseInPlane).trans
      (reverse_tor.trans
        ((congrArg (fun k : Spec (CommRingCat.of Tor) ⟶ Plane ↦ invertGm.left ≫ k)
          torInPlane.symm).trans (Category.assoc _ _ _).symm)))

private local instance : IsDominant nodalOpen.left := by
  have : IsDominant unitsInLine.left := units_dominant
  have : AlgebraicGeometry.Surjective nodalForward.left := ⟨nodalForward_surjective⟩
  have h := congrArg (fun f : Gm ⟶ nodalScheme ↦ f.left) nodalForward_units
  rw [← h, Over.comp_left]
  infer_instance

private local instance : QuasiCompact nodalOpen.left := by
  have : QuasiSeparatedSpace nodalScheme.left := quasiSeparatedSpace_of_quasiSeparated nodalScheme.hom
  have : CompactSpace Gm.left := inferInstanceAs (CompactSpace (PrimeSpectrum Tor))
  exact quasiCompact_of_compactSpace _

private local instance : IsSchemeTheoreticallyDominant nodalOpen.left := by
  have : IsReduced nodalScheme.left := inferInstanceAs (IsReduced curve)
  exact IsSchemeTheoreticallyDominant.of_isDominant _

private local instance : QuasiCompact unitsInLine.left := by
  have : CompactSpace Gm.left := inferInstanceAs (CompactSpace (PrimeSpectrum Tor))
  have : QuasiSeparatedSpace AffineLine.left :=
    inferInstanceAs (QuasiSeparatedSpace (PrimeSpectrum (AddMonoidAlgebra K ℕ)))
  exact quasiCompact_of_compactSpace _

private local instance : IsSchemeTheoreticallyDominant unitsInLine.left := by
  have : IsDominant unitsInLine.left := units_dominant
  have : IsReduced AffineLine.left := (affine_isReduced_iff _).mpr
    (show IsReduced (AddMonoidAlgebra K ℕ) from
      letI := affineLine_domain
      inferInstance)
  exact IsSchemeTheoreticallyDominant.of_isDominant _

private lemma cancel_dense {D X Y : ComplexScheme} (j : D ⟶ X)
    [IsSchemeTheoreticallyDominant j.left] [IsSeparated Y.hom] {f g : X ⟶ Y}
    (H : j ≫ f = j ≫ g) : f = g := by
  let d := equalizer.lift j H
  let e := equalizer.ι f g
  have hd : d.left ≫ e.left = j.left :=
    congrArg (fun f : D ⟶ X ↦ f.left) (equalizer.lift_ι j H)
  have hc : (d.left ≫ e.left).ker = ⊥ := hd.symm ▸ j.left.ker_eq_bot
  have he : e.left.ker = ⊥ := bot_unique (hc ▸ d.left.le_ker_comp e.left)
  have : IsClosedImmersion e.left := isClosedImmersion_equalizer_ι_left f g
  have : IsIso e.left := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr he
  have : IsIso ((Over.forget Base).map e) := ‹IsIso e.left›
  have : IsIso e := isIso_of_reflects_iso e (Over.forget Base)
  exact (cancel_epi e).mp (equalizer.condition f g)

private lemma whiskerRight_pullback {X Y : ComplexScheme} (f : X ⟶ Y) (A : ComplexScheme) :
    IsPullback (fst X A).left (f ▷ A).left f.left (fst Y A).left := by
  have h : IsPullback (fst X A) (f ▷ A) f (fst Y A) := by
    refine ⟨⟨(whiskerRight_fst f A).symm⟩, ⟨?_⟩⟩
    apply PullbackCone.isLimitAux'
    intro s
    refine ⟨lift s.fst (s.snd ≫ snd Y A), lift_fst _ _, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · exact (Category.assoc _ _ _).trans
          ((congrArg (fun k ↦ lift s.fst (s.snd ≫ snd Y A) ≫ k) (whiskerRight_fst f A)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (fun k ↦ k ≫ f) (lift_fst _ _)).trans s.condition)))
      · exact (Category.assoc _ _ _).trans
          ((congrArg (fun k ↦ lift s.fst (s.snd ≫ snd Y A) ≫ k) (whiskerRight_snd f A)).trans
            (lift_snd _ _))
    · intro m h₁ h₂
      change m ≫ fst X A = s.fst at h₁
      change m ≫ (f ▷ A) = s.snd at h₂
      apply CartesianMonoidalCategory.hom_ext
      · exact h₁.trans (lift_fst _ _).symm
      · exact (congrArg (fun k : X ⊗ A ⟶ A ↦ m ≫ k) (whiskerRight_snd f A).symm).trans
          ((Category.assoc m (f ▷ A) (snd Y A)).symm.trans
            ((congrArg (fun k : s.pt ⟶ Y ⊗ A ↦ k ≫ snd Y A) h₂).trans (lift_snd _ _).symm))
  exact h.map (Over.forget Base)

private local instance (X : ComplexScheme) : Flat X.hom := by
  have : Subsingleton Base := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : IsIntegral Base := inferInstanceAs (IsIntegral (Spec (CommRingCat.of K)))
  infer_instance

private local instance flat_snd (X Y : ComplexScheme) : Flat (snd X Y).left := by
  change Flat (pullback.snd X.hom Y.hom)
  infer_instance

private local instance flat_fst (X Y : ComplexScheme) : Flat (fst X Y).left := by
  change Flat (pullback.fst X.hom Y.hom)
  infer_instance

private local instance whiskerLeft_qc (A : ComplexScheme) {X Y : ComplexScheme}
    (f : X ⟶ Y) [QuasiCompact f.left] : QuasiCompact (A ◁ f).left :=
  MorphismProperty.of_isPullback (whisker_pullback A f) inferInstance

private local instance whiskerRight_qc {X Y : ComplexScheme} (f : X ⟶ Y)
    (A : ComplexScheme) [QuasiCompact f.left] : QuasiCompact (f ▷ A).left :=
  MorphismProperty.of_isPullback (whiskerRight_pullback f A) inferInstance

private local instance whiskerLeft_dense (A : ComplexScheme) {X Y : ComplexScheme}
    (f : X ⟶ Y) [QuasiCompact f.left] [IsSchemeTheoreticallyDominant f.left] :
    IsSchemeTheoreticallyDominant (A ◁ f).left :=
  IsSchemeTheoreticallyDominant.of_isPullback (whisker_pullback A f)

private local instance whiskerRight_dense {X Y : ComplexScheme} (f : X ⟶ Y)
    (A : ComplexScheme) [QuasiCompact f.left] [IsSchemeTheoreticallyDominant f.left] :
    IsSchemeTheoreticallyDominant (f ▷ A).left :=
  IsSchemeTheoreticallyDominant.of_isPullback (whiskerRight_pullback f A)

private local instance : IsMonHom unitsInLine := by
  let f := AddMonoidAlgebra.mapDomainBialgHom (R := K) Int.ofNatHom.toAddMonoidHom
  exact ((bialgSpec (CommRingCat.of K)).map (CommBialgCat.ofHom f).op).isMonHom_hom

private lemma units_mul {T : ComplexScheme} (g h : T ⟶ Gm) :
    lift (g ≫ unitsInLine) (h ≫ unitsInLine) ≫ μ[AffineLine] =
      (lift g h ≫ μ[Gm]) ≫ unitsInLine := by
  rw [Category.assoc, IsMonHom.mul_hom, lift_map_assoc]

private lemma torUnit_zpow (n : ℤ) : (↑(torUnit ^ n) : Tor) = LaurentPolynomial.T n := by
  have hp (k : ℕ) : (↑(torUnit ^ k) : Tor) = LaurentPolynomial.T (k : ℤ) := by
    change (LaurentPolynomial.T 1 : Tor) ^ k = _
    rw [LaurentPolynomial.T_pow, mul_one]
  have hn (k : ℕ) : (↑(torUnit⁻¹ ^ k) : Tor) = LaurentPolynomial.T (-(k : ℤ)) := by
    change (LaurentPolynomial.T (-1) : Tor) ^ k = _
    rw [LaurentPolynomial.T_pow, mul_neg_one]
  cases n with
  | ofNat k =>
    rw [show Int.ofNat k = (k : ℤ) from rfl, zpow_natCast]
    exact hp k
  | negSucc k =>
    rw [show Int.negSucc k = -(↑(k + 1) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow]
    exact hn (k + 1)

private lemma torAt_torUnit : torAt torUnit = AlgHom.id K Tor := by
  apply AddMonoidAlgebra.algHom_ext
  · intro n
    change torAt torUnit (LaurentPolynomial.T n) = LaurentPolynomial.T n
    rw [torAt_T, torUnit_zpow]
  · ext

private lemma torAt_torUnit_inv : torAt torUnit⁻¹ = torInv.toAlgHom := by
  apply AddMonoidAlgebra.algHom_ext
  · intro n
    change torAt torUnit⁻¹ (LaurentPolynomial.T n) = torInv (LaurentPolynomial.T n)
    rw [torAt_T, inv_zpow, ← zpow_neg, torUnit_zpow, LaurentPolynomial.invert_T]
  · ext

private lemma torAt_one : torAt (1 : Torˣ) =
    (Algebra.ofId K Tor).comp (Bialgebra.counitAlgHom K Tor) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro n
    change torAt (1 : Torˣ) (LaurentPolynomial.T n) =
      algebraMap K Tor (Coalgebra.counit (R := K) (AddMonoidAlgebra.single n (1 : K)))
    rw [torAt_T, one_zpow, AddMonoidAlgebra.counit_single, Bialgebra.counit_one, map_one]
    rfl
  · ext

private lemma tor_inverse_mul : lift (𝟙 Gm) invertGm ≫ μ[Gm] = toUnit Gm ≫ η[Gm] := by
  have hid : specAlg (torAt torUnit) = 𝟙 Gm := by
    rw [torAt_torUnit]
    ext1
    exact Spec.map_id _
  rw [← hid, invertGm, ← torAt_torUnit_inv, torAt_mul, mul_inv_cancel, torAt_one, specAlg_comp]
  have ht : specAlg (Algebra.ofId K Tor) ≫ specAlg (Bialgebra.counitAlgHom K Tor) =
      toUnit Gm ≫ η[Gm] := by
    ext1
    change Spec.map (CommRingCat.ofHom (algebraMap K Tor)) ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom K Tor).toRingHom) = _
    rw [Over.comp_left, one_spec_asOver_spec_left]
    rfl
  exact ht


private lemma nodalAction_eval {T : ComplexScheme} (g h : T ⟶ Gm) :
    lift g (h ≫ nodalOpen) ≫ nodalAction = lift g h ≫ μ[Gm] ≫ nodalOpen := by
  rw [← lift_whiskerLeft_assoc, nodalAction_torus]

private def nodalAct : ModObj Gm nodalScheme where
  smul := nodalAction
  one_smul := by
    change (η[Gm] ▷ nodalScheme) ≫ nodalAction = (λ_ nodalScheme).hom
    apply cancel_dense ((𝟙_ ComplexScheme) ◁ nodalOpen)
    rw [whisker_exchange_assoc, nodalAction_torus, MonObj.one_mul_assoc, leftUnitor_naturality]
  mul_smul := by
    change (μ[Gm] ▷ nodalScheme) ≫ nodalAction =
      (α_ Gm Gm nodalScheme).hom ≫ (Gm ◁ nodalAction) ≫ nodalAction
    apply cancel_dense ((Gm ⊗ Gm) ◁ nodalOpen)
    rw [whisker_exchange_assoc, nodalAction_torus, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, nodalAction_torus, whiskerLeft_comp, Category.assoc,
      nodalAction_torus, MonObj.mul_assoc_assoc]

private lemma nodal_equivariant_on_units {T : ComplexScheme} (g h z : T ⟶ Gm) :
    lift g (lift (h ≫ unitsInLine) (z ≫ unitsInLine)) ≫
        scalarOnProduct AffineLine ≫ μ[AffineLine] ≫ nodalForward =
      lift g (lift (h ≫ unitsInLine) (z ≫ unitsInLine)) ≫
        (Gm ◁ (μ[AffineLine] ≫ nodalForward)) ≫ nodalAction := by
  have pair (a b : T ⟶ Gm) :
      lift (a ≫ unitsInLine) (b ≫ unitsInLine) ≫ μ[AffineLine] ≫ nodalForward =
        (lift a b ≫ μ[Gm]) ≫ nodalOpen := by
    rw [reassoc_of% (units_mul a b), nodalForward_units]
    exact (Category.assoc _ _ _).symm
  simp only [scalarOnProduct, comp_lift_assoc, lift_fst, lift_fst_assoc, lift_snd, lift_snd_assoc,
    units_mul, lift_whiskerLeft_assoc, Category.assoc]
  rw [pair h z, nodalAction_eval, ← Category.assoc (lift g h), pair]
  exact (congrArg (fun k : T ⟶ Gm ↦ k ≫ nodalOpen) (MonObj.lift_lift_assoc g h z)).trans
    (Category.assoc _ _ _)


private lemma nodal_equivariant : IsEquivariant nodalAct (μ[AffineLine] ≫ nodalForward) := by
  change scalarOnProduct AffineLine ≫ μ[AffineLine] ≫ nodalForward =
    (Gm ◁ (μ[AffineLine] ≫ nodalForward)) ≫ nodalAction
  apply cancel_dense (Gm ◁ (unitsInLine ▷ AffineLine))
  apply cancel_dense (Gm ◁ (Gm ◁ unitsInLine))
  have h : Gm ◁ (unitsInLine ⊗ₘ unitsInLine) =
      lift (fst Gm (Gm ⊗ Gm))
        (lift (snd Gm (Gm ⊗ Gm) ≫ fst Gm Gm ≫ unitsInLine)
          (snd Gm (Gm ⊗ Gm) ≫ snd Gm Gm ≫ unitsInLine)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, lift_fst]
    · rw [whiskerLeft_snd, lift_snd]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, lift_fst]
      · rw [Category.assoc, tensorHom_snd, lift_snd]
  rw [← Category.assoc (Gm ◁ (Gm ◁ unitsInLine)), ← Category.assoc (Gm ◁ (Gm ◁ unitsInLine)),
    ← whiskerLeft_comp, ← tensorHom_def', h]
  simpa only [Category.assoc] using nodal_equivariant_on_units (fst Gm (Gm ⊗ Gm))
    (snd Gm (Gm ⊗ Gm) ≫ fst Gm Gm) (snd Gm (Gm ⊗ Gm) ≫ snd Gm Gm)

private lemma nodal_reverse_action :
    lift (𝟙 Gm) (unitsInLine ≫ nodalReverse) ≫ nodalAction = toUnit Gm ≫ nodalB := by
  rw [nodalReverse_units, nodalAction_eval, ← Category.assoc, tor_inverse_mul]
  rfl


private lemma nodeRingMap_parameter : nodeRingMap K Tor (nodeParameter K) = nodeParameter Tor := by
  apply Subtype.coe_injective
  change aeval (R := K) (X : Tor[X]) (nodeP K) = nodeP Tor
  simp [nodeP]

private lemma nodeRingMap_moment : nodeRingMap K Tor (nodeMoment K) = nodeMoment Tor := by
  apply Subtype.coe_injective
  change aeval (R := K) (X : Tor[X]) (nodeP K * X) = nodeP Tor * X
  simp [nodeP]

private lemma nodeZero_map :
    ((nodeEvalZero Tor).restrictScalars K).comp (nodeRingMap K Tor) =
      (Algebra.ofId K Tor).comp (nodeEvalZero K) := by
  apply nodeRing_hom_ext
  · change nodeEvalZero Tor (nodeRingMap K Tor (nodeParameter K)) =
      algebraMap K Tor (nodeEvalZero K (nodeParameter K))
    rw [nodeRingMap_parameter]
    simp [nodeEvalZero, nodeP, nodeParameter]
  · change nodeEvalZero Tor (nodeRingMap K Tor (nodeMoment K)) =
      algebraMap K Tor (nodeEvalZero K (nodeMoment K))
    rw [nodeRingMap_moment]
    simp [nodeEvalZero, nodeP, nodeMoment]

private lemma actionD_atZero : nodeEvalZero Tor (actionD torUnit) = (torUnit : Tor) := by
  change aeval (0 : Tor) (C (torUnit : Tor) + C ((torUnit : Tor) - 1) ^ 2 * nodeP Tor) = _
  simp [nodeP]

private lemma actionD_atZero_unit : IsUnit (nodeEvalZero Tor (actionD torUnit)) := by
  rw [actionD_atZero]
  exact torUnit.isUnit

private def actionAtZero : actionLocal torUnit →ₐ[Tor] Tor where
  toRingHom := IsLocalization.Away.lift (S := actionLocal torUnit) (actionD torUnit) actionD_atZero_unit
  commutes' r := (IsLocalization.Away.lift_eq (S := actionLocal torUnit) (actionD torUnit)
    actionD_atZero_unit (algebraMap Tor actionRing r)).trans ((nodeEvalZero Tor).commutes r)

private lemma actionAtZero_I (f : actionRing) :
    actionAtZero (actionI torUnit f) = nodeEvalZero Tor f :=
  IsLocalization.Away.lift_eq (S := actionLocal torUnit) (actionD torUnit) actionD_atZero_unit f

private lemma actionAtZero_comp : actionAtZero.comp (actionOnNode torUnit) = nodeEvalZero Tor := by
  apply nodeRing_hom_ext
  · have hzero : nodeEvalZero Tor (nodeParameter Tor) = 0 := by
      simp [nodeEvalZero, nodeParameter, nodeP]
    rw [hzero]
    change actionAtZero (actionOnNode torUnit (nodeParameter Tor)) = 0
    rw [actionOnNode_parameter, map_mul, actionAtZero_I]
    have h : nodeEvalZero Tor (actionP torUnit) = 0 := by
      change aeval (0 : Tor) (C (torUnit : Tor) * nodeP Tor * actionE torUnit ^ 2) = 0
      simp [nodeP]
    rw [h, zero_mul]
  · have hzero : nodeEvalZero Tor (nodeMoment Tor) = 0 := by
      simp [nodeEvalZero, nodeMoment, nodeP]
    rw [hzero]
    change actionAtZero (actionOnNode torUnit (nodeMoment Tor)) = 0
    rw [actionOnNode_moment, map_mul, actionAtZero_I]
    have h : nodeEvalZero Tor (actionB torUnit) = 0 := by
      change aeval (0 : Tor) (C (torUnit : Tor) ^ 2 * nodeP Tor * X * actionE torUnit ^ 3) = 0
      simp [nodeP]
    rw [h, zero_mul]

private def actionAtZeroMap : Gm ⟶ actionDom := specAlg (actionAtZero.restrictScalars K)

private lemma node_zero_point :
    specAlg (Algebra.ofId K Tor) ≫ specAlg (nodeEvalZero K) ≫ nodeOver = toUnit Gm ≫ nodalA := by
  ext1
  simp only [Over.comp_left, nodalA_left]
  rfl

private lemma actionAtZero_inputs :
    actionAtZeroMap ≫ actionNodeOver = lift (𝟙 Gm) (toUnit Gm ≫ nodalA) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, actionNodeOver_fst, lift_fst]
    unfold actionAtZeroMap actionLocalize
    rw [← specAlg_comp, ← specAlg_comp]
    have h : (actionAtZero.restrictScalars K).comp
        ((IsScalarTower.toAlgHom K actionRing (actionLocal torUnit)).comp
          (IsScalarTower.toAlgHom K Tor actionRing)) = AlgHom.id K Tor := by
      apply AlgHom.ext
      intro z
      exact actionAtZero.commutes z
    rw [h]
    ext1
    exact Spec.map_id _
  · rw [Category.assoc, actionNodeOver_snd, lift_snd, ← Category.assoc _ _ nodeOver,
      ← Category.assoc _ _ nodeOver]
    unfold actionAtZeroMap actionLocalize
    rw [← specAlg_comp, ← specAlg_comp]
    have h : (actionAtZero.restrictScalars K).comp
        ((IsScalarTower.toAlgHom K actionRing (actionLocal torUnit)).comp (nodeRingMap K Tor)) = (Algebra.ofId K Tor).comp (nodeEvalZero K) := by
      ext1 z
      exact (actionAtZero_I (nodeRingMap K Tor z)).trans (DFunLike.congr_fun nodeZero_map z)
    rw [h, specAlg_comp, Category.assoc]
    exact node_zero_point

private lemma actionAtZero_out : actionAtZeroMap ≫ actionNodeOut = toUnit Gm ≫ nodalA := by
  unfold actionAtZeroMap actionNodeOut
  rw [← Category.assoc, ← specAlg_comp]
  have h : (actionAtZero.restrictScalars K).comp
      (((actionOnNode torUnit).restrictScalars K).comp (nodeRingMap K Tor)) = (Algebra.ofId K Tor).comp (nodeEvalZero K) := by
    ext1 z
    exact (DFunLike.congr_fun actionAtZero_comp (nodeRingMap K Tor z)).trans
      (DFunLike.congr_fun nodeZero_map z)
  rw [h, specAlg_comp, Category.assoc]
  exact node_zero_point

private lemma nodal_fixed_action :
    lift (𝟙 Gm) (toUnit Gm ≫ nodalA) ≫ nodalAction = toUnit Gm ≫ nodalA := by
  rw [← actionAtZero_inputs, Category.assoc, nodalAction_node, actionAtZero_out]

private theorem nodal_curve_data :
    ∃ (X : ComplexScheme) (act : ModObj Gm X) (q r : AffineLine ⟶ X)
      (zero : 𝟙_ ComplexScheme ⟶ AffineLine) (a b : 𝟙_ ComplexScheme ⟶ X),
      OMA.S_mo_448827.Projective X ∧ IsReduced X.left ∧ Function.Surjective q.left ∧
      IsEquivariant act (μ[AffineLine] ≫ q) ∧ zero ≫ r = a ∧ a ≠ b ∧
      (lift (𝟙 Gm) (toUnit Gm ≫ a) ≫ act.smul = toUnit Gm ≫ a) ∧
      (lift (𝟙 Gm) (unitsInLine ≫ r) ≫ act.smul = toUnit Gm ≫ b) := by
  exact ⟨nodalScheme, nodalAct, nodalForward, nodalReverse, nodalZero, nodalA, nodalB,
    nodalProjective, inferInstanceAs (IsReduced curve), nodalForward_surjective,
    nodal_equivariant, nodalReverse_zero, nodalA_ne_B, nodal_fixed_action, nodal_reverse_action⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448827.main) := by
  intro h
  obtain ⟨X, act, q, r, zero, a, b, hproj, hred, hsurj, heq, hz, hne, hfix, hrev⟩ :=
    nodal_curve_data
  letI : IsReduced X.left := hred
  letI : IsSeparated X.hom := projective_separated hproj
  letI := affineLine_domain
  haveI : ConnectedSpace AffineLine.left := by
    change ConnectedSpace (PrimeSpectrum (AddMonoidAlgebra ℂ ℕ))
    infer_instance
  obtain ⟨I, Y, i, hi, -, hp⟩ := h X hproj act
  have hslice : atOne AffineLine ≫ (μ[AffineLine] ≫ q) = q := by
    simp only [atOne, Category.assoc, unit_line, MonObj.lift_comp_one_left_assoc, Category.id_comp]
  obtain ⟨U, hU, hU1⟩ := full_extension_of_surj_family act Y i hi hp q hsurj _ heq hslice
  exact no_full_extension act zero a b r hz hne hfix hrev U hU hU1
