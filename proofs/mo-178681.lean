import OMAStatements.S_mo_178681

/- Crux. For every integral locally Noetherian scheme X, point x of X, scheme Y,
and maps f : Spec K(X) → Y and s : Spec Ô(X,x) → Y, if the two maps
agree after pullback to Spec Frac(Ô(X,x)), there exists a map
t : Spec O(X,x) → Y whose pullbacks to Spec K(X) and to Spec Ô(X,x)
are f and s, respectively. Here Frac denotes the total quotient ring,
and all the pullback maps on spectra are induced by the canonical ring maps. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped nonZeroDivisors
open OMA.S_mo_178681

private theorem map_regular {A C : Type} [CommRing A] [CommRing C] [Algebra A C]
    [Module.Flat A C] : A⁰ ≤ C⁰.comap (algebraMap A C) := by
  intro a ha
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := C) ha
  apply mem_nonZeroDivisors_iff_left.mpr
  intro c hc
  apply h
  simpa [Algebra.smul_def] using hc

private noncomputable def fractionExtension (A C K : Type) [CommRing A] [CommRing C]
    [CommRing K] [Algebra A C] [Algebra A K] [IsFractionRing A K]
    [Module.Flat A C] : K →+* FractionRing C :=
  IsLocalization.map (FractionRing C) (algebraMap A C) map_regular

private theorem fractionExtension_algebraMap {A C K : Type} [CommRing A] [CommRing C]
    [CommRing K] [Algebra A C] [Algebra A K] [IsFractionRing A K]
    [Module.Flat A C] (a : A) :
    fractionExtension A C K (algebraMap A K a) = algebraMap C (FractionRing C) (algebraMap A C a) :=
  IsLocalization.map_eq _ _

private theorem algebra_descent {A C K D : Type} [CommRing A] [CommRing C] [Field K]
    [CommRing D] [Algebra A C] [Algebra A K] [IsFractionRing A K]
    [Module.FaithfullyFlat A C] (f : D →+* K) (s : D →+* C)
    (h : (fractionExtension A C K).comp f = (algebraMap C (FractionRing C)).comp s) :
    ∃ t : D →+* A, (algebraMap A K).comp t = f ∧ (algebraMap A C).comp t = s := by
  classical
  have hC := IsFractionRing.injective C (FractionRing C)
  have hA := FaithfulSMul.algebraMap_injective A C
  have hmem (d : D) : s d ∈ (algebraMap A C).range := by
    obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj A⁰ (f d)
    have hmul : s d * algebraMap A C b = algebraMap A C a := by
      apply hC
      have eq : fractionExtension A C K (f d) = algebraMap C (FractionRing C) (s d) :=
        DFunLike.congr_fun h d
      simpa only [map_mul, fractionExtension_algebraMap, RingHom.comp_apply, eq] using
        congrArg (fractionExtension A C K) hb
    have ha : a ∈ Ideal.comap (algebraMap A C) ((Ideal.span {↑b}).map (algebraMap A C)) := by
      change algebraMap A C a ∈ (Ideal.span {↑b}).map (algebraMap A C)
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, ← hmul]
      exact dvd_mul_left _ _
    rw [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.mem_span_singleton] at ha
    obtain ⟨c, hc⟩ := ha
    refine ⟨c, ?_⟩
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := C) b.2
    change (↑b : A) • algebraMap A C c = (↑b : A) • s d
    rw [Algebra.smul_def, Algebra.smul_def, ← map_mul, ← hc, mul_comm]
    exact hmul.symm
  let e : A ≃+* (algebraMap A C).range :=
    RingEquiv.ofLeftInverse (Function.leftInverse_invFun hA)
  let t := e.symm.toRingHom.comp (s.codRestrict (algebraMap A C).range hmem)
  have ht (d : D) : algebraMap A C (t d) = s d := by
    exact congrArg Subtype.val (e.apply_symm_apply ⟨s d, hmem d⟩)
  refine ⟨t, ?_, RingHom.ext ht⟩
  ext d
  haveI : Nontrivial A := (algebraMap A K).domain_nontrivial
  haveI : Nontrivial C := hA.nontrivial
  haveI : Nontrivial (FractionRing C) := hC.nontrivial
  apply (fractionExtension A C K).injective
  simpa only [RingHom.comp_apply, fractionExtension_algebraMap, ht] using
    (DFunLike.congr_fun h d).symm

private noncomputable def completionToStalk {X : Scheme.{0}} (x : X) :
    Spec (CommRingCat.of (CompletedStalk x)) ⟶ Spec (X.presheaf.stalk x) :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) (CompletedStalk x)))

private noncomputable def genericToStalk {X : Scheme.{0}} [IsIntegral X] (x : X) :
    Spec X.functionField ⟶ Spec (X.presheaf.stalk x) :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField))

private noncomputable def completedGenericToGeneric {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] (x : X) :
    Spec (CommRingCat.of (FractionRing (CompletedStalk x))) ⟶ Spec X.functionField :=
  Spec.map (CommRingCat.ofHom (fractionExtension (X.presheaf.stalk x) (CompletedStalk x)
    X.functionField))

private theorem genericToStalk_comp {X : Scheme.{0}} [IsIntegral X] (x : X) :
    genericToStalk x ≫ X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)

private theorem spec_square {A B C D : CommRingCat} (f : A ⟶ B) (g : B ⟶ D)
    (i : A ⟶ C) (j : C ⟶ D) (h : f ≫ g = i ≫ j) :
    Spec.map g ≫ Spec.map f = Spec.map j ≫ Spec.map i :=
  (Spec.map_comp f g).symm.trans ((congrArg Spec.map h).trans (Spec.map_comp i j))

set_option maxHeartbeats 1000000 in
private theorem completedGenericToGeneric_comp {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] (x : X) :
    completedGenericToGeneric x ≫ genericToStalk x = fractionMap x ≫ completionToStalk x := by
  refine spec_square (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField))
    (CommRingCat.ofHom (fractionExtension (X.presheaf.stalk x) (CompletedStalk x) X.functionField))
    (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) (CompletedStalk x)))
    (CommRingCat.ofHom (algebraMap (CompletedStalk x) (FractionRing (CompletedStalk x)))) ?_
  exact CommRingCat.hom_ext (RingHom.ext fun a ↦
    fractionExtension_algebraMap (K := X.functionField) (C := CompletedStalk x) a)

private theorem flat_surjective_completionToStalk {X : Scheme.{0}} [IsLocallyNoetherian X]
    (x : X) : Flat (completionToStalk x) ∧ Surjective (completionToStalk x) := by
  apply (flat_and_surjective_SpecMap_iff _).mpr
  change (algebraMap (X.presheaf.stalk x) (CompletedStalk x)).FaithfullyFlat
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

private theorem flat_surjective_completedGenericToGeneric {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] (x : X) :
    Flat (completedGenericToGeneric x) ∧ Surjective (completedGenericToGeneric x) := by
  haveI : Nontrivial (FractionRing (CompletedStalk x)) :=
    (IsFractionRing.injective (CompletedStalk x) _).nontrivial
  apply (flat_and_surjective_SpecMap_iff _).mpr
  let φ := fractionExtension (X.presheaf.stalk x) (CompletedStalk x) X.functionField
  change φ.FaithfullyFlat
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨RingHom.Flat.of_isField (Field.toIsField _) _, fun z ↦ ?_⟩
  exact ⟨Classical.choice (inferInstance : Nonempty (PrimeSpectrum _)), Subsingleton.elim _ _⟩

private theorem descend_completion {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) (f : Spec X.functionField ⟶ Y)
    (s : Spec (CommRingCat.of (CompletedStalk x)) ⟶ Y)
    (h : completedGenericToGeneric x ≫ f = fractionMap x ≫ s) :
    ∃ t : Spec (X.presheaf.stalk x) ⟶ Y,
      genericToStalk x ≫ t = f ∧ completionToStalk x ≫ t = s := by
  classical
  let y := s (IsLocalRing.closedPoint (CompletedStalk x))
  obtain ⟨_, ⟨W : Y.Opens, hW, rfl⟩, hy, _⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ Set.univ from trivial) isOpen_univ
  have hs (z : Spec (CommRingCat.of (CompletedStalk x))) : s z ∈ W :=
    ((IsLocalRing.specializes_closedPoint z).map s.continuous).mem_open W.isOpen hy
  haveI := (flat_surjective_completedGenericToGeneric x).2
  have hf (z : Spec X.functionField) : f z ∈ W := by
    obtain ⟨w, rfl⟩ := (completedGenericToGeneric x).surjective z
    have eq := congrArg (fun q ↦ q w) h
    change f (completedGenericToGeneric x w) = s (fractionMap x w) at eq
    rw [eq]
    exact hs (fractionMap x w)
  have hsW : Set.range s ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    exact Set.range_subset_iff.mpr hs
  have hfW : Set.range f ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    exact Set.range_subset_iff.mpr hf
  let sW := IsOpenImmersion.lift W.ι s hsW
  let fW := IsOpenImmersion.lift W.ι f hfW
  have hsW' : sW ≫ W.ι = s := IsOpenImmersion.lift_fac _ _ _
  have hfW' : fW ≫ W.ι = f := IsOpenImmersion.lift_fac _ _ _
  have hW' : completedGenericToGeneric x ≫ fW = fractionMap x ≫ sW := by
    rw [← cancel_mono W.ι, Category.assoc, Category.assoc, hsW', hfW', h]
  obtain ⟨fR, hfR⟩ := Spec.map_surjective (fW ≫ hW.isoSpec.hom)
  obtain ⟨sR, hsR⟩ := Spec.map_surjective (sW ≫ hW.isoSpec.hom)
  let F := CommRingCat.ofHom (fractionExtension (X.presheaf.stalk x) (CompletedStalk x)
    X.functionField)
  let S := CommRingCat.ofHom (algebraMap (CompletedStalk x) (FractionRing (CompletedStalk x)))
  have hR : fR ≫ F = sR ≫ S := by
    apply Spec.map_injective
    calc
      Spec.map (fR ≫ F) = Spec.map F ≫ Spec.map fR := Spec.map_comp fR F
      _ = (completedGenericToGeneric x ≫ fW) ≫ hW.isoSpec.hom := by
        rw [Category.assoc, ← hfR]
        rfl
      _ = (fractionMap x ≫ sW) ≫ hW.isoSpec.hom := by rw [hW']
      _ = Spec.map S ≫ Spec.map sR := by
        rw [Category.assoc, ← hsR]
        rfl
      _ = Spec.map (sR ≫ S) := (Spec.map_comp sR S).symm
  haveI : Module.FaithfullyFlat (X.presheaf.stalk x) (CompletedStalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨t, htf, hts⟩ := algebra_descent fR.hom sR.hom (congrArg CommRingCat.Hom.hom hR)
  refine ⟨Spec.map (CommRingCat.ofHom t) ≫ hW.isoSpec.inv ≫ W.ι, ?_, ?_⟩
  · have hcomp : genericToStalk x ≫ Spec.map (CommRingCat.ofHom t) = Spec.map fR := by
      erw [genericToStalk, ← Spec.map_comp]
      exact congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a)) htf
    rw [← Category.assoc, hcomp, hfR, Category.assoc, hW.isoSpec.hom_inv_id_assoc, hfW']
  · have hcomp : completionToStalk x ≫ Spec.map (CommRingCat.ofHom t) = Spec.map sR := by
      erw [completionToStalk, ← Spec.map_comp]
      exact congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a)) hts
    rw [← Category.assoc, hcomp, hsR, Category.assoc, hW.isoSpec.hom_inv_id_assoc, hsW']

private theorem generic_mem {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : Dense (U : Set X)) : genericPoint X ∈ U :=
  (genericPoint_specializes _).mem_open U.isOpen hU.nonempty.choose_spec

private theorem generic_lift_comp {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : Dense (U : Set X)) {x : X} (hx : x ∈ U) :
    genericToStalk x ≫ U.fromSpecStalkOfMem x hx =
      U.fromSpecStalkOfMem (genericPoint X) (generic_mem hU) := by
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, genericToStalk_comp]

private theorem partial_generic_comp {X Y : Scheme.{0}} [IsIntegral X]
    (g : X.PartialMap Y) {x : X} (hx : x ∈ g.domain) :
    genericToStalk x ≫ g.fromSpecStalkOfMem hx = g.fromFunctionField := by
  simp only [Scheme.PartialMap.fromSpecStalkOfMem, ← Category.assoc,
    generic_lift_comp g.dense_domain hx]

private def opensCover {X : Scheme.{0}} {I : Type} (W : I → X.Opens)
    (hW : ∀ x : X, ∃ j, x ∈ W j) : X.OpenCover.{0} where
  I₀ := I
  X j := W j
  f j := (W j).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    obtain ⟨i, hi⟩ := hW x
    exact ⟨i, ⟨x, hi⟩, rfl⟩

private theorem hom_ext_of_stalk {X Y : Scheme.{0}} [IsIntegral X] (f g : X ⟶ Y)
    (h : ∀ x : X, X.fromSpecStalk x ≫ f = X.fromSpecStalk x ≫ g) : f = g := by
  choose W hW heq using fun x ↦ spread_out_unique_of_isGermInjective' f g (h x)
  exact (opensCover W (fun x ↦ ⟨x, hW x⟩)).hom_ext f g heq

private theorem glue_sections {X Y : Scheme.{0}} [IsIntegral X]
    (q : Y ⟶ X) [LocallyOfFiniteType q]
    (g : X.PartialMap Y) (hg : g.hom ≫ q = g.domain.ι)
    (existence : ∀ x : X, ∃ t : Spec (X.presheaf.stalk x) ⟶ Y,
      t ≫ q = X.fromSpecStalk x ∧ genericToStalk x ≫ t = g.fromFunctionField)
    (uniqueness : ∀ (x : X) (t u : Spec (X.presheaf.stalk x) ⟶ Y),
      t ≫ q = X.fromSpecStalk x → u ≫ q = X.fromSpecStalk x →
      genericToStalk x ≫ t = g.fromFunctionField →
      genericToStalk x ≫ u = g.fromFunctionField → t = u) :
    ∃ s : X ⟶ Y, s ≫ q = 𝟙 X ∧ g.domain.ι ≫ s = g.hom := by
  classical
  choose t ht htg using existence
  let F (x : X) := Scheme.PartialMap.ofFromSpecStalk (𝟙 X) q (t x) (by simp [ht])
  have hF (x : X) : x ∈ (F x).domain :=
    Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
  have hFq (x : X) : (F x).hom ≫ q = (F x).domain.ι := by
    simpa only [Category.comp_id] using Scheme.PartialMap.ofFromSpecStalk_comp (𝟙 X) q (t x)
      (by simp [ht])
  have hFg (x : X) : (F x).fromFunctionField = g.fromFunctionField := by
    rw [← partial_generic_comp (F x) (hF x), Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk]
    exact htg x
  let A : Option X → X.PartialMap Y := fun j ↦ j.elim g F
  have hAq (j : Option X) : (A j).hom ≫ q = (A j).domain.ι := by
    cases j
    exact hg
    exact hFq _
  have hAg (j : Option X) : (A j).fromFunctionField = g.fromFunctionField := by
    cases j
    rfl
    exact hFg _
  let C := opensCover (fun j ↦ (A j).domain) (fun x ↦ ⟨some x, hF x⟩)
  have compatible (i j : Option X) :
      pullback.fst (C.f i) (C.f j) ≫ (A i).hom =
        pullback.snd (C.f i) (C.f j) ≫ (A j).hom := by
    let V := (A i).domain ⊓ (A j).domain
    let e := (isPullback_opens_inf (A i).domain (A j).domain).isoPullback
    change pullback.fst (A i).domain.ι (A j).domain.ι ≫ _ =
      pullback.snd (A i).domain.ι (A j).domain.ι ≫ _
    rw [← cancel_epi e.hom]
    change e.hom ≫ pullback.fst _ _ ≫ _ = e.hom ≫ pullback.snd _ _ ≫ _
    rw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    by_cases hV : Nonempty V
    · apply hom_ext_of_stalk
      rintro ⟨x, hx⟩
      let xi := (A i).domain.fromSpecStalkOfMem x hx.1
      let xj := (A j).domain.fromSpecStalkOfMem x hx.2
      let v := V.fromSpecStalkOfMem x hx
      have hi : v ≫ X.homOfLE (show V ≤ (A i).domain from inf_le_left) = xi := by
        rw [← cancel_mono (A i).domain.ι, Category.assoc, Scheme.homOfLE_ι]
        exact (Scheme.Opens.fromSpecStalkOfMem_ι ..).trans
          (Scheme.Opens.fromSpecStalkOfMem_ι ..).symm
      have hj : v ≫ X.homOfLE (show V ≤ (A j).domain from inf_le_right) = xj := by
        rw [← cancel_mono (A j).domain.ι, Category.assoc, Scheme.homOfLE_ι]
        exact (Scheme.Opens.fromSpecStalkOfMem_ι ..).trans
          (Scheme.Opens.fromSpecStalkOfMem_ι ..).symm
      have eq : xi ≫ (A i).hom = xj ≫ (A j).hom := by
        apply uniqueness x
        · simp [xi, hAq]
        · simp [xj, hAq]
        · exact (partial_generic_comp (A i) hx.1).trans (hAg i)
        · exact (partial_generic_comp (A j) hx.2).trans (hAg j)
      let z : V := ⟨x, hx⟩
      haveI hIso : IsIso (V.ι.stalkMap z) :=
        (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion V.ι)).2 z
      have hv : Spec.map (V.stalkIso z).hom ≫ (V : Scheme).fromSpecStalk z = v := by
        change Spec.map (V.stalkIso z).hom ≫ (V : Scheme).fromSpecStalk z =
          Spec.map (inv (V.ι.stalkMap z)) ≫ (V : Scheme).fromSpecStalk z
        congr 2
        have hInv : V.ι.stalkMap z ≫ (V.stalkIso z).hom = 𝟙 _ := by
          rw [← Scheme.Opens.stalkIso_inv]
          exact (V.stalkIso z).inv_hom_id
        exact @IsIso.eq_inv_of_hom_inv_id CommRingCat _ _ _ (V.ι.stalkMap z) hIso _ hInv
      apply (cancel_epi (Spec.map (V.stalkIso z).hom)).mp
      change Spec.map (V.stalkIso z).hom ≫ (V : Scheme).fromSpecStalk z ≫
            X.homOfLE (show V ≤ (A i).domain from inf_le_left) ≫ (A i).hom =
          Spec.map (V.stalkIso z).hom ≫ (V : Scheme).fromSpecStalk z ≫
            X.homOfLE (show V ≤ (A j).domain from inf_le_right) ≫ (A j).hom
      simp only [← Category.assoc, hv, hi, hj]
      exact eq
    · haveI : IsEmpty V := not_nonempty_iff.mp hV
      exact isInitialOfIsEmpty.hom_ext _ _
  refine ⟨C.glueMorphisms (fun j ↦ (A j).hom) compatible, ?_, ?_⟩
  · apply C.hom_ext
    intro j
    exact (C.ι_glueMorphisms_assoc _ compatible j q).trans
      ((hAq j).trans (Category.comp_id (C.f j)).symm)
  · exact C.ι_glueMorphisms _ compatible none

section Coordinates

variable {X T T' : Scheme.{0}} {p : X ⟶ ComplexSpec} {U : X.Opens}
  {H : Grp (Over X)} {G : ComplexGroup} (e : Trivialization p U H G)

private noncomputable def underlyingTrivialization :
    pullback H.X.hom U.ι ≅ pullback G.X.hom (U.ι ≫ p) :=
  (Grp.forget (Over (U : Scheme)) ⋙ Over.forget (U : Scheme)).mapIso e

private theorem trivialization_hom_snd :
    (underlyingTrivialization e).hom ≫ pullback.snd G.X.hom (U.ι ≫ p) =
      pullback.snd H.X.hom U.ι := Over.w e.hom.hom.hom

private theorem trivialization_inv_snd :
    (underlyingTrivialization e).inv ≫ pullback.snd H.X.hom U.ι =
      pullback.snd G.X.hom (U.ι ≫ p) := Over.w e.inv.hom.hom

private theorem coordinates_natural (w : T' ⟶ T) (v : T ⟶ U) (s : T ⟶ H.X.left)
    (hs : s ≫ H.X.hom = v ≫ U.ι) :
    coordinates e (w ≫ v) (w ≫ s) (by simp only [Category.assoc, hs]) =
      w ≫ coordinates e v s hs := by
  have h : pullback.lift (w ≫ s) (w ≫ v) (by simp only [Category.assoc, hs]) =
      w ≫ pullback.lift s v hs := by
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  simp only [coordinates, h, Category.assoc]

private theorem coordinates_eq (v : T ⟶ U) (s t : T ⟶ H.X.left)
    (hs : s ≫ H.X.hom = v ≫ U.ι) (ht : t ≫ H.X.hom = v ≫ U.ι)
    (h : coordinates e v s hs = coordinates e v t ht) : s = t := by
  have eq : pullback.lift s v hs ≫ (underlyingTrivialization e).hom =
      pullback.lift t v ht ≫ (underlyingTrivialization e).hom := by
    apply pullback.hom_ext
    · exact h
    · simp only [Category.assoc, trivialization_hom_snd, pullback.lift_snd]
  rw [cancel_mono] at eq
  simpa only [pullback.lift_fst] using
    congrArg (fun q ↦ q ≫ pullback.fst H.X.hom U.ι) eq

private theorem exists_with_coordinates (v : T ⟶ U) (g : T ⟶ G.X.left)
    (hg : g ≫ G.X.hom = v ≫ (U.ι ≫ p)) :
    ∃ (s : T ⟶ H.X.left) (hs : s ≫ H.X.hom = v ≫ U.ι), coordinates e v s hs = g := by
  let ψ := underlyingTrivialization e
  let t := pullback.lift g v hg ≫ ψ.inv
  have ht : t ≫ pullback.snd H.X.hom U.ι = v := by
    simp only [t, ψ, Category.assoc, trivialization_inv_snd, pullback.lift_snd]
  have hs : (t ≫ pullback.fst H.X.hom U.ι) ≫ H.X.hom = v ≫ U.ι := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ht]
  refine ⟨t ≫ pullback.fst H.X.hom U.ι, hs, ?_⟩
  have eq : pullback.lift (t ≫ pullback.fst H.X.hom U.ι) v hs = t := by
    apply pullback.hom_ext
    · exact pullback.lift_fst ..
    · exact (pullback.lift_snd ..).trans ht.symm
  change pullback.lift (t ≫ pullback.fst H.X.hom U.ι) v hs ≫ ψ.hom ≫ _ = g
  rw [eq]
  dsimp only [t]
  rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]

end Coordinates

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_178681.main := by
  classical
  intro X p hp G B hG i hB U hU H hH e hI b
  letI : IsIntegral X := hp.1
  letI : Smooth p := hp.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : Smooth H.X.hom := hH
  letI : IsAffine G.X.left := hG.1
  have hdense : Dense (U : Set X) := U.isOpen.dense (U.ne_bot_iff_nonempty.mp hU)
  let c := b.left ≫ i.hom.hom.left
  have hc : c ≫ G.X.hom = 𝟙 ComplexSpec := by
    dsimp only [c]
    rw [Category.assoc, Over.w i.hom.hom]
    exact Over.w b
  have hCg : (U.ι ≫ p ≫ c) ≫ G.X.hom = 𝟙 (U : Scheme) ≫ (U.ι ≫ p) := by
    simp only [Category.assoc, hc, Category.comp_id, Category.id_comp]
  obtain ⟨sU, hsU, hcoords⟩ := exists_with_coordinates e (𝟙 (U : Scheme)) (U.ι ≫ p ≫ c) hCg
  let g : X.PartialMap H.X.left := ⟨U, hdense, sU⟩
  have hg : g.hom ≫ H.X.hom = g.domain.ι := by simpa only [Category.id_comp] using hsU
  have hgeneric (x : X) :
      completedGenericToGeneric x ≫ X.fromSpecStalk (genericPoint X) =
        fractionMap x ≫ completionMap x := by
    rw [← genericToStalk_comp x, ← Category.assoc, completedGenericToGeneric_comp, Category.assoc]
    rfl
  have hsection (x : X) : ∃ t : Spec (X.presheaf.stalk x) ⟶ H.X.left,
      t ≫ H.X.hom = X.fromSpecStalk x ∧ genericToStalk x ≫ t = g.fromFunctionField := by
    by_cases hx : x ∈ U
    · refine ⟨g.fromSpecStalkOfMem hx, ?_, partial_generic_comp g hx⟩
      simp only [Scheme.PartialMap.fromSpecStalkOfMem, Category.assoc, hg,
        Scheme.Opens.fromSpecStalkOfMem_ι]
    · obtain ⟨r, v, hv, hred, huniq, hi⟩ := hI x hx
      have hv' : v = completedGenericToGeneric x ≫
          U.fromSpecStalkOfMem (genericPoint X) (generic_mem hdense) := by
        rw [← cancel_mono U.ι, hv, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, hgeneric]
      obtain ⟨sx, hsx, hcx⟩ := (hi (fractionMap x ≫ completionMap x ≫ p ≫ c)).mpr (by
        refine ⟨completionMap x ≫ p ≫ c, ?_, rfl, b, ?_⟩
        · simp only [Category.assoc, hc, Category.comp_id]
        · simpa only [Category.assoc, Category.id_comp, c] using
            congrArg (fun k ↦ k ≫ c) hred)
      have hcs : coordinates e v (v ≫ sU) (by simp only [Category.assoc, hsU, Category.id_comp]) =
          fractionMap x ≫ completionMap x ≫ p ≫ c := by
        calc
          _ = v ≫ (U.ι ≫ p ≫ c) := by
            simpa only [Category.comp_id, hcoords] using
              coordinates_natural e v (𝟙 (U : Scheme)) sU hsU
          _ = _ := by simp only [← Category.assoc, hv]
      have heq : v ≫ sU = fractionMap x ≫ sx :=
        coordinates_eq e v _ _ (by simp only [Category.assoc, hsU, Category.id_comp])
          (by simp only [Category.assoc, hsx, hv]) (hcs.trans hcx.symm)
      have hdesc : completedGenericToGeneric x ≫ g.fromFunctionField = fractionMap x ≫ sx := by
        rw [← heq, hv', Category.assoc]
        rfl
      obtain ⟨t, htf, hts⟩ := descend_completion x g.fromFunctionField sx hdesc
      haveI := (flat_surjective_completionToStalk x).1
      haveI := (flat_surjective_completionToStalk x).2
      haveI := Flat.epi_of_flat_of_surjective (completionToStalk x)
      refine ⟨t, (cancel_epi (completionToStalk x)).mp ?_, htf⟩
      calc
        _ = sx ≫ H.X.hom := by rw [← Category.assoc, hts]
        _ = _ := hsx
  have hunique (x : X) (t u : Spec (X.presheaf.stalk x) ⟶ H.X.left)
      (ht : t ≫ H.X.hom = X.fromSpecStalk x) (hu : u ≫ H.X.hom = X.fromSpecStalk x)
      (htg : genericToStalk x ≫ t = g.fromFunctionField)
      (hug : genericToStalk x ≫ u = g.fromFunctionField) : t = u := by
    by_cases hx : x ∈ U
    · let v := U.fromSpecStalkOfMem x hx
      have ht' : t ≫ H.X.hom = v ≫ U.ι := ht.trans (Scheme.Opens.fromSpecStalkOfMem_ι ..).symm
      have hu' : u ≫ H.X.hom = v ≫ U.ι := hu.trans (Scheme.Opens.fromSpecStalkOfMem_ι ..).symm
      apply coordinates_eq e v t u ht' hu'
      apply eq_of_SpecMap_comp_eq_of_isAffineOpen
        (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField))
        (IsFractionRing.injective (X.presheaf.stalk x) X.functionField) ⊤
        (isAffineOpen_top G.X.left) (by simp) (by simp)
      change genericToStalk x ≫ coordinates e v t ht' = genericToStalk x ≫ coordinates e v u hu'
      rw [← coordinates_natural, ← coordinates_natural]
      congr 1
      exact htg.trans hug.symm
    · obtain ⟨r, v, hv, hred, huniq, hi⟩ := hI x hx
      haveI := (flat_surjective_completionToStalk x).1
      haveI := (flat_surjective_completionToStalk x).2
      haveI := Flat.epi_of_flat_of_surjective (completionToStalk x)
      apply (cancel_epi (completionToStalk x)).mp
      apply huniq
      · rw [Category.assoc, ht]
        rfl
      · rw [Category.assoc, hu]
        rfl
      · change fractionMap x ≫ (completionToStalk x ≫ t) =
          fractionMap x ≫ (completionToStalk x ≫ u)
        have eq := congrArg (fun a ↦ completedGenericToGeneric x ≫ a) (htg.trans hug.symm)
        simpa only [← Category.assoc, completedGenericToGeneric_comp] using eq
  obtain ⟨s, hs, hr⟩ := glue_sections H.X.hom g hg hsection hunique
  refine ⟨s, hs, ?_⟩
  change coordinates e (𝟙 (U : Scheme)) (U.ι ≫ s) _ = U.ι ≫ p ≫ c
  refine Eq.trans ?_ hcoords
  congr 1
