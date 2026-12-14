import OMAStatements.S_mo_165079

/- Crux. Let B be Spec ℂ[t], let π be the relative projective line over B,
and let b₀ be the prime ideal (t). For each i : Fin 2, take s i to be the
constant section with coordinate i equal to one and the other coordinate
zero. Set I i to be the kernel of the unit map for s i, let d be the sum
of the inclusions from I 0 ⊞ I 1 to the structure sheaf, and let F be the
pushout of kernel.ι d along multiplication by π* t on kernel d.
Then ∃ (u : O (π.fiber b₀) ⟶ (pb (π.fiberι b₀)).obj F)
       (v : (pb (π.fiberι b₀)).obj F ⟶ O (π.fiber b₀)), u ≫ v = 𝟙 _. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Opposite
open scoped AlgebraicGeometry
open HomogeneousLocalization

noncomputable section

private abbrev gr (R : Type) [CommRing R] :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R

local instance (R : Type) [CommRing R] : GradedAlgebra (gr R) :=
  MvPolynomial.gradedAlgebra

private abbrev xi (R : Type) [CommRing R] (i : Fin 2) :
    MvPolynomial (Fin 2) R := MvPolynomial.X i

private lemma xi_mem (R : Type) [CommRing R] (i : Fin 2) : xi R i ∈ gr R 1 :=
  MvPolynomial.isHomogeneous_X R i

private def dehom (R : Type) [CommRing R] :
    MvPolynomial (Fin 2) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then 1 else Polynomial.X)

@[simp] private lemma dehom_xi_zero (R : Type) [CommRing R] :
    dehom R (xi R 0) = 1 := by simp [dehom, xi]

@[simp] private lemma dehom_xi_one (R : Type) [CommRing R] :
    dehom R (xi R 1) = Polynomial.X := by simp [dehom, xi]

private def dehomAway (R : Type) [CommRing R] :
    Away (gr R) (xi R 0) →+* Polynomial R :=
  (IsLocalization.Away.lift (xi R 0) (g := dehom R) (by simp) :
    Localization.Away (xi R 0) →+* Polynomial R).comp (algebraMap _ _)

private lemma dehom_monomial (R : Type) [CommRing R] (d : Fin 2 →₀ ℕ) (r : R) :
    dehom R (MvPolynomial.monomial d r) = Polynomial.monomial (d 1) r := by
  rw [dehom, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_pow]
  simp [Fin.prod_univ_two, Polynomial.C_mul_X_pow_eq_monomial]

private lemma degree_fin_two (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  change d.sum (fun _ a => a) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma dehom_eq_zero (R : Type) [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p ∈ gr R n) (h : dehom R p = 0) : p = 0 := by
  ext d
  rw [MvPolynomial.coeff_zero]
  by_contra hd
  have hd' : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hd
  have hh : ∀ e ∈ p.support, e 1 = d 1 → e = d := by
    intro e he he1
    have hpd : d.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (MvPolynomial.mem_support_iff.mp hd')
    have hpe : e.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (MvPolynomial.mem_support_iff.mp he)
    rw [degree_fin_two] at hpd hpe
    ext j
    fin_cases j
    · exact Nat.add_right_cancel (he1 ▸ hpe.trans hpd.symm)
    · exact he1
  have hcoeff := congrArg (fun q : Polynomial R => q.coeff (d 1)) h
  conv at hcoeff => lhs; arg 1; arg 2; rw [p.as_sum]
  simp only [map_sum, dehom_monomial, Polynomial.finset_sum_coeff,
    Polynomial.coeff_monomial, Polynomial.coeff_zero] at hcoeff
  apply hd
  rw [← hcoeff]
  symm
  calc
    _ = (if d 1 = d 1 then MvPolynomial.coeff d p else 0) := by
      apply Finset.sum_eq_single d
      · intro e he hed
        exact if_neg (fun he1 => hed (hh e he he1))
      · simp [hd']
    _ = _ := if_pos rfl

private lemma dehomAway_mk (R : Type) [CommRing R] (n : ℕ)
    (a : MvPolynomial (Fin 2) R) (ha : a ∈ gr R (n • 1)) :
    dehomAway R (Away.mk (gr R) (xi_mem R 0) n a ha) = dehom R a := by
  rw [dehomAway, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk]
  have hl := Localization.awayLift_mk (dehom R) (xi R 0) a 1 (by simp) n
  simpa only [one_pow, mul_one] using hl

private lemma dehomAway_bijective (R : Type) [CommRing R] :
    Function.Bijective (dehomAway R) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ (xi_mem R 0) z
    rw [dehomAway_mk] at hz
    have ez := dehom_eq_zero R ha hz
    subst a
    apply val_injective
    simp [Away.val_mk, Localization.mk_eq_mk']
  · intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add _ _ _⟩
    | monomial n r =>
      let a := MvPolynomial.monomial (Finsupp.single (1 : Fin 2) n) r
      have ha : a ∈ gr R (n • 1) := by
        apply MvPolynomial.isHomogeneous_monomial
        simp [Finsupp.degree_single]
      exact ⟨Away.mk (gr R) (xi_mem R 0) n a ha, by simp [dehomAway_mk, a, dehom_monomial]⟩

open OMA.S_mo_165079

private abbrev CSpec := Spec (CommRingCat.of ℂ)
private abbrev A := CommRingCat.of (Polynomial ℂ)
private abbrev B := Spec A
private abbrev pB : B ⟶ CSpec := Spec.map (CommRingCat.ofHom Polynomial.C)
private abbrev P := Proj (gr ℂ)
private abbrev pP : P ⟶ CSpec := Proj.toSpecZero (gr ℂ) ≫
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (gr ℂ 0)))

private lemma gr_zero_bijective : Function.Bijective (algebraMap ℂ (gr ℂ 0)) := by
  constructor
  · intro a b h
    exact MvPolynomial.C_injective (Fin 2) ℂ (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ : x ∈ (1 : Submodule ℂ (MvPolynomial (Fin 2) ℂ)) := by
      simpa only [MvPolynomial.homogeneousSubmodule_zero] using hx
    refine ⟨a, Subtype.ext ?_⟩
    simpa [Algebra.smul_def] using ha

private lemma pP_proper : IsProper pP := by
  letI : IsScalarTower ℂ (gr ℂ 0) (MvPolynomial (Fin 2) ℂ) :=
    IsScalarTower.of_algebraMap_eq (R := ℂ) (S := gr ℂ 0) (A := MvPolynomial (Fin 2) ℂ)
      (fun _ => rfl)
  letI : Algebra.FiniteType (gr ℂ 0) (MvPolynomial (Fin 2) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  haveI : IsIso (CommRingCat.ofHom (algebraMap ℂ (gr ℂ 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 gr_zero_bijective
  exact inferInstanceAs (IsProper (Proj.toSpecZero (gr ℂ) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (gr ℂ 0)))))

private lemma pB_smooth : Smooth pB := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
  have hs : Algebra.Smooth ℂ (Polynomial ℂ) := ⟨inferInstance, inferInstance⟩
  exact RingHom.smooth_algebraMap.mpr hs

private lemma B_curve (Z : Set B) (hZ : Z ∈ irreducibleComponents B) :
    topologicalKrullDim Z = 1 := by
  rw [irreducibleComponents_eq_singleton] at hZ
  have h : Z = Set.univ := Set.mem_singleton_iff.mp hZ
  subst Z
  let e : (Set.univ : Set B) ≃ₜ B := Homeomorph.Set.univ B
  rw [IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum (Polynomial ℂ)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField ℂ)

private lemma B_quasi : QuasiProjectiveOver pB := by
  let e := RingEquiv.ofBijective (dehomAway ℂ) (dehomAway_bijective ℂ)
  let I : B ⟶ P := Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Proj.awayι (gr ℂ) (xi ℂ 0) (xi_mem ℂ 0) (by decide)
  haveI : IsIso (CommRingCat.ofHom e.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 e.bijective
  haveI : IsOpenImmersion I := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ _)
    exact IsOpenImmersion.comp _ _
  refine ⟨1, I, (show IsImmersion I from inferInstance), ?_⟩
  change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ _) ≫ pP = pB
  rw [pP, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change dehomAway ℂ (fromZeroRingHom (gr ℂ) _ (algebraMap ℂ _ r)) = Polynomial.C r
  have hm : MvPolynomial.C r ∈ gr ℂ 0 := MvPolynomial.isHomogeneous_C (Fin 2) r
  have H : fromZeroRingHom (gr ℂ) (Submonoid.powers (xi ℂ 0)) (algebraMap ℂ _ r) =
      Away.mk (gr ℂ) (xi_mem ℂ 0) 0 (MvPolynomial.C r) hm := by
    apply val_injective
    rw [Away.val_mk]
    change Localization.mk (MvPolynomial.C r) (1 : Submonoid.powers (xi ℂ 0)) = _
    congr 1
  rw [H, dehomAway_mk]
  simp [dehom]

private abbrev b₀ : B :=
  (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℂ))))
    (⊥ : PrimeSpectrum ℂ)

private lemma b₀_closed : IsClosed ({b₀} : Set B) := by
  refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal b₀).mpr ?_
  change (RingHom.ker (Polynomial.evalRingHom (0 : ℂ))).IsMaximal
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Polynomial.C c, by simp⟩)

private abbrev Y := pullback pP pB
private abbrev π : Y ⟶ B := pullback.snd pP pB

private lemma Y_projective : ProjectiveOver pB π := by
  refine ⟨1, 𝟙 Y, (show IsClosedImmersion (𝟙 Y) from inferInstance), ?_⟩
  exact Category.id_comp _

private lemma P_integral : IsIntegral P := by
  refine (isIntegral_iff_irreducibleSpace_and_isReduced (X := P)).mpr ⟨?_, ?_⟩
  · let z : ProjectiveSpectrum (gr ℂ) :=
      ⟨⊥, by simpa using (Ideal.bot_prime : (⊥ : Ideal (MvPolynomial (Fin 2) ℂ)).IsPrime), by
        intro h
        have hz := h (HomogeneousIdeal.mem_irrelevant_of_mem (gr ℂ)
          (show 0 < (1 : ℕ) by decide) (xi_mem ℂ 0))
        exact MvPolynomial.X_ne_zero (R := ℂ) (0 : Fin 2) (Ideal.mem_bot.mp hz)⟩
    have hz : closure ({z} : Set (ProjectiveSpectrum (gr ℂ))) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      apply (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mp
      change (⊥ : HomogeneousIdeal (gr ℂ)) ≤ _
      exact bot_le
    have hi : IsIrreducible (Set.univ : Set (ProjectiveSpectrum (gr ℂ))) :=
      hz ▸ isIrreducible_singleton.closure
    exact (irreducibleSpace_def _).mpr hi
  · suffices h : ∀ x : P, _root_.IsReduced (P.presheaf.stalk x) by
      letI := h
      exact isReduced_of_isReduced_stalk P
    intro x
    change ProjectiveSpectrum (gr ℂ) at x
    letI := x.isPrime
    let L := x.asHomogeneousIdeal.toIdeal.primeCompl
    let f : ↑(P.presheaf.stalk x) →+* Localization L :=
      (algebraMap (AtPrime (gr ℂ) x.asHomogeneousIdeal.toIdeal) (Localization L)).comp
        (Proj.stalkIso (gr ℂ) x).hom.hom
    apply isReduced_of_injective f
    intro a b hab
    exact (Proj.stalkIso (gr ℂ) x).commRingCatIsoToRingEquiv.injective
      (HomogeneousLocalization.val_injective L hab)

open scoped AffineSpace

private lemma Y_integral : IsIntegral Y := by
  haveI := P_integral
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  let i : B ⟶ 𝔸(Fin 1; CSpec) :=
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (AffineSpace.SpecIso (Fin 1) (.of ℂ)).inv
  haveI : IsIso (CommRingCat.ofHom e.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 e.bijective
  haveI : IsIso i := by
    change IsIso (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      (AffineSpace.SpecIso (Fin 1) (.of ℂ)).inv)
    exact IsIso.comp_isIso
  have hi : i ≫ (𝔸(Fin 1; CSpec) ↘ CSpec) = pB := by
    dsimp only [i]
    rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r => e.commutes r
  let v := AffineSpace.isPullback_map (n := Fin 1) pP
  let IsoB := asIso i
  have hv : (𝔸(Fin 1; P) ↘ P) ≫ pP =
      (AffineSpace.map (Fin 1) pP ≫ IsoB.inv) ≫ pB := by
    rw [← hi, Category.assoc, Category.assoc]
    change _ = AffineSpace.map (Fin 1) pP ≫ (inv i ≫ i) ≫ _
    rw [IsIso.inv_hom_id, Category.id_comp]
    exact v.w.symm
  let h : IsPullback (𝔸(Fin 1; P) ↘ P) (AffineSpace.map (Fin 1) pP ≫ IsoB.inv) pP pB := by
    have bot : IsPullback pB i (𝟙 CSpec) (𝔸(Fin 1; CSpec) ↘ CSpec) :=
      IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, hi]⟩
    apply (IsPullback.paste_vert_iff bot hv).mp
    simp only [Category.assoc, Category.comp_id, show IsoB.inv ≫ i = 𝟙 _ from IsoB.inv_hom_id, Category.id_comp]
    exact v.flip
  exact IsIntegral.of_isIso h.isoPullback.hom


private lemma Y_flat : Flat π := by
  haveI : Flat pP := inferInstance
  infer_instance

private lemma Y_proper : IsProper π := by
  letI := pP_proper
  infer_instance

private abbrev O (X : Scheme) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev pf {X Y : Scheme} (f : X ⟶ Y) := Scheme.Modules.pushforward f
private abbrev pb {X Y : Scheme} (f : X ⟶ Y) := Scheme.Modules.pullback f

private abbrev η {X Y : Scheme} (f : X ⟶ Y) : O Y ⟶ (pf f).obj (O X) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

private def poleEval (i : Fin 2) : MvPolynomial (Fin 2) ℂ →+* ℂ :=
  MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun j => if j = i then 1 else 0)

private def poleΓ (i : Fin 2) : MvPolynomial (Fin 2) ℂ →+* Γ(CSpec, ⊤) :=
  (Scheme.ΓSpecIso (.of ℂ)).inv.hom.comp (poleEval i)

private lemma pole_irrelevant (i : Fin 2) :
    (HomogeneousIdeal.irrelevant (gr ℂ)).toIdeal.map (poleΓ i) = ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem (gr ℂ)
      (show 0 < (1 : ℕ) by decide) (xi_mem ℂ i)))
  simp [poleΓ, poleEval, xi]

private def pole (i : Fin 2) : CSpec ⟶ P :=
  Proj.fromOfGlobalSections (gr ℂ) (poleΓ i) (pole_irrelevant i)

private lemma pole_over (i : Fin 2) : pole i ≫ pP = 𝟙 CSpec := by
  rw [pP, pole, Proj.fromOfGlobalSections_toSpecZero_assoc, ← Spec.map_comp]
  have H : CommRingCat.ofHom (algebraMap ℂ (gr ℂ 0)) ≫
      CommRingCat.ofHom ((poleΓ i).comp (algebraMap (gr ℂ 0) _)) = (Scheme.ΓSpecIso (.of ℂ)).inv := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change (Scheme.ΓSpecIso (.of ℂ)).inv.hom (poleEval i (MvPolynomial.C r)) = _
    simp [poleEval]
  rw [H]
  simp

private def s (i : Fin 2) : B ⟶ Y :=
  pullback.lift (pB ≫ pole i) (𝟙 B) (by simp [Category.assoc, pole_over])

private lemma s_over (i : Fin 2) : s i ≫ π = 𝟙 B :=
  pullback.lift_snd _ _ _

private lemma pole_preimage (i j : Fin 2) :
    (pole i) ⁻¹ᵁ (Proj.basicOpen (gr ℂ) (xi ℂ j)) = if j = i then ⊤ else ⊥ := by
  rw [pole, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ (show 0 < (1 : ℕ) by decide) (xi_mem ℂ j)]
  by_cases h : j = i <;> simp [poleΓ, poleEval, xi, h]

private lemma pole_disjoint : Disjoint (Set.range (s 0)) (Set.range (s 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  have H : pole 1 (pB b) = pole 0 (pB a) := by
    have hh := congrArg (pullback.fst pP pB) hb
    change (s 1 ≫ pullback.fst pP pB) b =
      (s 0 ≫ pullback.fst pP pB) a at hh
    rw [show s 1 ≫ pullback.fst pP pB = pB ≫ pole 1 from pullback.lift_fst _ _ _,
      show s 0 ≫ pullback.fst pP pB = pB ≫ pole 0 from pullback.lift_fst _ _ _] at hh
    exact hh
  have ha : pB a ∈ (pole 0) ⁻¹ᵁ (Proj.basicOpen (gr ℂ) (xi ℂ 0)) := by
    simp [pole_preimage]
  change pole 0 (pB a) ∈ Proj.basicOpen (gr ℂ) (xi ℂ 0) at ha
  rw [← H] at ha
  change pB b ∈ (pole 1) ⁻¹ᵁ (Proj.basicOpen (gr ℂ) (xi ℂ 0)) at ha
  simpa [pole_preimage] using ha

private lemma Y_surjective : Surjective π := by
  constructor
  intro x
  refine ⟨s 0 x, ?_⟩
  exact congrArg (fun f : B ⟶ B => f x) (s_over 0)

private lemma kernel_app_surj_of_empty {S X : Scheme} (s : S ⟶ X) (U : X.Opens)
    (h : s ⁻¹ᵁ U = ⊥) : Function.Surjective ((kernel.ι (η s)).app U) := by
  let G : X.Modules ⥤ AddCommGrpCat :=
    Scheme.Modules.toPresheaf X ⋙ (evaluation _ _).obj (op U)
  haveI : G.PreservesZeroMorphisms := by
    refine ⟨fun A B => ?_⟩
    rfl
  haveI : PreservesLimit (parallelPair (η s) 0) G := by
    dsimp [G]
    let Q := parallelPair (η s) 0 ⋙ Scheme.Modules.toPresheaf X
    haveI : ∀ k, HasLimit (Q.flip.obj k) := fun _ => inferInstance
    haveI := evaluation_preservesLimit Q (op U)
    exact comp_preservesLimit _ _
  let e := PreservesKernel.iso G (η s)
  have hf : G.map (η s) = 0 := by
    haveI : Subsingleton (G.obj ((pf s).obj (O S))) := by
      change Subsingleton Γ(S, s ⁻¹ᵁ U)
      rw [h]
      infer_instance
    ext x
    apply Subsingleton.elim
  intro x
  let y : (G.map (η s)).hom.ker := ⟨x, by rw [hf]; rfl⟩
  refine ⟨e.inv ((AddCommGrpCat.kernelIsoKer (G.map (η s))).inv y), ?_⟩
  change G.map (kernel.ι (η s)) (e.inv _) = x
  rw [← AddCommGrpCat.comp_apply, PreservesKernel.iso_inv_ι, ← AddCommGrpCat.comp_apply,
    AddCommGrpCat.kernelIsoKer_inv_comp_ι]
  rfl

private lemma epi_sum_of_disjoint {S X : Scheme} (s t : S ⟶ X)
    [IsClosedImmersion s] [IsClosedImmersion t]
    (hst : Disjoint (Set.range s) (Set.range t)) :
    Epi (biprod.desc (kernel.ι (η s)) (kernel.ι (η t))) := by
  let U : X.Opens := ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let V : X.Opens := ⟨(Set.range t)ᶜ, t.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hU : s ⁻¹ᵁ U = ⊥ := by ext x; simp [U]
  have hV : t ⁻¹ᵁ V = ⊥ := by ext x; simp [V]
  have hcover : ∀ W : X.Opens, W ≤ (W ⊓ U) ⊔ (W ⊓ V) := by
    intro W x hx
    change (x ∈ W ∧ x ∉ Set.range s) ∨ (x ∈ W ∧ x ∉ Set.range t)
    by_cases hs : x ∈ Set.range s
    · exact Or.inr ⟨hx, fun ht => Set.disjoint_left.mp hst hs ht⟩
    · exact Or.inl ⟨hx, hs⟩
  apply Preadditive.epi_of_cancel_zero
  intro M g hg
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  have local_zero (f : S ⟶ X) (T : X.Opens) (hT : f ⁻¹ᵁ T = ⊥)
      (hh : kernel.ι (η f) ≫ g = 0) (i : T ⟶ W) :
      M.presheaf.map i.op (g.app W x) = M.presheaf.map i.op 0 := by
    have H := g.mapPresheaf.naturality i.op
    have Hx := ConcreteCategory.congr_hom H x
    change g.app T ((O X).presheaf.map i.op x) =
      M.presheaf.map i.op (g.app W x) at Hx
    rw [map_zero, ← Hx]
    obtain ⟨y, hy⟩ := kernel_app_surj_of_empty f T hT ((O X).presheaf.map i.op x)
    change g.app T ((O X).presheaf.map i.op x) = 0
    rw [← hy, ← AddCommGrpCat.comp_apply, ← Scheme.Modules.Hom.comp_app, hh]
    rfl
  change g.app W x = 0
  apply F.eq_of_locally_eq₂ (homOfLE inf_le_left) (homOfLE inf_le_left) (hcover W)
  · apply local_zero s (W ⊓ U)
    · rw [Scheme.Hom.preimage_inf, hU, inf_bot_eq]
    · simpa using congrArg (biprod.inl ≫ ·) hg
  · apply local_zero t (W ⊓ V)
    · rw [Scheme.Hom.preimage_inf, hV, inf_bot_eq]
    · simpa using congrArg (biprod.inr ≫ ·) hg

private lemma d_epi : Epi (biprod.desc (kernel.ι (η (s 0))) (kernel.ι (η (s 1)))) := by
  haveI := Y_proper
  haveI (i : Fin 2) : IsClosedImmersion (s i) := by
    haveI : IsClosedImmersion (s i ≫ π) := by rw [s_over]; infer_instance
    exact IsClosedImmersion.of_comp (s i) π
  exact epi_sum_of_disjoint (s 0) (s 1) pole_disjoint

private abbrev I (i : Fin 2) : Y.Modules := kernel (η (s i))
private abbrev D : Y.Modules := I 0 ⊞ I 1
private abbrev d : D ⟶ O Y := biprod.desc (kernel.ι (η (s 0))) (kernel.ι (η (s 1)))

private def tY : Γ(Y, ⊤) := π.appTop ((Scheme.ΓSpecIso A).inv Polynomial.X)

private def times {X : Scheme} (r : Γ(X, ⊤)) (M : X.Modules) : M ⟶ M :=
  ⟨PresheafOfModules.homMk
    { app U := M.smul (X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r)
      naturality := by
        intro U V f
        have h : X.presheaf.map f
            (X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r) =
            X.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op r := by
          rw [← CommRingCat.comp_apply, ← CategoryTheory.Functor.map_comp]
          rfl
        rw [← h]
        exact (M.map_comp_smul f.unop _).symm }
    (by
      intro U a m
      let z : X.ringCatSheaf.obj.obj U :=
        X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r
      change z • (a • m) = a • (z • m)
      rw [smul_smul, smul_smul]
      exact congrArg (fun c : X.ringCatSheaf.obj.obj U => c • m)
        (@mul_comm (↑Γ(X, U.unop)) _ z a))⟩

private lemma times_app {X : Scheme} (r : Γ(X, ⊤)) (M : X.Modules)
    (U : X.Opens) (x : Γ(M, U)) :
    (times r M).app U x = X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r • x := rfl

private lemma times_natural {X : Scheme} (r : Γ(X, ⊤)) {M N : X.Modules} (u : M ⟶ N) :
    times r M ≫ u = u ≫ times r N := by
  ext U x
  simp only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply, times_app,
    Scheme.Modules.Hom.app_smul]

private lemma times_zero {X : Scheme} (M : X.Modules) : times 0 M = 0 := by
  ext U x
  simp [times_app]

private lemma pushforward_times {X S : Scheme} (f : X ⟶ S) (r : Γ(S, ⊤)) (M : X.Modules) :
    (pf f).map (times (f.appTop r) M) = times r ((pf f).obj M) := by
  ext U x
  let x' : Γ(M, f ⁻¹ᵁ U) := x
  change X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op (f.appTop r) • x' =
    f.app U (S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r) • x'
  have h := f.naturality (homOfLE (le_top : U ≤ ⊤)).op
  have hr := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) r
  congr 1
  exact hr.symm

private lemma pullback_times {X S : Scheme} (f : X ⟶ S) (r : Γ(S, ⊤)) (M : S.Modules) :
    (pb f).map (times r M) = times (f.appTop r) ((pb f).obj M) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, pushforward_times f r ((pb f).obj M),
    ]
  have hn := adj.unit.naturality (times r M)
  change times r M ≫ adj.unit.app M =
    adj.unit.app M ≫ (pf f).map ((pb f).map (times r M)) at hn
  exact hn.symm.trans (times_natural _ _)

private abbrev deformation {C : Type*} [Category C] [Abelian C]
    {D O : C} (d : D ⟶ O) (m : kernel d ⟶ kernel d) :=
  pushout (kernel.ι d) m

private lemma deformation_mono {C : Type*} [Category C] [Abelian C]
    {D O : C} (d : D ⟶ O) [Epi d] (m : kernel d ⟶ kernel d)
    (mD : D ⟶ D) (mO : O ⟶ O) [Mono mO]
    (hk : kernel.ι d ≫ mD = m ≫ kernel.ι d) (hd : d ≫ mO = mD ≫ d) :
    ∃ v : deformation d m ⟶ D, Mono v := by
  let i : D ⟶ deformation d m := pushout.inl _ _
  let j : kernel d ⟶ deformation d m := pushout.inr _ _
  let u : deformation d m ⟶ O := pushout.desc d 0 (by simp)
  let v : deformation d m ⟶ D := pushout.desc mD (kernel.ι d) hk
  have hj : j ≫ u = 0 := pushout.inr_desc _ _ _
  have hi : i ≫ u = d := pushout.inl_desc _ _ _
  have hc (K : CokernelCofork j) : kernel.ι d ≫ i ≫ K.π = 0 := by
    rw [show kernel.ι d ≫ i ≫ K.π = m ≫ j ≫ K.π from pushout.condition_assoc _]
    simp [CokernelCofork.condition]
  have cok : IsColimit (CokernelCofork.ofπ u hj) := by
    refine Cofork.IsColimit.mk _ (fun K => Abelian.epiDesc d (i ≫ K.π) (hc K)) ?_ ?_
    · intro K
      apply pushout.hom_ext
      · change pushout.inl _ _ ≫ u ≫ Abelian.epiDesc d (i ≫ K.π) (hc K) = _
        rw [← Category.assoc, show pushout.inl _ _ ≫ u = d from hi, Abelian.comp_epiDesc]
      · change j ≫ u ≫ Abelian.epiDesc d (i ≫ K.π) (hc K) = j ≫ K.π
        rw [← Category.assoc, hj, Limits.zero_comp, CokernelCofork.condition]
    · intro K q hq
      apply (cancel_epi d).1
      symm
      calc
        d ≫ Abelian.epiDesc d (i ≫ K.π) (hc K) = i ≫ K.π := Abelian.comp_epiDesc _ _ _
        _ = i ≫ (u ≫ q) := congrArg (i ≫ ·) hq.symm
        _ = d ≫ q := by rw [← Category.assoc, hi]
  haveI : Mono j := Abelian.mono_pushout_of_mono_f _ _
  have ker := Abelian.monoIsKernelOfCokernel _ cok
  have huv : u ≫ mO = v ≫ d := by
    apply pushout.hom_ext
    · rw [← Category.assoc, show pushout.inl _ _ ≫ u = d from hi, ← Category.assoc,
        show pushout.inl _ _ ≫ v = mD from pushout.inl_desc _ _ _]
      exact hd
    · rw [← Category.assoc, show pushout.inr _ _ ≫ u = 0 from hj, ← Category.assoc,
        show pushout.inr _ _ ≫ v = kernel.ι d from pushout.inr_desc _ _ _, Limits.zero_comp, kernel.condition]
  refine ⟨v, Preadditive.mono_of_cancel_zero _ (fun {W} q hq => ?_)⟩
  have hqu : q ≫ u = 0 := (cancel_mono mO).1 (by
    rw [Category.assoc, huv, ← Category.assoc, hq, Limits.zero_comp, Limits.zero_comp])
  obtain ⟨q', eq⟩ := KernelFork.IsLimit.lift' ker q hqu
  change q' ≫ j = q at eq
  have hv : j ≫ v = kernel.ι d := pushout.inr_desc _ _ _
  have hq' : q' = 0 := (cancel_mono (kernel.ι d)).1 (by rw [← hv, ← Category.assoc, eq, hq, Limits.zero_comp])
  rw [← eq, hq', Limits.zero_comp]

private lemma deformation_retract {C E : Type*} [Category C] [Abelian C]
    [Category E] [Abelian E] {D O : C} (d : D ⟶ O) [Epi d]
    (m : kernel d ⟶ kernel d) (H : C ⥤ E) [PreservesColimits H] [H.Additive]
    (hm : H.map m = 0) :
    ∃ (s : H.obj O ⟶ H.obj (deformation d m))
      (r : H.obj (deformation d m) ⟶ H.obj O), s ≫ r = 𝟙 _ := by
  let i : D ⟶ deformation d m := pushout.inl _ _
  let j : kernel d ⟶ deformation d m := pushout.inr _ _
  let u : deformation d m ⟶ O := pushout.desc d 0 (by simp)
  have hu : i ≫ u = d := pushout.inl_desc _ _ _
  have hki : H.map (kernel.ι d) ≫ H.map i = 0 := by
    rw [← H.map_comp, show kernel.ι d ≫ i = m ≫ j from pushout.condition,
      H.map_comp, hm, Limits.zero_comp]
  have cok := (CokernelCofork.isColimitMapCoconeEquiv _ H)
    (isColimitOfPreserves H (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel d)))
  let s : H.obj O ⟶ H.obj (deformation d m) := cok.desc (CokernelCofork.ofπ (H.map i) hki)
  have hs : H.map d ≫ s = H.map i :=
    Cofork.IsColimit.π_desc cok
  refine ⟨s, H.map u, (cancel_epi (H.map d)).1 ?_⟩
  rw [← Category.assoc, hs, ← H.map_comp, hu, Category.comp_id]

private lemma mono_times_unit {X : Scheme} [IsIntegral X] (r : Γ(X, ⊤))
    (hr : r ≠ 0) : Mono (times r (O X)) := by
  apply Preadditive.mono_of_cancel_zero
  intro M g hg
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change g.app U x = 0
  by_cases hU : U = ⊥
  · subst U
    haveI : Subsingleton Γ(O X, ⊥) := inferInstanceAs (Subsingleton Γ(X, ⊥))
    exact Subsingleton.elim _ _
  haveI : Nonempty U := Set.nonempty_coe_sort.mpr
    ((TopologicalSpace.Opens.ne_bot_iff_nonempty U).mp hU)
  let i : U ⟶ ⊤ := homOfLE le_top
  have hrU : X.presheaf.map i.op r ≠ 0 := by
    intro h
    exact hr (map_injective_of_isIntegral X i (h.trans (map_zero _).symm))
  have H := ConcreteCategory.congr_hom (congrArg (fun u => Scheme.Modules.Hom.app u U) hg) x
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app,
    AddCommGrpCat.comp_apply, AddCommGrpCat.zero_apply, times_app] at H
  exact (mul_eq_zero.mp H).resolve_left hrU

private lemma tY_nonzero : tY ≠ 0 := by
  intro h
  have hi : Function.Injective π.appTop := by
    intro x y hxy
    have H : π.appTop ≫ (s 0).appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, s_over, Scheme.Hom.id_appTop]
    exact (ConcreteCategory.congr_hom H x).symm.trans
      ((congrArg (s 0).appTop hxy).trans (ConcreteCategory.congr_hom H y))
  have H := hi (h.trans (map_zero _).symm)
  exact Polynomial.X_ne_zero ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).1
    (H.trans (map_zero _).symm))

private abbrev F : Y.Modules := pushout (kernel.ι d) (times tY (kernel d))

private lemma F_mono : ∃ u : F ⟶ D, Mono u := by
  letI := d_epi
  letI := Y_integral
  letI := mono_times_unit tY tY_nonzero
  exact deformation_mono d _ (times tY D) (times tY (O Y))
    ((times_natural tY (kernel.ι d)).symm) ((times_natural tY d).symm)

private def sectionPair {X : Scheme.{0}} {M : X.Modules} (u : M ⟶ O X ⊞ O X)
    (U : X.Opens) : Γ(M, U) →ₗ[Γ(X, U)] (Γ(X, U) × Γ(X, U)) where
  toFun x := ((u ≫ biprod.fst).app U x, (u ≫ biprod.snd).app U x)
  map_add' x y := Prod.ext (((u ≫ biprod.fst).app U).hom.map_add _ _)
    (((u ≫ biprod.snd).app U).hom.map_add _ _)
  map_smul' r x := Prod.ext ((u ≫ biprod.fst).app_smul r x)
    ((u ≫ biprod.snd).app_smul r x)

private lemma sectionPair_injective {X : Scheme.{0}} {M : X.Modules} (u : M ⟶ O X ⊞ O X)
    [Mono u] (U : X.Opens) : Function.Injective (sectionPair u U) := by
  let E : X.Modules ⥤ ModuleCat Γ(X, U) := SheafOfModules.evaluation X.ringCatSheaf (op U)
  haveI : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op U)))
  letI : E.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  letI : PreservesBinaryBiproducts E := preservesBinaryBiproducts_of_preservesBinaryProducts _
  let Q := E.obj (O X)
  let e : E.obj (O X ⊞ O X) ≅ ModuleCat.of Γ(X, U) (Q × Q) :=
    E.mapBiprod (O X) (O X) ≪≫ ModuleCat.biprodIsoProd Q Q
  have hfst : e.hom ≫ ModuleCat.ofHom (LinearMap.fst Γ(X, U) Q Q) = E.map biprod.fst := by
    rw [show e.hom = (E.mapBiprod (O X) (O X)).hom ≫ (ModuleCat.biprodIsoProd Q Q).hom from rfl,
      Category.assoc, ← ModuleCat.biprodIsoProd_inv_comp_fst, Iso.hom_inv_id_assoc,
      Functor.mapBiprod_hom, biprod.lift_fst]
  have hsnd : e.hom ≫ ModuleCat.ofHom (LinearMap.snd Γ(X, U) Q Q) = E.map biprod.snd := by
    rw [show e.hom = (E.mapBiprod (O X) (O X)).hom ≫ (ModuleCat.biprodIsoProd Q Q).hom from rfl,
      Category.assoc, ← ModuleCat.biprodIsoProd_inv_comp_snd, Iso.hom_inv_id_assoc,
      Functor.mapBiprod_hom, biprod.lift_snd]
  have he : ∀ x : Γ(M,U), sectionPair u U x = (E.map u ≫ e.hom) x := by
    intro x
    apply Prod.ext
    · change (E.map (u ≫ biprod.fst)) x =
        ((E.map u ≫ e.hom) ≫ ModuleCat.ofHom (LinearMap.fst Γ(X, U) Q Q)) x
      rw [Category.assoc, hfst, E.map_comp]
    · change (E.map (u ≫ biprod.snd)) x =
        ((E.map u ≫ e.hom) ≫ ModuleCat.ofHom (LinearMap.snd Γ(X, U) Q Q)) x
      rw [Category.assoc, hsnd, E.map_comp]
  intro x y h
  haveI := Functor.map_mono E u
  exact (ModuleCat.mono_iff_injective _).1 (inferInstance : Mono (E.map u ≫ e.hom))
    ((he x).symm.trans (h.trans (he y)))

private lemma torsionFree_stalk_of_mono {X : Scheme.{0}} [IsIntegral X] {M : X.Modules}
    (u : M ⟶ O X ⊞ O X) [Mono u] (x : X) :
    letI : Module (X.presheaf.stalk x) (M.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) M.val x
    Module.IsTorsionFree (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  letI : Module (X.presheaf.stalk x) (M.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) M.val x
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r z hz
  by_cases hr : r = 0
  · exact Or.inl hr
  refine Or.inr ?_
  obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hVU, hxV, b, rfl⟩ := M.presheaf.exists_le_germ_eq z hxU
  let i : V ⟶ U := homOfLE hVU
  have ha : X.presheaf.germ V x hxV (X.presheaf.map i.op a) = X.presheaf.germ U x hxU a :=
    X.presheaf.germ_res_apply i x hxV a
  have hz' : M.presheaf.germ V x hxV ((X.presheaf.map i.op a) • b) =
      M.presheaf.germ V x hxV 0 := by
    rw [map_zero]
    have hsm := PresheafOfModules.germ_smul (R := X.presheaf) M.val x V hxV (X.presheaf.map i.op a) b
    exact hsm.trans (ha.symm ▸ hz)
  obtain ⟨W, hxW, j, k, heq⟩ := M.presheaf.germ_eq x hxV hxV _ _ hz'
  rw [map_zero, Scheme.Modules.map_smul] at heq
  let s : Γ(X, W) := X.presheaf.map j.op (X.presheaf.map i.op a)
  have hs : s ≠ 0 := by
    intro hs
    apply hr
    rw [← ha, ← X.presheaf.germ_res_apply j x hxW, show X.presheaf.map j.op (X.presheaf.map i.op a) = 0 from hs,
      map_zero]
  haveI : Nonempty W := ⟨⟨x, hxW⟩⟩
  have hm := congrArg (sectionPair u W) heq
  rw [map_smul, map_zero] at hm
  have hzero : sectionPair u W (M.presheaf.map j.op b) = 0 := by
    apply Prod.ext
    · exact (mul_eq_zero.mp (congrArg Prod.fst hm)).resolve_left hs
    · exact (mul_eq_zero.mp (congrArg Prod.snd hm)).resolve_left hs
  have hb : M.presheaf.map j.op b = 0 :=
    sectionPair_injective u W (hzero.trans (map_zero _).symm)
  rw [← M.presheaf.germ_res_apply j x hxW, hb, map_zero]

private lemma base_PID (b : B) : IsPrincipalIdealRing (B.presheaf.stalk b) := by
  letI : b.asIdeal.IsPrime := b.isPrime
  letI : Algebra (Polynomial ℂ) (B.presheaf.stalk b) :=
    StructureSheaf.stalkAlgebra (Polynomial ℂ) b
  letI : IsLocalization b.asIdeal.primeCompl (B.presheaf.stalk b) :=
    StructureSheaf.IsLocalization.to_stalk (Polynomial ℂ) b
  constructor
  intro J
  obtain ⟨r, hr⟩ := IsPrincipalIdealRing.principal (J.under (Polynomial ℂ))
  refine ⟨algebraMap (Polynomial ℂ) (B.presheaf.stalk b) r, ?_⟩
  rw [← IsLocalization.map_under b.asIdeal.primeCompl _ J, hr, Ideal.map_span, Set.image_singleton]

private lemma flatOver_of_mono {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ B) [Flat π]
    {M : X.Modules} (u : M ⟶ O X ⊞ O X) [Mono u] :
    OMA.S_mo_165079.FlatOver π M := by
  intro x
  let S := X.presheaf.stalk x
  let R := B.presheaf.stalk (π x)
  let T := M.presheaf.stalk x
  letI : Module (X.presheaf.stalk x) (M.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) M.val x
  letI : Algebra R S := (π.stalkMap x).hom.toAlgebra
  letI : Module R T := Module.compHom T (π.stalkMap x).hom
  change Module.Flat R T
  letI : IsPrincipalIdealRing R := base_PID (π x)
  letI : IsDomain R := by
    haveI : IsIntegral B := inferInstanceAs (IsIntegral (Spec (CommRingCat.of (Polynomial ℂ))))
    exact inferInstanceAs (IsDomain (B.presheaf.stalk (π x)))
  letI : Module.Flat R S := Flat.stalkMap π x
  letI : Module.IsTorsionFree S T := torsionFree_stalk_of_mono u x
  have hinj : Function.Injective (π.stalkMap x).hom := by
    apply (injective_iff_map_eq_zero _).2
    intro r hr
    by_contra h
    have hs : (r : R) • (1 : S) = 0 := by change (π.stalkMap x).hom r * 1 = 0; simp [hr]
    exact one_ne_zero ((IsRegular.of_ne_zero h).isSMulRegular (hs.trans (smul_zero _).symm))
  letI : Module.IsTorsionFree R T :=
    Module.IsTorsionFree.comap (π.stalkMap x).hom
      (fun _ h => IsRegular.of_ne_zero (fun h0 => (isRegular_iff_ne_zero.mp h) (hinj (h0.trans (map_zero _).symm))))
      (fun _ _ => rfl)
  infer_instance

private lemma F_mono_unit : ∃ u : F ⟶ O Y ⊞ O Y, Mono u := by
  obtain ⟨u, hu⟩ := F_mono
  exact ⟨u ≫ biprod.map (kernel.ι (η (s 0))) (kernel.ι (η (s 1))), inferInstance⟩

private lemma F_flat : FlatOver π F := by
  letI := Y_integral
  letI := Y_flat
  obtain ⟨u, hu⟩ := F_mono_unit
  exact flatOver_of_mono π u

open TopologicalSpace
private abbrev res {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] :=
  Scheme.Modules.restrictFunctor f

private def restrict_pushforward {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) :
    pf f ⋙ res U.ι ≅ res (f ⁻¹ᵁ U).ι ⋙ pf (f ∣_ U) := by
  haveI : (U.ι.opensFunctor ⋙ Opens.map f.base).IsContinuous
      (Opens.grothendieckTopology U.toScheme) (Opens.grothendieckTopology X) :=
    Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology Y) _
  haveI : (Opens.map (f ∣_ U).base ⋙ (f ⁻¹ᵁ U).ι.opensFunctor).IsContinuous
      (Opens.grothendieckTopology U.toScheme) (Opens.grothendieckTopology X) :=
    Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology (f ⁻¹ᵁ U).toScheme) _
  refine (SheafOfModules.pushforwardComp _ _) ≪≫ ?_ ≪≫ (SheafOfModules.pushforwardComp _ _).symm
  refine SheafOfModules.pushforwardCongr₂ _ (NatIso.ofComponents
    (fun V => eqToIso (image_morphismRestrict_preimage f U V))) ?_
  ext V x
  change ((U.ι.appIso V.unop).inv ≫ f.app (U.ι ''ᵁ V.unop) ≫
      X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U V.unop)).op) x =
    ((f ∣_ U).app V.unop ≫ ((f ⁻¹ᵁ U).ι.appIso ((f ∣_ U) ⁻¹ᵁ V.unop)).inv) x
  rw [Scheme.Opens.ι_appIso, Scheme.Opens.ι_appIso, Iso.refl_inv, Iso.refl_inv]
  simp only [CommRingCat.comp_apply, morphismRestrict_app]
  rfl

private def restrict_iso_pushforward {X Y : Scheme.{0}} (e : X ≅ Y) :
    res e.inv ≅ pf e.hom := by
  exact (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight ((Scheme.Modules.pushforwardCongr e.hom_inv_id ≪≫
      Scheme.Modules.pushforwardId _).symm ≪≫ (Scheme.Modules.pushforwardComp _ _).symm) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Scheme.Modules.restrictFunctorAdjCounitIso _) ≪≫
    Functor.rightUnitor _

private lemma affine_pushforward_unit {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) : ((pf f).obj (O X)).IsQuasicoherent := by
  open Scheme.Modules in
  let g := Spec.map f.appTop
  let M := (pf g).obj (O (Spec Γ(X, ⊤)))
  haveI : IsIso M.fromTildeΓ := isIso_fromTildeΓ_pushforward f.appTop (O _)
  haveI : M.IsQuasicoherent := (isQuasicoherent_iff_isIso_fromTildeΓ _).2 inferInstance
  let e : pf f ⋙ res Y.isoSpec.inv ≅ res X.isoSpec.inv ⋙ pf g :=
    Functor.isoWhiskerLeft _ (restrict_iso_pushforward Y.isoSpec) ≪≫
      pushforwardComp _ _ ≪≫ (pushforwardCongr (Scheme.isoSpec_hom_naturality f).symm) ≪≫
      (pushforwardComp _ _).symm ≪≫ Functor.isoWhiskerRight (restrict_iso_pushforward X.isoSpec).symm _
  let e' : (res Y.isoSpec.inv).obj ((pf f).obj (O X)) ≅ M :=
    e.app _ ≪≫ (pf g).mapIso (restrictUnitIso _)
  let e'' : (res Y.isoSpec.hom).obj M ≅ (pf f).obj (O X) :=
    (res Y.isoSpec.hom).mapIso e'.symm ≪≫
      ((restrictFunctorComp Y.isoSpec.hom Y.isoSpec.inv).symm ≪≫
        restrictFunctorCongr Y.isoSpec.hom_inv_id ≪≫ restrictFunctorId).app _
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso e'' inferInstance

set_option maxHeartbeats 1000000 in
private lemma restrict_pushforward_unit {X Y : Scheme.{0}} (f : X ⟶ Y) [IsAffineHom f]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    ((res hU.fromSpec).obj ((pf f).obj (O X))).IsQuasicoherent := by
  haveI : IsAffine U.toScheme := hU
  haveI : IsAffine (f ⁻¹ᵁ U).toScheme := hU.preimage f
  haveI := affine_pushforward_unit (f ∣_ U)
  let e : res hU.fromSpec ≅ res U.ι ⋙ res hU.isoSpec.inv :=
    Scheme.Modules.restrictFunctorComp _ _
  let e' : (res hU.fromSpec).obj ((pf f).obj (O X)) ≅
      (res hU.isoSpec.inv).obj ((pf (f ∣_ U)).obj (O (f ⁻¹ᵁ U).toScheme)) :=
    e.app _ ≪≫ (res hU.isoSpec.inv).mapIso ((restrict_pushforward f U).app _ ≪≫
      (pf (f ∣_ U)).mapIso (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι))
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso e'.symm inferInstance

private lemma res_preservesFiniteLimits {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] :
    PreservesFiniteLimits (res f) := by
  let P := Scheme.Modules.toPresheaf X
  haveI : ReflectsFiniteLimits P := reflectsFiniteLimits_of_reflectsIsomorphisms _
  haveI : PreservesFiniteLimits (res f ⋙ P) := by
    change PreservesFiniteLimits (Scheme.Modules.toPresheaf Y ⋙
      (Functor.whiskeringLeft _ _ Ab).obj f.opensFunctor.op)
    let W := (Functor.whiskeringLeft _ _ Ab).obj f.opensFunctor.op
    letI : PreservesFiniteLimits W := ⟨fun J _ _ =>
      preservesLimitsOfShape_of_evaluation W J fun V => by
        change PreservesLimitsOfShape J ((evaluation _ Ab).obj (f.opensFunctor.op.obj V))
        infer_instance⟩
    exact comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_reflects_of_preserves _ P
private abbrev ev {R : CommRingCat.{0}} (U : (Spec R).Opens) :=
  modulesSpecToSheaf ⋙ TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (op U)

private lemma ev_preserves {R : CommRingCat.{0}} (U : (Spec R).Opens) :
    PreservesFiniteLimits (ev U) := by
  let φ := ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map U.leTop.op).hom
  let E := SheafOfModules.evaluation (Spec R).ringCatSheaf (op U)
  let G := ModuleCat.restrictScalars.{0} φ
  let hG : PreservesLimitsOfSize.{0,0} G :=
    (ModuleCat.extendRestrictScalarsAdj φ).rightAdjoint_preservesLimits
  let hG' : PreservesFiniteLimits G := ⟨fun J _ _ => hG.preservesLimitsOfShape⟩
  change PreservesFiniteLimits (E ⋙ G)
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ E G inferInstance hG' 

private lemma ev_kernel {R : CommRingCat.{0}} {M N : (Spec R).Modules} (f : M ⟶ N)
    (U : (Spec R).Opens) :
    Function.Injective ((ev U).map (kernel.ι f)) ∧
      Function.Exact ((ev U).map (kernel.ι f)) ((ev U).map f) := by
  let E := ev U
  letI : PreservesFiniteLimits E := ev_preserves U
  letI : E.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let e := PreservesKernel.iso E f ≪≫ ModuleCat.kernelIsoKer (E.map f)
  have he : e.inv ≫ E.map (kernel.ι f) = ModuleCat.ofHom ((E.map f).hom.ker.subtype) := by
    change (ModuleCat.kernelIsoKer (E.map f)).inv ≫ (PreservesKernel.iso E f).inv ≫
      E.map (kernel.ι f) = _
    rw [PreservesKernel.iso_inv_ι, ModuleCat.kernelIsoKer_inv_kernel_ι]
  have he' : ∀ a, (E.map (kernel.ι f)) a = (e.hom a).val := by
    intro a
    have h := congrArg (e.hom ≫ ·) he
    rw [Iso.hom_inv_id_assoc] at h
    exact congr($h a)
  constructor
  · intro a b h
    rw [he', he'] at h
    exact (ModuleCat.mono_iff_injective e.hom).1 inferInstance (Subtype.ext h)
  · intro b
    constructor
    · intro hb
      refine ⟨e.inv ⟨b, hb⟩, ?_⟩
      exact congr($he ⟨b, hb⟩)
    · rintro ⟨a, rfl⟩
      rw [he']
      exact (e.hom a).property

set_option maxHeartbeats 700000 in
private lemma affine_kernel_qc {R : CommRingCat.{0}} {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) : (kernel f).IsQuasicoherent := by
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).2
  apply (isIso_fromTildeΓ_iff_isLocalizing _).2
  intro r
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen r
  let i := U.leTop.op
  let S := Submonoid.powers r
  let a := ((modulesSpecToSheaf.obj M).obj.map i).hom
  let b := ((modulesSpecToSheaf.obj N).obj.map i).hom
  let c := ((modulesSpecToSheaf.obj (kernel f)).obj.map i).hom
  haveI : IsLocalizedModule S a :=
    (isIso_fromTildeΓ_iff_isLocalizing M).1 inferInstance r
  haveI : IsLocalizedModule S b :=
    (isIso_fromTildeΓ_iff_isLocalizing N).1 inferInstance r
  let mt := (ev (⊤ : (Spec R).Opens)).map (kernel.ι f)
  let mu := (ev U).map (kernel.ι f)
  let ft := (ev (⊤ : (Spec R).Opens)).map f
  let fu := (ev U).map f
  have ht : Function.Injective mt ∧ Function.Exact mt ft := ev_kernel f ⊤
  have hu : Function.Injective mu ∧ Function.Exact mu fu := ev_kernel f U
  have ha : ∀ x, a (mt x) = mu (c x) := fun x =>
    by
      have h := (modulesSpecToSheaf.map (kernel.ι f)).hom.naturality i
      exact (congrArg (fun g => g x) h).symm
  have hb : ∀ x, b (ft x) = fu (a x) := fun x =>
    by
      have h := (modulesSpecToSheaf.map f).hom.naturality i
      exact (congrArg (fun g => g x) h).symm
  change IsLocalizedModule S c
  constructor
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact ((kernel f).isUnit_algebraMap_end_of_le_basicOpen r le_rfl).pow n
  · intro y
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj S a (mu y)
    have hx : b (ft x) = 0 := by
      have hzero : fu (mu y) = 0 := (hu.2 _).2 ⟨y, rfl⟩
      have hscale : fu (s.val • mu y) = s.val • fu (mu y) := fu.hom.map_smul _ _
      exact (hb x).trans ((congrArg (fun v => fu v) hs.symm).trans
        (hscale.trans ((congrArg (s.val • ·) hzero).trans (smul_zero _))))
    obtain ⟨t, ht'⟩ := (IsLocalizedModule.eq_zero_iff S b).1 hx
    have htx : ft (t • x) = 0 := by
      exact (ft.hom.map_smul t.val x).trans ht'
    obtain ⟨z, hz⟩ := (ht.2 _).1 htx
    refine ⟨⟨z, t * s⟩, hu.1 ?_⟩
    have ht₁ : mu ((t * s) • y) = t.val • (s.val • mu y) :=
      (mu.hom.map_smul (t.val * s.val) y).trans (mul_smul _ _ _)
    have ht₂ : t.val • (s.val • mu y) = a (t • x) :=
      (congrArg (t.val • ·) hs).trans (a.map_smul t.val x).symm
    exact ht₁.trans (ht₂.trans ((congrArg (fun v => a v) hz.symm).trans (ha z)))
  · intro x y h
    have h' : a (mt x) = a (mt y) :=
      (ha x).trans ((congrArg (fun v => mu v) h).trans (ha y).symm)
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists S a).1 h'
    refine ⟨s, ht.1 ?_⟩
    exact (mt.hom.map_smul s.val x).trans (hs.trans (mt.hom.map_smul s.val y).symm)

private def fromTildeIso {R : CommRingCat.{0}} (M : (Spec R).Modules) [M.IsQuasicoherent] :
    (tilde.functor R).obj ((moduleSpecΓFunctor (R := R)).obj M) ≅ M :=
  @asIso ((Spec R).Modules) _ _ _ (Scheme.Modules.fromTildeΓ (R := R) M)
    ((isQuasicoherent_iff_isIso_fromTildeΓ (R := R) M).1 inferInstance)

private lemma affine_biprod_qc {R : CommRingCat.{0}} {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] : (M ⊞ N).IsQuasicoherent := by
  let T := tilde.functor R
  letI : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let e := T.mapBiprod (moduleSpecΓFunctor.obj M) (moduleSpecΓFunctor.obj N) ≪≫
    biprod.mapIso (fromTildeIso (R := R) M) (fromTildeIso (R := R) N)
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso e
    (by change (tilde _).IsQuasicoherent; infer_instance)

private lemma affine_pushout_qc {R : CommRingCat.{0}} {M N P : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] [P.IsQuasicoherent] (f : M ⟶ N) (g : M ⟶ P) :
    (pushout f g).IsQuasicoherent := by
  let T := tilde.functor R
  let H := moduleSpecΓFunctor (R := R)
  let e : pushout (T.map (H.map f)) (T.map (H.map g)) ≅ pushout f g :=
    HasColimit.isoOfNatIso (spanIsoMk (fromTildeIso (R := R) M) (fromTildeIso (R := R) N)
      (fromTildeIso (R := R) P) (tilde.adjunction.counit.naturality f)
      (tilde.adjunction.counit.naturality g))
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso
    ((PreservesPushout.iso T _ _).symm ≪≫ e) (by change (tilde _).IsQuasicoherent; infer_instance)
private lemma finite_presentation_of_mono {R : CommRingCat.{0}} [IsNoetherianRing R]
    {M : (Spec R).Modules} [M.IsQuasicoherent] (u : M ⟶ O (Spec R) ⊞ O (Spec R))
    [Mono u] : ∃ P : M.Presentation, P.IsFinite := by
  let H := moduleSpecΓFunctor (R := R)
  let Q := H.obj (O (Spec R))
  letI : PreservesFiniteLimits H := ev_preserves ⊤
  letI : H.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  letI : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBinaryProducts _
  let e : H.obj (O (Spec R) ⊞ O (Spec R)) ≅ ModuleCat.of R (Q × Q) :=
    H.mapBiprod _ _ ≪≫ ModuleCat.biprodIsoProd _ _
  let eR : ModuleCat.of R R ≅ Q :=
    asIso (tilde.toOpen (ModuleCat.of R R) ⊤) ≪≫ H.mapIso tildeSelf
  letI : IsNoetherian R Q := isNoetherian_of_linearEquiv eR.toLinearEquiv
  haveI : Mono (H.map u) := Functor.map_mono H u
  haveI : IsNoetherian R (H.obj M) :=
    isNoetherian_of_injective (H.map u ≫ e.hom).hom
      ((ModuleCat.mono_iff_injective (H.map u ≫ e.hom)).1 inferInstance)
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (⊤ : Submodule R (H.obj M)))
  letI : Finite ↥(↑s : Set (H.obj M)) := s.finite_toSet
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian
    (LinearMap.ker (Finsupp.linearCombination R ((↑) : ↥(↑s : Set (H.obj M)) → H.obj M)))
  let P := presentationTilde (H.obj M) (↑s) hs (↑t) ht
  let eM : tilde (H.obj M) ≅ M := fromTildeIso (R := R) M
  let Q := @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ eM.hom
    (Iso.isIso_hom eM) P
  refine ⟨Q, ⟨⟨?_⟩, ⟨?_⟩⟩⟩
  · exact s.finite_toSet
  · exact t.finite_toSet

private abbrev resAffine {X : Scheme.{0}} (U : X.affineOpens) :=
  @res (Spec Γ(X, U.1)) X U.2.fromSpec (IsAffineOpen.isOpenImmersion_fromSpec U.2)

private lemma finite_presentation_affine_cover {X : Scheme.{0}} {M : X.Modules}
    (h : ∀ U : X.affineOpens, ∃ P : ((resAffine U).obj M).Presentation, P.IsFinite) :
    M.IsFinitePresentation := by
  choose P hP using h
  let T (U : X.affineOpens) := res U.2.isoSpec.hom ⋙ (Scheme.Modules.overEquiv U.1).inverse
  have hT (U : X.affineOpens) : PreservesColimitsOfSize.{0,0} (T U) := by
    dsimp only [T]
    exact comp_preservesColimits _ _
  let e (U : X.affineOpens) :
      SheafOfModules.unit (X.ringCatSheaf.over U.1) ≅ (T U).obj (O (Spec Γ(X, U.1))) :=
    (U.1.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm ≪≫
      (Scheme.Modules.overEquiv U.1).inverse.mapIso (Scheme.Modules.restrictUnitIso U.2.isoSpec.hom).symm
  let i (U : X.affineOpens) : (resAffine U ⋙ T U).obj M ≅ M.over U.1 := by
    letI : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
    letI : IsOpenImmersion (U.2.isoSpec.hom ≫ U.2.fromSpec) :=
      (show IsOpenImmersion U.1.ι from inferInstance) |> fun h =>
        U.2.isoSpec_hom_fromSpec.symm ▸ h
    exact (Scheme.Modules.overEquiv U.1).inverse.mapIso
      (((Scheme.Modules.restrictFunctorComp U.2.isoSpec.hom U.2.fromSpec).symm ≪≫
        Scheme.Modules.restrictFunctorCongr U.2.isoSpec_hom_fromSpec ≪≫
        (Scheme.Modules.overFunctorEquiv U.1).symm).app M) ≪≫
      ((Scheme.Modules.overEquiv U.1).unitIso.app _).symm
  let q (U : X.affineOpens) : ((T U).obj ((resAffine U).obj M)).Presentation :=
    @SheafOfModules.Presentation.map _ _ _ _ _ _ _ _ _ _ _ _ _ (P U) (T U) (hT U) (e U)
  let p (U : X.affineOpens) : (M.over U.1).Presentation :=
    @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ (i U).hom
      (Iso.isIso_hom (i U)) (q U)
  have hp (U : X.affineOpens) : (p U).IsFinite := by
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · exact (hP U).isFiniteType_generators.finite
    · exact (hP U).isFiniteType_relations.finite
  refine ⟨⟨⟨X.affineOpens, Subtype.val, ?_, p⟩, ⟨hp⟩⟩⟩
  rw [Opens.coversTop_iff, IsOpenCover]
  apply top_le_iff.mp
  intro x hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx (⊤ : X.Opens).2
  exact (le_iSup (fun U : X.affineOpens => U.1) ⟨U, hU⟩) hxU
set_option maxHeartbeats 900000 in
private lemma F_finite : SheafOfModules.IsFinitePresentation F := by
  letI hProper : IsProper π := Y_proper
  letI hB : IsLocallyNoetherian B :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of (Polynomial ℂ))))
  letI : IsLocallyNoetherian Y :=
    @LocallyOfFiniteType.isLocallyNoetherian Y B π hProper.toLocallyOfFiniteType hB
  obtain ⟨u, hu⟩ := F_mono_unit
  apply finite_presentation_affine_cover
  intro U
  let R := Γ(Y, U.1)
  letI : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  let T := resAffine U
  letI : PreservesFiniteLimits T := res_preservesFiniteLimits U.2.fromSpec
  letI : T.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  letI : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBinaryProducts _
  letI : PreservesColimitsOfSize.{0,0} T :=
    inferInstanceAs (PreservesColimitsOfSize.{0,0} (resAffine U))
  letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  let eO : T.obj (O Y) ≅ O (Spec R) := Scheme.Modules.restrictUnitIso U.2.fromSpec
  letI : (T.obj (O Y)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso eO.symm
      ((isQuasicoherent_iff_isIso_fromTildeΓ (O (Spec R))).2 inferInstance)
  have hI (i : Fin 2) : (T.obj (I i)).IsQuasicoherent := by
    haveI : IsClosedImmersion (s i) := by
      haveI : IsClosedImmersion (s i ≫ π) := by rw [s_over]; infer_instance
      exact IsClosedImmersion.of_comp (s i) π
    letI : (T.obj ((pf (s i)).obj (O B))).IsQuasicoherent :=
      restrict_pushforward_unit (s i) U.1 U.2
    letI := affine_kernel_qc (T.map (η (s i)))
    exact (SheafOfModules.isQuasicoherent _).prop_of_iso
      (PreservesKernel.iso T (η (s i))).symm (by exact this)
  letI := hI 0
  letI := hI 1
  letI : (T.obj D).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso (T.mapBiprod (I 0) (I 1)).symm
      (affine_biprod_qc (M := T.obj (I 0)) (N := T.obj (I 1)))
  letI : (T.obj (kernel d)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso (PreservesKernel.iso T d).symm
      (affine_kernel_qc (T.map d))
  letI : (T.obj F).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso
      (PreservesPushout.iso T (kernel.ι d) (times tY (kernel d)))
      (affine_pushout_qc (T.map (kernel.ι d)) (T.map (times tY (kernel d))))
  let e := T.mapBiprod (O Y) (O Y) ≪≫ biprod.mapIso eO eO
  haveI : Mono (T.map u) := Functor.map_mono T u
  exact finite_presentation_of_mono (T.map u ≫ e.hom)

private lemma integral_split_surj {A D : Type*} [CommRing A] [CommRing D] [Nontrivial A]
    [IsDomain D] (f : A →+* D) (g : D →+* A) (h : g.comp f = RingHom.id A)
    (hi : f.IsIntegral) : Function.Surjective f := by
  letI : Algebra A D := f.toAlgebra
  letI : Algebra.IsIntegral A D := algebraMap_isIntegral_iff.mp hi
  have hgf (a : A) : g (f a) = a := DFunLike.congr_fun h a
  have hcomap : (RingHom.ker g).comap (algebraMap A D) = ⊥ := by
    ext a
    change g (f a) = 0 ↔ a ∈ (⊥ : Ideal A)
    simp [hgf]
  have hg : Function.Injective g :=
    (RingHom.injective_iff_ker_eq_bot g).mpr (Ideal.eq_bot_of_comap_eq_bot hcomap)
  exact fun d => ⟨g d, hg (hgf (g d))⟩

private lemma app_bijective_of_proper_section {X S : Scheme}
    [IsIntegral X] (f : X ⟶ S) [IsProper f] (s : S ⟶ X) (hs : s ≫ f = 𝟙 S)
    (U : S.Opens) (hU : IsAffineOpen U) : Function.Bijective (f.app U) := by
  by_cases h : U = ⊥
  · subst U
    haveI : Subsingleton Γ(X, f ⁻¹ᵁ ⊥) := by rw [Scheme.Hom.preimage_bot]; infer_instance
    exact ⟨Function.injective_of_subsingleton _, fun a => ⟨0, Subsingleton.elim _ _⟩⟩
  haveI : Nonempty U := Set.nonempty_coe_sort.mpr ((TopologicalSpace.Opens.ne_bot_iff_nonempty U).mp h)
  let f' := f ∣_ U
  have hpre : s ⁻¹ᵁ (f ⁻¹ᵁ U) = U := by
    change (s ≫ f) ⁻¹ᵁ U = U
    simp [hs]
  let s' : U.toScheme ⟶ (f ⁻¹ᵁ U).toScheme :=
    (S.isoOfEq hpre).inv ≫ (s ∣_ (f ⁻¹ᵁ U))
  have hs' : s' ≫ f' = 𝟙 _ := by
    apply (cancel_mono U.ι).mp
    dsimp [s', f']
    simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, hs, Category.comp_id,
      Scheme.isoOfEq_inv_ι, Category.id_comp]
  haveI : Nonempty (f ⁻¹ᵁ U).toScheme := Nonempty.map s' inferInstance
  haveI : IsIntegral (f ⁻¹ᵁ U).toScheme := isIntegral_of_isOpenImmersion (f ⁻¹ᵁ U).ι
  haveI : IsAffine U.toScheme := hU
  haveI : Nontrivial Γ(U.toScheme, ⊤) := f'.appTop.hom.domain_nontrivial
  have Hsec : s'.appTop.hom.comp f'.appTop.hom = RingHom.id _ := by
    change (f'.appTop ≫ s'.appTop).hom = _
    rw [← Scheme.Hom.comp_appTop, hs', Scheme.Hom.id_appTop]
    rfl
  have hinv : Function.LeftInverse (fun x => s'.appTop.hom x) (fun x => f'.appTop.hom x) :=
    DFunLike.congr_fun Hsec
  haveI hf' : IsIso f'.appTop := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨hinv.injective, ?_⟩
    exact integral_split_surj _ _ Hsec (isIntegral_appTop_of_universallyClosed f')
  have hf : IsIso (f.app U) := by
    have eq := morphismRestrict_appTop f U
    haveI : IsIso (f.app (U.ι ''ᵁ ⊤) ≫
        X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op) :=
      eq ▸ hf'
    haveI : IsIso (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op) := by
      haveI : IsIso (eqToHom (image_morphismRestrict_preimage f U ⊤)).op := inferInstance
      infer_instance
    have H := IsIso.of_isIso_comp_right (f.app (U.ι ''ᵁ ⊤))
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op)
    rwa [U.ι_image_top] at H
  exact ConcreteCategory.bijective_of_isIso _

private lemma η_iso_of_proper_section {X S : Scheme} [IsIntegral X]
    (f : X ⟶ S) [IsProper f] (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) : IsIso (η f) := by
  let F : TopCat.Sheaf Ab S := ⟨(O S).presheaf, (O S).isSheaf⟩
  let G : TopCat.Sheaf Ab S := ⟨((pf f).obj (O X)).presheaf, ((pf f).obj (O X)).isSheaf⟩
  let v : F ⟶ G := ⟨(η f).mapPresheaf⟩
  haveI hv : IsIso v := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := fun U : {U : S.Opens // IsAffineOpen U} => U.1)
    · have e : Set.range (fun U : S.affineOpens => U.val) = S.affineOpens :=
        Subtype.range_coe_subtype
      change TopologicalSpace.Opens.IsBasis (Set.range (fun U : S.affineOpens => U.val))
      rw [e]
      exact S.isBasis_affineOpens
    · intro U
      apply (ConcreteCategory.isIso_iff_bijective _).2
      exact app_bijective_of_proper_section f s hs U.1 U.2
  let G₀ : TopCat.Sheaf Ab S ⥤ TopCat.Presheaf Ab S := sheafToPresheaf _ _
  letI : IsIso v := hv
  have H : IsIso (G₀.map v) := Functor.map_isIso G₀ v
  haveI : IsIso ((Scheme.Modules.toPresheaf S).map (η f)) := H
  exact isIso_of_reflects_iso (η f) (Scheme.Modules.toPresheaf S)

private lemma pushed_ideal_zero {X S : Scheme} [IsIntegral X]
    (f : X ⟶ S) [IsProper f] (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) :
    IsZero ((pf f).obj (kernel (η s))) := by
  haveI := η_iso_of_proper_section f s hs
  let e : (pf f).obj ((pf s).obj (O S)) ≅ O S :=
    (Scheme.Modules.pushforwardComp s f).app (O S) ≪≫
      (Scheme.Modules.pushforwardCongr hs).app (O S) ≪≫
      (Scheme.Modules.pushforwardId S).app (O S)
  have he : η f ≫ (pf f).map (η s) ≫ e.hom = 𝟙 _ := by
    ext U x
    simp only [e, Iso.trans_hom, Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply,
      Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
      Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.pushforwardId_hom_app_app,
      Scheme.Modules.Hom.id_app, AddCommGrpCat.id_apply]
    have H {f g : S ⟶ S} (h : f = g) :
        f.app U ≫ S.presheaf.map (eqToHom (congrArg (fun k : S ⟶ S => k ⁻¹ᵁ U) h.symm)).op =
          g.app U := by
      subst g
      simp
    change S.presheaf.map (eqToHom
      (congrArg (fun k : S ⟶ S => k ⁻¹ᵁ U) hs.symm)).op
      (s.app (f ⁻¹ᵁ U) (f.app U x)) = x
    let x' : Γ(S, U) := x
    exact ConcreteCategory.congr_hom (H hs) x' 
  haveI : IsIso (η f ≫ (pf f).map (η s) ≫ e.hom) := he ▸ inferInstance
  haveI : IsIso ((pf f).map (η s) ≫ e.hom) := IsIso.of_isIso_comp_left (η f) _
  haveI : IsIso ((pf f).map (η s)) := IsIso.of_isIso_comp_right _ e.hom
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono ((pf f).map (kernel.ι (η s)))).1
  rw [Category.id_comp, Limits.zero_comp]
  apply (cancel_mono ((pf f).map (η s))).1
  rw [Limits.zero_comp, ← CategoryTheory.Functor.map_comp, kernel.condition, Functor.map_zero]


private lemma F_direct : IsZero ((pf π).obj F) := by
  letI := Y_integral
  letI := Y_proper
  obtain ⟨u, hu⟩ := F_mono
  letI : Mono u := hu
  apply IsZero.of_mono ((pf π).map u)
  have h₀ := pushed_ideal_zero π (s 0) (s_over 0)
  have h₁ := pushed_ideal_zero π (s 1) (s_over 1)
  letI : PreservesBinaryBiproducts (pf π) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  exact (Functor.mapBiprod (pf π) (I 0) (I 1)).isZero_iff.mpr
    ((biprod_isZero_iff _ _).mpr ⟨h₀, h₁⟩)

private abbrev eval₀ : A ⟶ CommRingCat.of ℂ :=
  CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℂ))
private lemma t_residue :
    (B.fromSpecResidueField b₀).appTop ((Scheme.ΓSpecIso A).inv Polynomial.X) = 0 := by
  let q := Spec.map eval₀
  change (B.fromSpecResidueField (q (⊥ : PrimeSpectrum ℂ))).appTop _ = 0
  rw [show (⊥ : PrimeSpectrum ℂ) = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
  let g := B.descResidueField (Scheme.stalkClosedPointTo q)
  have h : Spec.map g ≫ B.fromSpecResidueField (q (IsLocalRing.closedPoint ℂ)) = q :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField ℂ B q
  have hi : Function.Injective (Spec.map g).appTop := by
    intro x y hxy
    have Hx := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality g) x
    have Hy := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality g) y
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (B.residueField (q (IsLocalRing.closedPoint ℂ)))).hom).1 <|
      g.hom.injective (Hx.symm.trans (congrArg (Scheme.ΓSpecIso (.of ℂ)).hom hxy) |>.trans Hy)
  apply hi
  rw [map_zero, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h,
    ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp [eval₀]

private lemma t_fiber : (π.fiberι b₀).appTop tY = 0 := by
  rw [tY, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, π.fiber_fac,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, t_residue, map_zero]

private lemma pullback_unit_iso {X S : Scheme} (f : X ⟶ S)
    [(SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint]
    [(TopologicalSpace.Opens.map f.base).Final] :
    IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  let φ := f.toRingCatSheafHom
  rw [← ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _).bijective.of_comp_iff',
    ← (SheafOfModules.unitHomEquiv _).bijective.of_comp_iff']
  convert! (SheafOfModules.bijective_pushforwardSections (F := TopologicalSpace.Opens.map f.base)
    φ M).comp (SheafOfModules.unitHomEquiv _).bijective
  ext g : 1
  change ((SheafOfModules.pushforward φ).obj M).unitHomEquiv
    ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit φ ≫ g)) = _
  rw [Adjunction.homEquiv_naturality_right,
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (F := TopologicalSpace.Opens.map f.base) φ]
  exact (SheafOfModules.pushforwardSections_unitHomEquiv
    (F := TopologicalSpace.Opens.map f.base) φ g).symm

private lemma F_fiber_retract :
    ∃ (u : O (π.fiber b₀) ⟶ (pb (π.fiberι b₀)).obj F)
      (v : (pb (π.fiberι b₀)).obj F ⟶ O (π.fiber b₀)), u ≫ v = 𝟙 _ := by
  letI := d_epi
  let f := π.fiberι b₀
  have h := deformation_retract d (times tY (kernel d)) (pb f) (by
    rw [pullback_times, t_fiber, times_zero])
  letI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs ((pf f).IsRightAdjoint)
  let G := TopologicalSpace.Opens.map f.base
  letI : (Functor.fromPUnit.{0} (⊤ : Y.Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal isTerminalTop
  letI : (Functor.fromPUnit.{0} (⊤ : (π.fiber b₀).Opens)).Final :=
    Functor.final_fromPUnit_of_isTerminal isTerminalTop
  letI : (Functor.fromPUnit.{0} (⊤ : Y.Opens) ⋙ G).Final :=
    Functor.final_of_natIso (F := Functor.fromPUnit.{0} (⊤ : (π.fiber b₀).Opens))
      (Discrete.natIso (fun _ => Iso.refl _))
  letI : G.Final := Functor.final_of_final_comp (Functor.fromPUnit.{0} (⊤ : Y.Opens)) G
  let q : (pb f).obj (O Y) ⟶ O (π.fiber b₀) :=
    SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom
  haveI : IsIso q := pullback_unit_iso f
  obtain ⟨u, v, huv⟩ := h
  exact ⟨inv q ≫ u, v ≫ q, by simp [Category.assoc, huv, ← Category.assoc u v q]⟩

private lemma zero_locallyFree {X : Scheme} {M : X.Modules} (h : IsZero M) :
    SheafOfModules.IsLocallyFree M := by
  let σ : M.GeneratingSections :=
    ⟨Empty, Empty.elim, h.epi _⟩
  refine ⟨σ.localGeneratorsData, ⟨?_⟩⟩
  intro i
  have hZ : IsZero (M.over (σ.localGeneratorsData.X i)) := by
    rw [IsZero.iff_id_eq_zero] at h ⊢
    let G := SheafOfModules.overFunctor X.ringCatSheaf (σ.localGeneratorsData.X i)
    exact (G.map_id M).symm.trans (congrArg G.map h)
  have hW : IsZero (SheafOfModules.free
      (R := X.ringCatSheaf.over (σ.localGeneratorsData.X i))
      (σ.localGeneratorsData.generators i).I) := by
    rw [IsZero.iff_id_eq_zero]
    apply (SheafOfModules.freeHomEquiv _).injective
    funext j
    change Empty at j
    exact j.elim
  exact hW.isIso hZ _

private lemma fiber_unit_nonzero :
    ¬ IsZero ((pf (π.fiberToSpecResidueField b₀)).obj (O (π.fiber b₀))) := by
  let Z := π.fiber b₀
  let f := π.fiberToSpecResidueField b₀
  have hx : π (s 0 b₀) = b₀ := congrArg (fun g : B ⟶ B => g b₀) (s_over 0)
  let z : Z := (π.fiberHomeo b₀).symm ⟨s 0 b₀, hx⟩
  haveI : Nonempty (⊤ : Z.Opens) := ⟨⟨z, trivial⟩⟩
  intro h
  rw [IsZero.iff_id_eq_zero] at h
  have H := congrArg (fun g => Scheme.Modules.Hom.app g ⊤) h
  rw [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at H
  have H' := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom H)
    (1 : Γ(Z, f ⁻¹ᵁ ⊤))
  have HH : (1 : Γ(Z, f ⁻¹ᵁ ⊤)) = 0 := H'
  rw [Scheme.Hom.preimage_top] at HH
  exact one_ne_zero HH

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165079.main) := by
  intro h
  letI := pB_smooth
  letI := Y_flat
  letI := Y_surjective
  haveI := h Y B (π ≫ pB) pB π rfl B_quasi (inferInstance : Nonempty B)
    B_curve Y_projective F F_finite F_flat (zero_locallyFree F_direct) b₀ b₀_closed
  have hZ := (asIso (comparison π F b₀)).isZero_iff.mp
    (Functor.map_isZero (pb (B.fromSpecResidueField b₀)) F_direct)
  obtain ⟨u, v, huv⟩ := F_fiber_retract
  apply fiber_unit_nonzero
  rw [IsZero.iff_id_eq_zero]
  rw [← CategoryTheory.Functor.map_id (pf (π.fiberToSpecResidueField b₀)), ← huv, CategoryTheory.Functor.map_comp]
  rw [hZ.eq_of_tgt ((pf (π.fiberToSpecResidueField b₀)).map u) 0, Limits.zero_comp]
