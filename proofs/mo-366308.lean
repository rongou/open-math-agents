import OMAStatements.S_mo_366308

/-
Crux (Stacks Project, Tag 081T). For schemes in universe u:

∀ {X U Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [IsLocallyNoetherian X]
    [AlgebraicGeometry.IsReduced X]
    (i : U ⟶ X) [IsOpenImmersion i] [QuasiCompact i] [IsSchemeTheoreticallyDominant i]
    (p : Y ⟶ X) [IsProper p] (s : U ⟶ Y) [IsSchemeTheoreticallyDominant s]
    (hs : IsPullback s (𝟙 U) p i),
    ∃ (B : Scheme.{u}) (q : B ⟶ Y) (I : X.IdealSheafData),
      Dense ((I.support : Set X)ᶜ) ∧ IsBlowup (q ≫ p) I
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_366308

universe u

private theorem localizationAway_uniformizer
    (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {π : R} (hπ : Irreducible π) :
    IsLocalization.Away π K := by
  change IsLocalization (Submonoid.powers π) K
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, n, rfl⟩
    exact IsLocalization.map_units K (⟨π ^ n, mem_nonZeroDivisors_iff_ne_zero.mpr
      (pow_ne_zero n hπ.ne_zero)⟩ : nonZeroDivisors R)
  · intro z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) z
    obtain ⟨n, e, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (mem_nonZeroDivisors_iff_ne_zero.mp b.2) hπ
    refine ⟨⟨(↑e⁻¹ : R) * a, ⟨π ^ n, n, rfl⟩⟩, ?_⟩
    apply mul_right_cancel₀ ((e.map (algebraMap R K)).ne_zero)
    change (z * algebraMap R K (π ^ n)) * algebraMap R K (↑e : R) =
      algebraMap R K ((↑e⁻¹ : R) * a) * algebraMap R K (↑e : R)
    rw [mul_assoc, ← map_mul, mul_comm (π ^ n), ← he, hab]
    rw [← map_mul, mul_comm (↑e⁻¹ : R) a, mul_assoc, Units.inv_mul, mul_one]
  · intro a b hab
    exact ⟨1, by simpa using IsFractionRing.injective R K hab⟩

private theorem specMap_isSchemeTheoreticallyDominant {R S : CommRingCat.{u}}
    (φ : R ⟶ S) (hφ : Function.Injective φ) : IsSchemeTheoreticallyDominant (Spec.map φ) := by
  have htop : Function.Injective (Spec.map φ).appTop := by
    intro x y hxy
    apply (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective
    apply hφ
    have h := Scheme.ΓSpecIso_naturality φ
    exact (ConcreteCategory.congr_hom h x).symm.trans
      ((congrArg (Scheme.ΓSpecIso S).hom hxy).trans (ConcreteCategory.congr_hom h y))
  rw [isSchemeTheoreticallyDominant_iff, Scheme.ker_of_isAffine,
    (RingHom.injective_iff_ker_eq_bot _).mp htop]
  exact Scheme.IdealSheafData.ext_of_isAffine (by simp)

private theorem section_isClosedImmersion {X Y : Scheme.{u}} (r : Y ⟶ X)
    [IsSeparated r] (a : X ⟶ Y) (ha : a ≫ r = 𝟙 X) : IsClosedImmersion a := by
  have : IsIso (a ≫ r) := by rw [ha]; infer_instance
  let j : X ⟶ pullback (a ≫ r) r :=
    pullback.lift (𝟙 X) a (Category.id_comp (a ≫ r))
  haveI : IsClosedImmersion j := by dsimp only [j]; infer_instance
  have hj : j ≫ pullback.snd (a ≫ r) r = a := pullback.lift_snd _ _ _
  rw [← hj]
  infer_instance

private theorem toImage_dominant {X Y : Scheme.{u}} (j : X ⟶ Y) [QuasiCompact j] :
    IsSchemeTheoreticallyDominant j.toImage := by
  haveI : QuasiCompact (j.toImage ≫ j.imageι) := by rw [j.toImage_imageι]; infer_instance
  haveI : QuasiCompact j.toImage := QuasiCompact.of_comp j.toImage j.imageι
  constructor
  let U (V : Y.affineOpens) : j.image.affineOpens :=
    ⟨j.imageι ⁻¹ᵁ V.1, V.2.preimage j.imageι⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U
    (j.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y)) fun V => ?_
  rw [j.toImage.ker_apply, Scheme.IdealSheafData.ideal_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (j.toImage_app_injective V)

private theorem graphClosure {S X D U : Scheme.{u}} (c : X ⟶ S) (d : D ⟶ S)
    [IsProper d] (i : U ⟶ X) [IsOpenImmersion i] [QuasiCompact i]
    (f : U ⟶ D) (hf : i ≫ c = f ≫ d) :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ X) (q : Y ⟶ D) (s : U ⟶ Y),
      IsProper p ∧ q ≫ d = p ≫ c ∧ s ≫ q = f ∧ IsSchemeTheoreticallyDominant s ∧ IsPullback s (𝟙 U) p i := by
  let P := pullback c d
  let p : P ⟶ X := pullback.fst c d
  let q : P ⟶ D := pullback.snd c d
  let j : U ⟶ P := pullback.lift i f hf
  let W := pullback p i
  let r : W ⟶ U := pullback.snd p i
  let v : W ⟶ P := pullback.fst p i
  let a : U ⟶ W := pullback.lift j (𝟙 U) (by rw [Category.id_comp]; exact pullback.lift_fst i f hf)
  have har : a ≫ r = 𝟙 U := pullback.lift_snd _ _ _
  have hav : a ≫ v = j := pullback.lift_fst _ _ _
  haveI : IsSeparated r := inferInstanceAs (IsSeparated (pullback.snd p i))
  haveI : IsClosedImmersion a := section_isClosedImmersion r a har
  haveI : IsOpenImmersion v := inferInstanceAs (IsOpenImmersion (pullback.fst p i))
  haveI : QuasiCompact v := inferInstanceAs (QuasiCompact (pullback.fst p i))
  haveI : QuasiCompact j := hav ▸ (inferInstance : QuasiCompact (a ≫ v))
  have h₁ : IsPullback a (𝟙 U) v j :=
    IsPullback.of_vert_isIso_mono ⟨by rw [hav, Category.id_comp]⟩
  let Y := j.image
  let k : Y ⟶ P := j.imageι
  let s : U ⟶ Y := j.toImage
  have h₂ : IsPullback a s v k := by
    apply isPullback_of_isClosedImmersion
    · rw [hav]; exact j.toImage_imageι.symm
    · apply Scheme.IdealSheafData.ext
      funext T
      rw [j.ker.ker_subschemeι, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
      exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion j a (𝟙 U) v h₁ T).symm
  have h₃ : IsPullback v r p i := IsPullback.of_hasPullback p i
  refine ⟨Y, k ≫ p, k ≫ q, s, ?_, ?_, ?_, toImage_dominant j, ?_⟩
  · haveI : IsProper p := inferInstanceAs (IsProper (pullback.fst c d))
    haveI : IsClosedImmersion k := inferInstanceAs (IsClosedImmersion j.imageι)
    infer_instance
  · simp only [Category.assoc, p, q, pullback.condition]
  · rw [← Category.assoc, j.toImage_imageι]
    exact pullback.lift_snd i f hf
  · simpa only [har] using h₂.flip.paste_vert h₃

open scoped nonZeroDivisors
open AlgebraicGeometry CategoryTheory Opposite

universe v
namespace BlowupChart
variable {A : Type u} [CommRing A]

private noncomputable def frac (a x : A) : Localization.Away a :=
  IsLocalization.mk' (Localization.Away a) x ⟨a, Submonoid.mem_powers a⟩

private theorem frac_mul (a x : A) :
    frac a x * algebraMap A (Localization.Away a) a =
      algebraMap A (Localization.Away a) x :=
  IsLocalization.mk'_spec (Localization.Away a) x ⟨a, Submonoid.mem_powers a⟩

noncomputable def chart (I : Ideal A) (a : A) : Subalgebra A (Localization.Away a) :=
  Algebra.adjoin A (Set.range (fun x : I => frac a x))

noncomputable def ratio (I : Ideal A) (a : A) (x : I) : chart I a :=
  ⟨frac a x, Algebra.subset_adjoin ⟨x, rfl⟩⟩

theorem ratio_mul (I : Ideal A) (a : A) (x : I) :
    ratio I a x * algebraMap A (chart I a) a = algebraMap A (chart I a) (x : A) := by
  apply Subtype.ext
  exact frac_mul a x

theorem map_ideal (I : Ideal A) {a : A} (ha : a ∈ I) :
    I.map (algebraMap A (chart I a)) = Ideal.span {algebraMap A (chart I a) a} := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact Ideal.mem_span_singleton'.mpr ⟨ratio I a ⟨x, hx⟩, ratio_mul I a ⟨x, hx⟩⟩
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ ha))

private theorem regular_of_injective {B C : Type*} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : Function.Injective f) {x : B} (hx : f x ∈ C⁰) : x ∈ B⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro y h
  apply hf
  rw [map_zero]
  apply (mem_nonZeroDivisors_iff_left.mp hx) (f y)
  rw [← map_mul, h, map_zero]

theorem image_regular (I : Ideal A) (a : A) {x : A} (hx : x ∈ A⁰) :
    algebraMap A (chart I a) x ∈ (chart I a)⁰ := by
  apply regular_of_injective (chart I a).val.toRingHom Subtype.val_injective
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers a) (Localization.Away a) hx

theorem generator_regular (I : Ideal A) (a : A) :
    algebraMap A (chart I a) a ∈ (chart I a)⁰ := by
  apply regular_of_injective (chart I a).val.toRingHom Subtype.val_injective
  exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).mem_nonZeroDivisors

theorem hom_subsingleton (I : Ideal A) (a : A) (S : Type v) [CommRing S] [Algebra A S]
    (ha : algebraMap A S a ∈ S⁰) (f g : chart I a →ₐ[A] S) : f = g := by
  have hfg : ∀ x : I, f (ratio I a x) = g (ratio I a x) := by
    intro x
    have h (k : chart I a →ₐ[A] S) :
        k (ratio I a x) * algebraMap A S a = algebraMap A S (x : A) := by
      simpa only [map_mul, AlgHom.commutes] using congrArg k (ratio_mul I a x)
    apply sub_eq_zero.mp
    apply (mul_right_mem_nonZeroDivisors_eq_zero_iff ha).mp
    rw [sub_mul, h f, h g, sub_self]
  ext ⟨x,hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      exact hfg z
  | algebraMap y => exact (f.commutes y).trans (g.commutes y).symm
  | add x y hx hy hx' hy' =>
      let x' : chart I a := ⟨x, hx⟩
      let y' : chart I a := ⟨y, hy⟩
      change f (x' + y') = g (x' + y')
      simp only [map_add, x', y', hx', hy']
  | mul x y hx hy hx' hy' =>
      let x' : chart I a := ⟨x, hx⟩
      let y' : chart I a := ⟨y, hy⟩
      change f (x' * y') = g (x' * y')
      simp only [map_mul, x', y', hx', hy']

theorem existsUnique_hom (I : Ideal A) (a : A) (S : Type v) [CommRing S] [Algebra A S]
    (ha : algebraMap A S a ∈ S⁰)
    (hI : I.map (algebraMap A S) ≤ Ideal.span {algebraMap A S a}) :
    ∃! f : chart I a →ₐ[A] S, True := by
  let S' := Localization.Away (algebraMap A S a)
  let j : S →ₐ[A] S' := IsScalarTower.toAlgHom A S S'
  have hj : Function.Injective j :=
    IsLocalization.injective S' (Submonoid.powers_le.mpr ha)
  have hunit : IsUnit (j (algebraMap A S a)) :=
    IsLocalization.Away.algebraMap_isUnit (S := S') (algebraMap A S a)
  let F : Localization.Away a →ₐ[A] S' := IsLocalization.Away.liftAlgHom a
    (f := Algebra.ofId A S') (by
      change IsUnit (algebraMap A S' a)
      rwa [j.commutes] at hunit)
  have hF : chart I a ≤ j.range.comap F := by
    apply Algebra.adjoin_le
    rintro y ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (hI (Ideal.mem_map_of_mem _ x.prop))
    change F (frac a x) ∈ j.range
    refine j.mem_range.mpr ⟨z, hunit.mul_left_inj.mp ?_⟩
    calc
      j z * j (algebraMap A S a) = F (algebraMap A (Localization.Away a) (x : A)) := by
        rw [← map_mul, hz, j.commutes, F.commutes]
      _ = _ := by
        rw [← frac_mul a (x : A), map_mul, F.commutes, j.commutes]
  let G := (F.comp (chart I a).val).codRestrict j.range fun x => hF x.prop
  refine ⟨(AlgEquiv.ofInjective j hj).symm.toAlgHom.comp G, trivial, ?_⟩
  intro f _
  exact hom_subsingleton I a S ha _ _

abbrev overlap (I : Ideal A) (a : A) (b : I) :=
  Localization.Away (ratio I a b)

theorem overlap_hom_subsingleton (I : Ideal A) (a : A) (b : I)
    (S : Type v) [CommRing S] [Algebra A S] (ha : algebraMap A S a ∈ S⁰)
    (f g : overlap I a b →ₐ[A] S) : f = g := by
  let j := IsScalarTower.toAlgHom A (chart I a) (overlap I a b)
  have h := hom_subsingleton I a S ha (f.comp j) (g.comp j)
  have heq : f.toRingHom = g.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers (ratio I a b))
      (congrArg AlgHom.toRingHom h)
  exact AlgHom.ext fun x => RingHom.congr_fun heq x

theorem overlap_existsUnique_hom (I : Ideal A) {a : A} (haI : a ∈ I) (b : I)
    (S : Type v) [CommRing S] [Algebra A S] (ha : algebraMap A S a ∈ S⁰)
    (hIa : I.map (algebraMap A S) ≤ Ideal.span {algebraMap A S a})
    (hIb : I.map (algebraMap A S) ≤ Ideal.span {algebraMap A S (b : A)}) :
    ∃! f : overlap I a b →ₐ[A] S, True := by
  obtain ⟨f, _, _⟩ := existsUnique_hom I a S ha hIa
  have hf : f (ratio I a b) * algebraMap A S a = algebraMap A S (b : A) := by
    simpa only [map_mul, AlgHom.commutes] using congrArg f (ratio_mul I a b)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hIb (Ideal.mem_map_of_mem _ haI))
  have hu : c * f (ratio I a b) = 1 := by
    apply sub_eq_zero.mp
    apply (mul_right_mem_nonZeroDivisors_eq_zero_iff ha).mp
    rw [sub_mul, one_mul, mul_assoc, hf, hc, sub_self]
  have hunit : IsUnit (f (ratio I a b)) := isUnit_of_mul_isUnit_right (hu ▸ isUnit_one)
  refine ⟨IsLocalization.Away.liftAlgHom _ hunit, trivial, ?_⟩
  intro g _
  exact overlap_hom_subsingleton I a b S ha _ _

theorem overlap_regular (I : Ideal A) (a : A) (b : I) :
    algebraMap A (overlap I a b) a ∈ (overlap I a b)⁰ := by
  rw [IsScalarTower.algebraMap_apply A (chart I a)]
  exact IsLocalization.nonZeroDivisors_le_comap
    (Submonoid.powers (ratio I a b)) (overlap I a b) (generator_regular I a)

theorem overlap_map_ideals (I : Ideal A) {a : A} (ha : a ∈ I) (b : I) :
    I.map (algebraMap A (overlap I a b)) = Ideal.span {algebraMap A (overlap I a b) a} ∧
      I.map (algebraMap A (overlap I a b)) =
        Ideal.span {algebraMap A (overlap I a b) (b : A)} := by
  let T := overlap I a b
  let j := IsScalarTower.toAlgHom A (chart I a) T
  have h₁ : I.map (algebraMap A T) = Ideal.span {algebraMap A T a} := by
    rw [IsScalarTower.algebraMap_eq A (chart I a) T, ← Ideal.map_map, map_ideal I ha,
      Ideal.map_span, Set.image_singleton, RingHom.comp_apply]
  refine ⟨h₁, h₁.trans ?_⟩
  have hab : j (ratio I a b) * algebraMap A T a = algebraMap A T (b : A) := by
    simpa only [map_mul, AlgHom.commutes] using congrArg j (ratio_mul I a b)
  have hunit : IsUnit (j (ratio I a b)) :=
    IsLocalization.Away.algebraMap_isUnit (S := T) (ratio I a b)
  have hspan : Ideal.span ({j (ratio I a b)} : Set T) = ⊤ :=
    Ideal.span_singleton_eq_top.mpr hunit
  rw [← hab, ← Ideal.span_singleton_mul_span_singleton, hspan, Ideal.top_mul]

noncomputable def overlapEquiv (I : Ideal A) (a b : I) :
    overlap I (a : A) b ≃ₐ[A] overlap I (b : A) a := by
  let T := overlap I (a : A) b
  let T' := overlap I (b : A) a
  obtain ⟨ha, hb⟩ := overlap_map_ideals I a.prop b
  obtain ⟨hb', ha'⟩ := overlap_map_ideals I b.prop a
  have hra : algebraMap A T (a : A) ∈ T⁰ := overlap_regular I a b
  have hrb' : algebraMap A T' (b : A) ∈ T'⁰ := overlap_regular I b a
  have hrb : algebraMap A T (b : A) ∈ T⁰ := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      ((ha.symm.trans hb).le (Ideal.mem_span_singleton_self (algebraMap A T (a : A))))
    exact (mul_mem_nonZeroDivisors.mp (hc ▸ hra)).2
  have hra' : algebraMap A T' (a : A) ∈ T'⁰ := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      ((hb'.symm.trans ha').le (Ideal.mem_span_singleton_self (algebraMap A T' (b : A))))
    exact (mul_mem_nonZeroDivisors.mp (hc ▸ hrb')).2
  let f := (overlap_existsUnique_hom I a.prop b T' hra' ha'.le hb'.le).exists.choose
  let g := (overlap_existsUnique_hom I b.prop a T hrb hb.le ha.le).exists.choose
  exact AlgEquiv.ofAlgHom f g (overlap_hom_subsingleton I b a T' hrb' _ _)
    (overlap_hom_subsingleton I a b T hra _ _)

section Schemes

variable {B : Type u} [CommRing B] {X : Scheme.{u}}

noncomputable def sectionsMap (f : X ⟶ Spec (CommRingCat.of A)) : A →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop).hom

theorem sectionsMap_comp (f : X ⟶ Spec (CommRingCat.of B)) (φ : A →+* B) :
    sectionsMap (f ≫ Spec.map (CommRingCat.ofHom φ)) = (sectionsMap f).comp φ := by
  unfold sectionsMap
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, CommRingCat.hom_comp, CommRingCat.hom_ofHom]

theorem sectionsMap_injective :
    Function.Injective (sectionsMap (A := A) (X := X)) := by
  intro f g h
  exact ext_to_Spec (CommRingCat.hom_ext h)

noncomputable def specLift (φ : A →+* Γ(X, ⊤)) : X ⟶ Spec (CommRingCat.of A) :=
  (ΓSpec.adjunction.homEquiv X (op (CommRingCat.of A))) (CommRingCat.ofHom φ).op

theorem sectionsMap_specLift (φ : A →+* Γ(X, ⊤)) : sectionsMap (specLift φ) = φ := by
  exact congrArg CommRingCat.Hom.hom
    (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom φ))

noncomputable def overSpecEquiv (f : X ⟶ Spec (CommRingCat.of A)) [Algebra A B] :
    letI : Algebra A Γ(X, ⊤) := (sectionsMap f).toAlgebra
    {g : X ⟶ Spec (CommRingCat.of B) //
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = f} ≃ (B →ₐ[A] Γ(X, ⊤)) := by
  letI : Algebra A Γ(X, ⊤) := (sectionsMap f).toAlgebra
  refine
    { toFun := fun g =>
        { toRingHom := sectionsMap g.1
          commutes' := fun a => RingHom.congr_fun
            ((sectionsMap_comp g.1 (algebraMap A B)).symm.trans (congrArg sectionsMap g.2)) a }
      invFun := fun g => ⟨specLift g.toRingHom, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply sectionsMap_injective
    rw [sectionsMap_comp, sectionsMap_specLift]
    change g.toRingHom.comp (algebraMap A B) = algebraMap A Γ(X, ⊤)
    exact g.comp_algebraMap
  · intro g
    apply Subtype.ext
    apply sectionsMap_injective
    exact sectionsMap_specLift _
  · intro g
    exact AlgHom.ext fun x => RingHom.congr_fun (sectionsMap_specLift _) x

theorem scheme_chart_factor (I : Ideal A) (a : A) (f : X ⟶ Spec (CommRingCat.of A))
    (ha : sectionsMap f a ∈ (Γ(X, ⊤))⁰)
    (hI : I.map (sectionsMap f) ≤ Ideal.span {sectionsMap f a}) :
    ∃! g : X ⟶ Spec (CommRingCat.of (chart I a)),
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap A (chart I a))) = f := by
  letI : Algebra A Γ(X, ⊤) := (sectionsMap f).toAlgebra
  obtain ⟨g, _, hu⟩ := existsUnique_hom I a Γ(X, ⊤) ha hI
  let e := overSpecEquiv (B := chart I a) f
  refine ⟨(e.symm g).1, (e.symm g).2, fun h hh => ?_⟩
  have heq : e ⟨h, hh⟩ = g := hu (e ⟨h, hh⟩) trivial
  exact congrArg Subtype.val (e.injective (heq.trans (e.apply_symm_apply g).symm))

end Schemes

theorem ratio_self (I : Ideal A) (a : I) :
    ratio I (a : A) a = 1 := by
  apply sub_eq_zero.mp
  apply (mul_right_mem_nonZeroDivisors_eq_zero_iff (generator_regular I (a : A))).mp
  rw [sub_mul, ratio_mul, one_mul, sub_self]

noncomputable def overlapInclusion (I : Ideal A) (a b : I) :
    Spec (CommRingCat.of (overlap I (a : A) b)) ⟶ Spec (CommRingCat.of (chart I (a : A))) :=
  Spec.map (CommRingCat.ofHom (algebraMap (chart I (a : A)) (overlap I (a : A) b)))

instance overlapInclusion_isOpenImmersion (I : Ideal A) (a b : I) :
    IsOpenImmersion (overlapInclusion I a b) :=
  IsOpenImmersion.of_isLocalization (ratio I (a : A) b)

noncomputable def overlapDiagonalEquiv (I : Ideal A) (a : I) :
    chart I (a : A) ≃ₐ[chart I (a : A)] overlap I (a : A) a :=
  IsLocalization.atUnit (chart I (a : A)) (overlap I (a : A) a) (ratio I (a : A) a)
    (by rw [ratio_self]; exact isUnit_one)

end BlowupChart

open CategoryTheory.Limits TopologicalSpace
namespace BlowupChart

variable {A : Type u} [CommRing A] (I : Ideal A)

noncomputable abbrev chartSpec (a : I) := Spec (CommRingCat.of (chart I (a : A)))
noncomputable abbrev overlapSpec (a b : I) := Spec (CommRingCat.of (overlap I (a : A) b))

noncomputable def baseMap (a : I) : chartSpec I a ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (chart I (a : A))))

noncomputable def transition (a b : I) : overlapSpec I a b ⟶ overlapSpec I b a :=
  Spec.map (CommRingCat.ofHom (overlapEquiv I b a).toRingHom)

theorem base_transition (a b : I) :
    transition I a b ≫ overlapInclusion I b a ≫ baseMap I b =
      overlapInclusion I a b ≫ baseMap I a := by
  simp only [transition, overlapInclusion, baseMap, ← Spec.map_comp]
  congr 1
  ext x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  change (overlapEquiv I b a) ((algebraMap (chart I (b : A)) (overlap I (b : A) a))
      (algebraMap A (chart I (b : A)) x)) =
      (algebraMap (chart I (a : A)) (overlap I (a : A) b))
        (algebraMap A (chart I (a : A)) x)
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    AlgEquiv.commutes]

theorem transition_self (a : I) : transition I a a = 𝟙 _ := by
  have h : (overlapEquiv I a a).toAlgHom = AlgHom.id A _ :=
    overlap_hom_subsingleton I a a _ (overlap_regular I a a) _ _
  unfold transition
  rw [← show Spec.map (𝟙 (CommRingCat.of (overlap I (a : A) a))) = 𝟙 _ from Spec.map_id _]
  congr 1
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)

instance overlapInclusion_isIso (a : I) : IsIso (overlapInclusion I a a) := by
  have h : (overlapDiagonalEquiv I a).toRingHom =
      algebraMap (chart I (a : A)) (overlap I (a : A) a) := by
    ext x
    change (overlapDiagonalEquiv I a) x = _
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using (overlapDiagonalEquiv I a).commutes x
  unfold overlapInclusion
  rw [← h]
  change IsIso (Spec.map (RingEquiv.toCommRingCatIso (overlapDiagonalEquiv I a).toRingEquiv).hom)
  infer_instance

theorem specMap_sections {B : Type u} [CommRing B] (φ : A →+* B) :
    sectionsMap (Spec.map (CommRingCat.ofHom φ)) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp φ := by
  rw [← Category.id_comp (Spec.map _), sectionsMap_comp]
  simp [sectionsMap]

theorem comp_regular {S T : Scheme.{u}} [IsAffine S] [IsAffine T] (h : S ⟶ T) [Flat h]
    {a : Γ(T, ⊤)} (ha : a ∈ (Γ(T, ⊤))⁰) : h.appTop.hom a ∈ (Γ(S, ⊤))⁰ := by
  letI : Algebra Γ(T, ⊤) Γ(S, ⊤) := h.appTop.hom.toAlgebra
  letI : Module.Flat Γ(T, ⊤) Γ(S, ⊤) := h.flat_appTop
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(S, ⊤)) ha
  change a • x = a • (0 : Γ(S, ⊤))
  rw [smul_zero]
  exact hx

theorem sections_precomp {S T : Scheme.{u}} (h : S ⟶ T) (f : T ⟶ Spec (CommRingCat.of A)) :
    sectionsMap (h ≫ f) = h.appTop.hom.comp (sectionsMap f) := by
  simp only [sectionsMap, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_assoc]

theorem chart_eq (a : I) {T : Scheme.{u}} {f g : T ⟶ chartSpec I a}
    (hfg : f ≫ baseMap I a = g ≫ baseMap I a)
    (hr : sectionsMap (f ≫ baseMap I a) (a : A) ∈ (Γ(T, ⊤))⁰) : f = g := by
  symm
  exact (scheme_chart_factor I a _ hr
    (by
      rw [baseMap, sectionsMap_comp, ← Ideal.map_map, map_ideal I a.prop,
        Ideal.map_span, Set.image_singleton]
      exact le_rfl)).unique hfg.symm rfl

theorem scheme_overlap_factor {T : Scheme.{u}} (a b : I) (f : T ⟶ Spec (CommRingCat.of A))
    (ha : sectionsMap f (a : A) ∈ (Γ(T, ⊤))⁰)
    (hIa : I.map (sectionsMap f) ≤ Ideal.span {sectionsMap f (a : A)})
    (hIb : I.map (sectionsMap f) ≤ Ideal.span {sectionsMap f (b : A)}) :
    ∃ g : T ⟶ overlapSpec I a b, g ≫ overlapInclusion I a b ≫ baseMap I a = f := by
  letI : Algebra A Γ(T, ⊤) := (sectionsMap f).toAlgebra
  obtain ⟨g, -, -⟩ := overlap_existsUnique_hom I a.prop b Γ(T, ⊤) ha hIa hIb
  have hbase : overlapInclusion I a b ≫ baseMap I a =
      Spec.map (CommRingCat.ofHom (algebraMap A (overlap I (a : A) b))) := by
    rw [overlapInclusion, baseMap, ← Spec.map_comp]
    rfl
  refine ⟨(overSpecEquiv f).symm g |>.val, ?_⟩
  rw [hbase]
  exact ((overSpecEquiv f).symm g).prop

theorem overlap_facts (a b : I) {T : Scheme.{u}} [IsAffine T]
    (h : T ⟶ overlapSpec I a b) [Flat h] :
    let F := sectionsMap (h ≫ overlapInclusion I a b ≫ baseMap I a)
    F (a : A) ∈ (Γ(T, ⊤))⁰ ∧ F (b : A) ∈ (Γ(T, ⊤))⁰ ∧
      I.map F = Ideal.span {F (a : A)} ∧ I.map F = Ideal.span {F (b : A)} := by
  let S := overlap I (a : A) b
  let ψ := algebraMap A S
  have hbase : overlapInclusion I a b ≫ baseMap I a =
      Spec.map (CommRingCat.ofHom ψ) := by
    rw [overlapInclusion, baseMap, ← Spec.map_comp]
    rfl
  have hab : sectionsMap (h ≫ overlapInclusion I a b ≫ baseMap I a) =
      (sectionsMap h).comp ψ := by rw [hbase, sectionsMap_comp]
  dsimp only
  rw [hab, ← Ideal.map_map]
  obtain ⟨ha, hb⟩ := overlap_map_ideals I a.prop b
  have hra : ψ (a : A) ∈ S⁰ := overlap_regular I a b
  have hrb : ψ (b : A) ∈ S⁰ := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      ((ha.symm.trans hb).le (Ideal.mem_span_singleton_self (ψ (a : A))))
    exact (mul_mem_nonZeroDivisors.mp (hc ▸ hra)).2
  have regular (x : S) (hx : x ∈ S⁰) : sectionsMap h x ∈ (Γ(T, ⊤))⁰ := by
    apply comp_regular h
    let e := (Scheme.ΓSpecIso (CommRingCat.of S)).symm.commRingCatIsoToRingEquiv
    apply regular_of_injective e.symm.toRingHom e.symm.injective
    change e.symm (e x) ∈ S⁰
    rwa [RingEquiv.symm_apply_apply]
  exact ⟨regular _ hra, regular _ hrb,
    by rw [ha, Ideal.map_span, Set.image_singleton]; rfl,
    by rw [hb, Ideal.map_span, Set.image_singleton]; rfl⟩

noncomputable abbrev triple (a b c : I) :=
  pullback (overlapInclusion I a b) (overlapInclusion I a c)

noncomputable def tripleBase (a b c : I) : triple I a b c ⟶ Spec (CommRingCat.of A) :=
  pullback.fst _ _ ≫ overlapInclusion I a b ≫ baseMap I a

theorem triple_facts (a b c : I) :
    let F := sectionsMap (tripleBase I a b c)
    (∀ k : I, k = a ∨ k = b ∨ k = c →
      F (k : A) ∈ (Γ(triple I a b c, ⊤))⁰ ∧ I.map F = Ideal.span {F (k : A)}) := by
  have e : tripleBase I a b c =
      pullback.snd (overlapInclusion I a b) (overlapInclusion I a c) ≫
        overlapInclusion I a c ≫ baseMap I a := by
    simp only [tripleBase, ← Category.assoc, pullback.condition]
  obtain ⟨ha, hb, ea, eb⟩ := overlap_facts I a b (pullback.fst
    (overlapInclusion I a b) (overlapInclusion I a c))
  obtain ⟨-, hc, -, ec⟩ := overlap_facts I a c (pullback.snd
    (overlapInclusion I a b) (overlapInclusion I a c))
  dsimp only
  intro k hk
  rcases hk with h | h | h <;> subst k
  · exact ⟨ha, ea⟩
  · exact ⟨hb, eb⟩
  · exact ⟨e.symm ▸ hc, e.symm ▸ ec⟩

noncomputable def tripleTransition (a b c : I) : triple I a b c ⟶ triple I b c a := by
  let P := triple I a b c
  let f := tripleBase I a b c
  let j : P ⟶ overlapSpec I b a := pullback.fst _ _ ≫ transition I a b
  have hj : j ≫ overlapInclusion I b a ≫ baseMap I b = f := by
    simp only [j, f, tripleBase, Category.assoc, base_transition]
  have hb := (triple_facts I a b c b (Or.inr (Or.inl rfl))).1
  have eb := (triple_facts I a b c b (Or.inr (Or.inl rfl))).2
  have ec := (triple_facts I a b c c (Or.inr (Or.inr rfl))).2
  let k := (scheme_overlap_factor I b c f hb eb.le ec.le).choose
  have hk : k ≫ overlapInclusion I b c ≫ baseMap I b = f :=
    (scheme_overlap_factor I b c f hb eb.le ec.le).choose_spec
  exact pullback.lift k j (chart_eq I b
    (by simpa only [Category.assoc, hk, hj]) (by simpa only [Category.assoc, hk] using hb))

theorem tripleTransition_snd (a b c : I) : tripleTransition I a b c ≫
    pullback.snd (overlapInclusion I b c) (overlapInclusion I b a) =
      pullback.fst (overlapInclusion I a b) (overlapInclusion I a c) ≫ transition I a b := by
  dsimp only [tripleTransition]
  rw [pullback.lift_snd]

theorem tripleTransition_base (a b c : I) :
    tripleTransition I a b c ≫ tripleBase I b c a = tripleBase I a b c := by
  unfold tripleBase
  rw [pullback.condition_assoc, ← Category.assoc, tripleTransition_snd,
    Category.assoc, base_transition]

theorem cocycle (a b c : I) :
    tripleTransition I a b c ≫ tripleTransition I b c a ≫ tripleTransition I c a b =
      𝟙 _ := by
  let q := tripleTransition I a b c ≫ tripleTransition I b c a ≫ tripleTransition I c a b
  have hq : q ≫ tripleBase I a b c = tripleBase I a b c := by
    simp only [q, Category.assoc, tripleTransition_base]
  have hr := (triple_facts I a b c a (Or.inl rfl)).1
  change q = 𝟙 _
  rw [← cancel_mono (pullback.fst (overlapInclusion I a b) (overlapInclusion I a c)),
    ← cancel_mono (overlapInclusion I a b)]
  simp only [Category.id_comp, Category.assoc]
  exact chart_eq I a (by simpa only [Category.assoc, tripleBase] using hq)
    (by simpa only [Category.assoc, tripleBase] using hq.symm ▸ hr)

noncomputable def glueData : Scheme.GlueData.{u} where
  J := I
  U := chartSpec I
  V := fun ab => overlapSpec I ab.1 ab.2
  f := overlapInclusion I
  f_id := overlapInclusion_isIso I
  t := transition I
  t_id := transition_self I
  t' := tripleTransition I
  t_fac := tripleTransition_snd I
  cocycle := cocycle I
  f_open := overlapInclusion_isOpenImmersion I

noncomputable abbrev blowup : Scheme.{u} := (glueData I).glued

noncomputable def blowupMap : blowup I ⟶ Spec (CommRingCat.of A) :=
  Multicoequalizer.desc (glueData I).toGlueData.diagram _ (baseMap I)
    (fun ab => (base_transition I ab.1 ab.2).symm)

theorem chart_blowupMap (a : I) : (glueData I).ι a ≫ blowupMap I = baseMap I a :=
  Multicoequalizer.π_desc _ _ _ _ _

end BlowupChart

open OMA.S_mo_366308

namespace BlowupChart

theorem ringEquiv_regular {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    {a : A} (ha : a ∈ A⁰) : e a ∈ B⁰ := by
  apply regular_of_injective e.symm.toRingHom e.symm.injective
  change e.symm (e a) ∈ A⁰
  rwa [e.symm_apply_apply]

theorem ideal_comap_top {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (I : Y.IdealSheafData) (f : X ⟶ Y) :
    (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom := by
  let J : X.IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop ((I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom)
  have hmap (L : X.IdealSheafData) :
      (L.map f).ideal ⟨⊤, isAffineOpen_top Y⟩ =
        (L.ideal ⟨⊤, isAffineOpen_top X⟩).comap f.appTop.hom := by
    exact Scheme.IdealSheafData.ideal_map_of_isAffineHom L f ⟨⊤, isAffineOpen_top Y⟩
  have hJ : J.ideal ⟨⊤, isAffineOpen_top X⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom := by simp [J]
  apply le_antisymm
  · have h : I ≤ J.map f := by
      apply Scheme.IdealSheafData.le_of_isAffine
      rw [hmap, hJ]
      exact Ideal.map_le_iff_le_comap.mp le_rfl
    rw [← hJ]
    exact (Scheme.IdealSheafData.le_map_iff_comap_le.mp h) _
  · apply Ideal.map_le_iff_le_comap.mpr
    have h := Scheme.IdealSheafData.le_map_comap I f ⟨⊤, isAffineOpen_top Y⟩
    rwa [hmap] at h

theorem principal_open_image {X T : Scheme.{u}} (J : X.IdealSheafData) (j : T ⟶ X)
    [IsOpenImmersion j] (V : T.affineOpens) :
    (∃ a, a ∈ (Γ(T, V))⁰ ∧ (J.comap j).ideal V = Ideal.span {a}) ↔
      ∃ a, a ∈ (Γ(X, j ''ᵁ V.1))⁰ ∧
        J.ideal ⟨j ''ᵁ V.1, V.2.image_of_isOpenImmersion j⟩ = Ideal.span {a} := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  let e := (j.appIso V.1).commRingCatIsoToRingEquiv
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨e.symm a, ringEquiv_regular e.symm ha, ?_⟩
    change Ideal.comap e.symm.toRingHom _ = _ at he
    have hm := congrArg (Ideal.comap e.toRingHom) he
    simp only [RingEquiv.toRingHom_eq_coe, Ideal.comap_of_equiv] at hm
    refine hm.trans ((Ideal.map_symm e).symm.trans ?_)
    rw [Ideal.map_span, Set.image_singleton]
  · rintro ⟨a, ha, he⟩
    refine ⟨e a, ringEquiv_regular e ha, ?_⟩
    rw [he]
    change Ideal.comap e.symm.toRingHom _ = _
    refine (Ideal.comap_symm e).trans ?_
    rw [Ideal.map_span, Set.image_singleton]

theorem cartier_of_openCover {X : Scheme.{u}} (J : X.IdealSheafData)
    (C : X.OpenCover) (h : ∀ i, IsCartierIdeal (J.comap (C.f i))) : IsCartierIdeal J := by
  intro x
  obtain ⟨i, y, rfl⟩ := C.exists_eq x
  obtain ⟨V, hyV, a, ha, he⟩ := h i y
  obtain ⟨r, hr, hir⟩ := (principal_open_image J (C.f i) V).mp ⟨a, ha, he⟩
  exact ⟨⟨_, V.2.image_of_isOpenImmersion (C.f i)⟩, ⟨y, hyV, rfl⟩, r, hr, hir⟩

theorem regular_principal_open {X : Scheme.{u}} [IsAffine X] (J : X.IdealSheafData)
    (a : Γ(X, ⊤)) (ha : a ∈ (Γ(X, ⊤))⁰)
    (he : J.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {a}) : IsCartierIdeal J :=
  fun _ => ⟨⟨⊤, isAffineOpen_top X⟩, trivial, a, ha, he⟩

variable {A : Type u} [CommRing A] (I : Ideal A)

noncomputable def specIdeal : (Spec (CommRingCat.of A)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)

theorem specIdeal_comap {T : Scheme.{u}} [IsAffine T] (f : T ⟶ Spec (CommRingCat.of A)) :
    ((specIdeal I).comap f).ideal ⟨⊤, isAffineOpen_top T⟩ = I.map (sectionsMap f) := by
  rw [ideal_comap_top]
  have htop : (specIdeal I).ideal ⟨⊤, isAffineOpen_top _⟩ =
      I.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom := by simp [specIdeal]
  rw [htop, Ideal.map_map]
  rfl

theorem chart_ideal {T : Scheme.{u}} (a : I) (g : T ⟶ chartSpec I a) :
    I.map (sectionsMap (g ≫ baseMap I a)) = Ideal.span {sectionsMap (g ≫ baseMap I a) a} := by
  simp only [baseMap, sectionsMap_comp, ← Ideal.map_map, map_ideal I a.prop, Ideal.map_span,
    Set.image_singleton, RingHom.comp_apply]

noncomputable def chartι (a : I) : chartSpec I a ⟶ blowup I := (glueData I).ι a

theorem blowup_cartier : IsCartierIdeal ((specIdeal I).comap (blowupMap I)) := by
  apply cartier_of_openCover _ (glueData I).openCover
  intro a
  change ↑I at a
  change IsCartierIdeal (((specIdeal I).comap (blowupMap I)).comap (chartι I a))
  rw [← Scheme.IdealSheafData.comap_comp]
  have e : chartι I a ≫ blowupMap I = baseMap I a := chart_blowupMap I a
  rw [e]
  apply regular_principal_open _ (sectionsMap (baseMap I a) a)
  · rw [baseMap, specMap_sections, RingHom.comp_apply]
    exact ringEquiv_regular (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv (generator_regular I a)
  · exact (specIdeal_comap I (baseMap I a)).trans (by
      simpa only [Category.id_comp] using chart_ideal I a (𝟙 _))

theorem glued_compat {T : Scheme.{u}} (a b : I)
    (f : T ⟶ chartSpec I a) (g : T ⟶ chartSpec I b)
    (he : f ≫ baseMap I a = g ≫ baseMap I b)
    (hr : sectionsMap (f ≫ baseMap I a) a ∈ (Γ(T, ⊤))⁰) :
    f ≫ chartι I a = g ≫ chartι I b := by
  let t := f ≫ baseMap I a
  have ha : I.map (sectionsMap t) = Ideal.span {sectionsMap t a} := chart_ideal I a f
  have hb : I.map (sectionsMap t) = Ideal.span {sectionsMap t b} := by
    rw [show t = g ≫ baseMap I b from he]
    exact chart_ideal I b g
  have hregb : sectionsMap t b ∈ (Γ(T, ⊤))⁰ := by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp
      ((ha.symm.trans hb).le (Ideal.mem_span_singleton_self (sectionsMap t a)))
    exact (mul_mem_nonZeroDivisors.mp (hk ▸ hr)).2
  obtain ⟨v, hv⟩ := scheme_overlap_factor I a b t hr ha.le hb.le
  have hf : v ≫ overlapInclusion I a b = f := chart_eq I a (by simpa only [Category.assoc] using hv)
    (by simpa only [Category.assoc, hv] using hr)
  have hg : (v ≫ transition I a b) ≫ overlapInclusion I b a = g := chart_eq I b
    (by simpa only [Category.assoc, base_transition, hv] using he)
    (by simpa only [Category.assoc, base_transition, hv] using hregb)
  rw [← hf, ← hg]
  simp only [Category.assoc]
  exact congrArg (fun z => v ≫ z) ((glueData I).glue_condition a b).symm

end BlowupChart

open TopologicalSpace
namespace BlowupChart

theorem flat_regular {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.Flat) {x : R} (hx : x ∈ R⁰) : f x ∈ S⁰ := by
  letI := f.toAlgebra
  letI : Module.Flat R S := hf
  rw [mem_nonZeroDivisors_iff_left]
  intro y hy
  apply Module.Flat.isSMulRegular_of_nonZeroDivisors hx
  change x • y = x • (0 : S)
  rwa [smul_zero]

theorem cartier_comap_open {X T : Scheme.{u}} (J : X.IdealSheafData) (j : T ⟶ X)
    [IsOpenImmersion j] (hJ : IsCartierIdeal J) : IsCartierIdeal (J.comap j) := by
  intro x
  obtain ⟨V, hxV, a, ha, he⟩ := hJ (j x)
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ j ⁻¹ᵁ V.1 from hxV) (j ⁻¹ᵁ V.1).2
  let W' : X.affineOpens := ⟨j ''ᵁ W, hW.image_of_isOpenImmersion j⟩
  have hle : W' ≤ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact hWV hy
  let res := X.presheaf.map (homOfLE (show W'.1 ≤ V.1 from hle)).op
  have hr : res.hom.Flat := by
    change ((𝟙 X : X ⟶ X).appLE V.1 W'.1 hle).hom.Flat
    exact (𝟙 X : X ⟶ X).flat_appLE V.2 W'.2 hle
  obtain ⟨r, hreg, hspan⟩ := (principal_open_image J j ⟨W, hW⟩).mpr
    ⟨res a, flat_regular _ hr ha, by
      change J.ideal W' = _
      rw [← J.map_ideal hle, he, Ideal.map_span, Set.image_singleton]
      rfl⟩
  exact ⟨⟨W,hW⟩, hxW, r, hreg, hspan⟩

theorem coefficient_outside_prime {A R : Type*} [CommRing A] [CommRing R] (I : Ideal A)
    (φ : A →+* R) {r : R} (hr : r ∈ R⁰)
    (hspan : I.map φ = Ideal.span {r}) (P : Ideal R) [P.IsPrime] :
    ∃ (a : I) (c : R), c ∉ P ∧ φ a = r * c := by
  by_contra h
  have hm : I.map φ ≤ Ideal.span {r} * P := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      (hspan.le (Ideal.mem_map_of_mem φ ha))
    rw [mul_comm c r] at hc
    refine Ideal.mem_span_singleton_mul.mpr ⟨c, ?_, hc⟩
    by_contra hn
    exact h ⟨⟨a, ha⟩, c, hn, hc.symm⟩
  obtain ⟨c, hc, he⟩ := Ideal.mem_span_singleton_mul.mp
    (hm (hspan.ge (Ideal.mem_span_singleton_self r)))
  have h1 : c = 1 := by
    apply sub_eq_zero.mp
    apply (mul_left_mem_nonZeroDivisors_eq_zero_iff hr).mp
    rw [mul_sub, mul_one, he, sub_self]
  exact Ideal.IsPrime.ne_top inferInstance (P.eq_top_of_isUnit_mem (h1 ▸ hc) isUnit_one)

theorem sections_precomp_localization {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    (m : R →+* S) (f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A)) :
    sectionsMap (Spec.map (CommRingCat.ofHom m) ≫ f) =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.comp
        (m.comp ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp (sectionsMap f))) := by
  rw [sections_precomp]
  have hm := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom m)
  have hm' : (Spec.map (CommRingCat.ofHom m)).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom m ≫
        (Scheme.ΓSpecIso (CommRingCat.of S)).inv := by
    rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of R)).inv]
    simpa only [Iso.inv_hom_id_assoc] using hm.symm
  rw [hm']
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_assoc]

theorem local_generator {A : Type u} [CommRing A] (I : Ideal A)
    {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of A))
    (h : IsCartierIdeal ((specIdeal I).comap g)) (x : T) :
    ∃ (V : Scheme.{u}) (j : V ⟶ T) (_ : IsAffine V) (_ : IsOpenImmersion j) (a : I),
      x ∈ Set.range j ∧
      sectionsMap (j ≫ g) a ∈ (Γ(V, ⊤))⁰ ∧
      I.map (sectionsMap (j ≫ g)) = Ideal.span {sectionsMap (j ≫ g) a} := by
  obtain ⟨U, hx, r, hr, hspan⟩ := h x
  let R := Γ(T, U)
  let j := U.2.fromSpec
  haveI : IsOpenImmersion j := U.2.isOpenImmersion_fromSpec
  let F := j ≫ g
  have eU : j ''ᵁ (⊤ : (Spec R).Opens) = U.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact TopologicalSpace.Opens.ext U.2.range_fromSpec
  have h0 : ∃ s, s ∈ (Γ(Spec R, ⊤))⁰ ∧ I.map (sectionsMap F) = Ideal.span {s} := by
    rw [← specIdeal_comap I F, Scheme.IdealSheafData.comap_comp]
    apply (principal_open_image _ j ⟨⊤, isAffineOpen_top _⟩).mpr
    have e : (⟨j ''ᵁ (⊤ : (Spec R).Opens), (isAffineOpen_top _).image_of_isOpenImmersion j⟩ :
        T.affineOpens) = U := Subtype.ext eU
    have hh : ∃ (s : Γ(T, U)), s ∈ (Γ(T, U))⁰ ∧ ((specIdeal I).comap g).ideal U = Ideal.span {s} :=
      ⟨r, hr, hspan⟩
    exact Eq.mpr (congrArg (fun V : T.affineOpens => ∃ (s : Γ(T, V)),
      s ∈ (Γ(T, V))⁰ ∧ ((specIdeal I).comap g).ideal V = Ideal.span {s}) e) hh
  obtain ⟨s, hs, he⟩ := h0
  let α := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  let φ := α.toRingHom.comp (sectionsMap F)
  have hφ : I.map φ = Ideal.span {α s} := by
    dsimp only [φ]
    rw [← Ideal.map_map, he, Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨y, hy⟩ : x ∈ Set.range j := U.2.range_fromSpec.symm ▸ hx
  change PrimeSpectrum R at y
  haveI := y.isPrime
  obtain ⟨a, c, hc, hac⟩ := coefficient_outside_prime I φ (ringEquiv_regular α hs) hφ y.asIdeal
  let S := Localization.Away c
  let m := algebraMap R S
  let v := Spec.map (CommRingCat.ofHom m)
  let β := (Scheme.ΓSpecIso (CommRingCat.of S)).symm.commRingCatIsoToRingEquiv
  have hyv : y ∈ Set.range v := (PrimeSpectrum.localization_away_comap_range S c).symm ▸ hc
  obtain ⟨z, hz⟩ := hyv
  have hsec : sectionsMap ((v ≫ j) ≫ g) = β.toRingHom.comp (m.comp φ) := by
    rw [Category.assoc, sections_precomp_localization]
    rfl
  have hum : IsUnit (m c) := IsLocalization.Away.algebraMap_isUnit c
  have hrm : m (α s) ∈ S⁰ :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers c) S (ringEquiv_regular α hs)
  have hma : m (φ a) = m (α s) * m c := by rw [hac, map_mul]
  refine ⟨_, v ≫ j, inferInstance, inferInstance, a,
    ⟨z, by simpa only [Scheme.Hom.comp_apply, hz] using hy⟩, ?_, ?_⟩
  · rw [hsec, RingHom.comp_apply, RingHom.comp_apply, hma]
    exact ringEquiv_regular β (mul_mem hrm hum.mem_nonZeroDivisors)
  · rw [hsec, ← Ideal.map_map, ← Ideal.map_map, hφ, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton, RingHom.comp_apply, RingHom.comp_apply, hma,
      map_mul, Ideal.span_singleton_mul_right_unit (hum.map β.toRingHom)]

end BlowupChart

namespace BlowupChart
variable {A : Type u} [CommRing A] (I : Ideal A)

theorem chart_lift_eq {T : Scheme.{u}} [IsAffine T] (a : I)
    (v : T ⟶ chartSpec I a) (f : T ⟶ blowup I)
    (hf : v ≫ baseMap I a = f ≫ blowupMap I)
    (hr : sectionsMap (v ≫ baseMap I a) a ∈ (Γ(T, ⊤))⁰) :
    f = v ≫ chartι I a := by
  let C := (glueData I).openCover.pullback₁ f
  apply C.hom_ext
  intro b
  let b' : I := b
  haveI : IsOpenImmersion (chartι I b') := (glueData I).ι_isOpenImmersion b'
  let P := pullback f (chartι I b')
  let s : P ⟶ T := pullback.fst f (chartι I b')
  let t : P ⟶ chartSpec I b' := pullback.snd f (chartι I b')
  change s ≫ f = s ≫ v ≫ chartι I a
  let E := P.affineOpenCover.openCover
  apply E.hom_ext
  intro i
  let j := E.f i
  haveI : IsAffine (E.X i) := inferInstanceAs (IsAffine (Spec _))
  haveI : IsOpenImmersion s := inferInstanceAs (IsOpenImmersion (pullback.fst f (chartι I b')))
  haveI : IsOpenImmersion j := Scheme.Cover.map_prop E i
  have e : s ≫ f = t ≫ chartι I b' := pullback.condition
  change j ≫ s ≫ f = j ≫ s ≫ v ≫ chartι I a
  have heq : ((j ≫ s) ≫ v) ≫ baseMap I a = (j ≫ t) ≫ baseMap I b' := by
    have eb : chartι I b' ≫ blowupMap I = baseMap I b' := chart_blowupMap I b'
    calc
      _ = j ≫ (s ≫ f) ≫ blowupMap I := by simp only [Category.assoc, hf]
      _ = _ := by rw [e]; simp only [Category.assoc, eb]
  have hreg : sectionsMap (((j ≫ s) ≫ v) ≫ baseMap I a) a ∈ (Γ(E.X i, ⊤))⁰ := by
    rw [Category.assoc (j ≫ s), sections_precomp, RingHom.comp_apply]
    haveI : IsOpenImmersion (j ≫ s) := MorphismProperty.comp_mem _ _ _ ‹IsOpenImmersion j› ‹IsOpenImmersion s›
    exact comp_regular (j ≫ s) hr
  rw [e]
  simpa only [Category.assoc] using (glued_compat I a b' ((j ≫ s) ≫ v) (j ≫ t) heq hreg).symm

theorem affine_isBlowup : IsBlowup (blowupMap I) (specIdeal I) := by
  refine ⟨blowup_cartier I, ?_⟩
  intro T g hg
  classical
  choose V j hAff hOpen a hx hReg hSpan using local_generator I g hg
  letI (x : T) : IsAffine (V x) := hAff x
  letI (x : T) : IsOpenImmersion (j x) := hOpen x
  let C : T.OpenCover := {
    I₀ := T
    X := V
    f := j
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun x => ⟨x, hx x⟩, inferInstance⟩ }
  have hlift (i : T) : ∃ h : V i ⟶ chartSpec I (a i), h ≫ baseMap I (a i) = j i ≫ g :=
    (scheme_chart_factor I (a i) _ (hReg i) (hSpan i).le).exists
  choose h hh using hlift
  let k (i : C.I₀) : C.X i ⟶ blowup I := h i ≫ chartι I (a i)
  have hk (i : C.I₀) : k i ≫ blowupMap I = C.f i ≫ g := by
    change (h i ≫ chartι I (a i)) ≫ blowupMap I = j i ≫ g
    have e : chartι I (a i) ≫ blowupMap I = baseMap I (a i) := chart_blowupMap I (a i)
    rw [Category.assoc, e, hh]
  have compat (i l : C.I₀) : pullback.fst (C.f i) (C.f l) ≫ k i =
      pullback.snd (C.f i) (C.f l) ≫ k l := by
    let s := pullback.fst (C.f i) (C.f l)
    let t := pullback.snd (C.f i) (C.f l)
    let E := (pullback (C.f i) (C.f l)).affineOpenCover.openCover
    haveI : IsOpenImmersion s := inferInstanceAs (IsOpenImmersion (pullback.fst (C.f i) (C.f l)))
    have e : s ≫ j i = t ≫ j l := pullback.condition
    apply E.hom_ext
    intro m
    let w := E.f m
    haveI : IsAffine (E.X m) := inferInstanceAs (IsAffine (Spec _))
    have heq : ((w ≫ s) ≫ h i) ≫ baseMap I (a i) = ((w ≫ t) ≫ h l) ≫ baseMap I (a l) := by
      simp only [Category.assoc, hh]
      rw [← Category.assoc s, e, Category.assoc]
    have hreg : sectionsMap (((w ≫ s) ≫ h i) ≫ baseMap I (a i)) (a i) ∈ (Γ(E.X m, ⊤))⁰ := by
      rw [Category.assoc (w ≫ s), hh, sections_precomp, RingHom.comp_apply]
      exact comp_regular (w ≫ s) (hReg i)
    change w ≫ s ≫ h i ≫ chartι I (a i) =
      w ≫ t ≫ h l ≫ chartι I (a l)
    simpa only [Category.assoc] using
      glued_compat I (a i) (a l) ((w ≫ s) ≫ h i) ((w ≫ t) ≫ h l) heq hreg
  let f := C.glueMorphisms k compat
  have ef (i : C.I₀) : C.f i ≫ f = k i := C.ι_glueMorphisms k compat i
  refine ⟨f, C.hom_ext _ _ fun i => ?_, fun f' hf' => C.hom_ext _ _ fun i => ?_⟩
  · rw [← Category.assoc, ef, hk]
  · rw [ef]
    apply chart_lift_eq I (a i) (h i) (C.f i ≫ f')
    · rw [Category.assoc, hf']
      exact hh i
    · rw [hh]
      exact hReg i

end BlowupChart

namespace BlowupCover

open BlowupChart

variable {X : Scheme.{u}} (C : X.OpenCover.{u}) (I : X.IdealSheafData)
  (B : C.I₀ → Scheme.{u}) (b : ∀ i, B i ⟶ C.X i)

noncomputable abbrev base (i : C.I₀) := b i ≫ C.f i
noncomputable abbrev V (i j : C.I₀) := pullback (base C B b i) (C.f j)
noncomputable abbrev left (i j : C.I₀) : V C B b i j ⟶ B i := pullback.fst _ _
noncomputable abbrev right (i j : C.I₀) : V C B b i j ⟶ C.X j := pullback.snd _ _

theorem overlap_base (i j : C.I₀) :
    left C B b i j ≫ base C B b i = right C B b i j ≫ C.f j := pullback.condition

theorem overlap_diag (i : C.I₀) : IsIso (left C B b i i) := by
  let r : B i ⟶ V C B b i i := pullback.lift (𝟙 _) (b i) (Category.id_comp _)
  have hr : r ≫ left C B b i i = 𝟙 _ := pullback.lift_fst _ _ _
  exact ⟨⟨r, (cancel_mono (left C B b i i)).mp (by simp only [Category.assoc, hr,
    Category.comp_id, Category.id_comp]), hr⟩⟩

variable (H : ∀ i, IsBlowup (b i) (I.comap (C.f i)))

include H

theorem baseCartier {T : Scheme.{u}} (i : C.I₀) (e : T ⟶ B i) [IsOpenImmersion e] :
    IsCartierIdeal (I.comap (e ≫ base C B b i)) := by
  rw [Scheme.IdealSheafData.comap_comp, base, Scheme.IdealSheafData.comap_comp]
  exact cartier_comap_open _ e (H i).1

theorem local_lifts {T : Scheme.{u}} (j : C.I₀) (l : T ⟶ C.X j)
    (hI : IsCartierIdeal (I.comap (l ≫ C.f j))) :
    ∃! f : T ⟶ B j, f ≫ base C B b j = l ≫ C.f j := by
  rw [Scheme.IdealSheafData.comap_comp] at hI
  simpa only [base, ← Category.assoc, cancel_mono] using (H j).2 T l hI

theorem chart_hom_eq {T : Scheme.{u}} (j : C.I₀) (f g : T ⟶ B j)
    (hI : IsCartierIdeal (I.comap (f ≫ base C B b j)))
    (hfg : f ≫ base C B b j = g ≫ base C B b j) : f = g :=
  (local_lifts C I B b H j (f ≫ b j) (by rwa [Category.assoc])).unique
    (by rw [Category.assoc]) (by rw [Category.assoc]; exact hfg.symm)

theorem overlap_lifts (i j : C.I₀) :
    ∃ f : V C B b i j ⟶ B j, f ≫ base C B b j = left C B b i j ≫ base C B b i := by
  rw [overlap_base]
  apply (local_lifts C I B b H j (right C B b i j) ?_).exists
  rw [← overlap_base]
  exact baseCartier C I B b H i _

noncomputable def trans (i j : C.I₀) : V C B b i j ⟶ V C B b j i :=
  pullback.lift (overlap_lifts C I B b H i j).choose (left C B b i j ≫ b i)
    (by rw [Category.assoc]; exact (overlap_lifts C I B b H i j).choose_spec)

theorem trans_base (i j : C.I₀) :
    trans C I B b H i j ≫ left C B b j i ≫ base C B b j =
      left C B b i j ≫ base C B b i := by
  rw [← Category.assoc, trans, pullback.lift_fst]
  exact (overlap_lifts C I B b H i j).choose_spec

theorem trans_diag (i : C.I₀) : trans C I B b H i i = 𝟙 _ := by
  rw [← cancel_mono (left C B b i i), Category.id_comp]
  apply chart_hom_eq C I B b H i
  · rw [Category.assoc, trans_base]
    exact baseCartier C I B b H i _
  · rw [Category.assoc, trans_base]

noncomputable abbrev triple (i j k : C.I₀) := pullback (left C B b i j) (left C B b i k)
noncomputable abbrev pr₁ (i j k : C.I₀) : triple C B b i j k ⟶ V C B b i j :=
  pullback.fst _ _
noncomputable abbrev pr₂ (i j k : C.I₀) : triple C B b i j k ⟶ V C B b i k :=
  pullback.snd _ _

noncomputable def tfirst (i j k : C.I₀) : triple C B b i j k ⟶ V C B b j k :=
  pullback.lift (pr₁ C B b i j k ≫ trans C I B b H i j ≫ left C B b j i)
    (pr₂ C B b i j k ≫ right C B b i k) (by
      simp only [Category.assoc, trans_base, ← overlap_base]
      rw [← Category.assoc (pr₁ C B b i j k), ← Category.assoc (pr₂ C B b i j k),
        pullback.condition])

noncomputable def tripleTrans (i j k : C.I₀) : triple C B b i j k ⟶ triple C B b j k i :=
  pullback.lift (tfirst C I B b H i j k) (pr₁ C B b i j k ≫ trans C I B b H i j)
    (by rw [tfirst, pullback.lift_fst, Category.assoc])

theorem tripleTrans_fst (i j k : C.I₀) : tripleTrans C I B b H i j k ≫
    pr₁ C B b j k i = tfirst C I B b H i j k := pullback.lift_fst _ _ _

theorem tripleTrans_snd (i j k : C.I₀) : tripleTrans C I B b H i j k ≫
    pr₂ C B b j k i = pr₁ C B b i j k ≫ trans C I B b H i j := pullback.lift_snd _ _ _

theorem tripleTrans_base (i j k : C.I₀) :
    tripleTrans C I B b H i j k ≫ pr₁ C B b j k i ≫ left C B b j k ≫ base C B b j =
      pr₁ C B b i j k ≫ left C B b i j ≫ base C B b i := by
  rw [← Category.assoc (tripleTrans C I B b H i j k), tripleTrans_fst,
    ← Category.assoc, tfirst, pullback.lift_fst]
  simp only [Category.assoc, trans_base]

theorem cocycle (i j k : C.I₀) :
    tripleTrans C I B b H i j k ≫ tripleTrans C I B b H j k i ≫ tripleTrans C I B b H k i j =
      𝟙 _ := by
  let q := tripleTrans C I B b H i j k ≫ tripleTrans C I B b H j k i ≫ tripleTrans C I B b H k i j
  let e := pr₁ C B b i j k ≫ left C B b i j
  have hq : (q ≫ e) ≫ base C B b i = e ≫ base C B b i := by
    simp only [q, e, Category.assoc, tripleTrans_base]
  have he : q ≫ e = e := by
    apply chart_hom_eq C I B b H i (q ≫ e) e _ hq
    rw [hq]
    exact baseCartier C I B b H i e
  exact (cancel_mono e).mp (by rw [he, Category.id_comp])

noncomputable def glueData : Scheme.GlueData.{u} where
  J := C.I₀
  U := B
  V := fun ij => V C B b ij.1 ij.2
  f := left C B b
  f_id := overlap_diag C B b
  t := trans C I B b H
  t_id := trans_diag C I B b H
  t' := tripleTrans C I B b H
  t_fac := tripleTrans_snd C I B b H
  cocycle := cocycle C I B b H
  f_open := fun _ _ => inferInstance

noncomputable def blowupMap : (glueData C I B b H).glued ⟶ X :=
  Multicoequalizer.desc (glueData C I B b H).toGlueData.diagram _ (base C B b)
    (fun ij => (trans_base C I B b H ij.1 ij.2).symm)

theorem chart_blowupMap (i : C.I₀) : (glueData C I B b H).ι i ≫ blowupMap C I B b H =
    base C B b i := Multicoequalizer.π_desc _ _ _ _ _

end BlowupCover

namespace BlowupCover

open BlowupChart

variable {X : Scheme.{u}} (C : X.OpenCover.{u}) (I : X.IdealSheafData)
  (B : C.I₀ → Scheme.{u}) (b : ∀ i, B i ⟶ C.X i)
  (H : ∀ i, IsBlowup (b i) (I.comap (C.f i)))

noncomputable def chartι (i : C.I₀) : B i ⟶ (glueData C I B b H).glued :=
  (glueData C I B b H).ι i

theorem glued_compat {T : Scheme.{u}} (i j : C.I₀) (f : T ⟶ B i) (g : T ⟶ B j)
    (he : f ≫ base C B b i = g ≫ base C B b j)
    (hI : IsCartierIdeal (I.comap (f ≫ base C B b i))) :
    f ≫ chartι C I B b H i = g ≫ chartι C I B b H j := by
  let e : T ⟶ V C B b i j := pullback.lift f (g ≫ b j) (by rwa [Category.assoc])
  have ef : e ≫ left C B b i j = f := pullback.lift_fst _ _ _
  have ej : (e ≫ trans C I B b H i j) ≫ left C B b j i = g := by
    have eh : ((e ≫ trans C I B b H i j) ≫ left C B b j i) ≫ base C B b j =
        f ≫ base C B b i := by
      rw [Category.assoc, Category.assoc, trans_base, ← Category.assoc, ef]
    apply chart_hom_eq C I B b H j _ g
    · rwa [eh]
    · exact eh.trans he
  rw [← ef, ← ej]
  simp only [Category.assoc]
  exact congrArg (fun z => e ≫ z) ((glueData C I B b H).glue_condition i j).symm

theorem chart_lift_eq {T : Scheme.{u}} (i : C.I₀)
    (v : T ⟶ B i) (f : T ⟶ (glueData C I B b H).glued)
    (hf : v ≫ base C B b i = f ≫ blowupMap C I B b H)
    (hI : IsCartierIdeal (I.comap (v ≫ base C B b i))) :
    f = v ≫ chartι C I B b H i := by
  let E := (glueData C I B b H).openCover.pullback₁ f
  apply E.hom_ext
  intro j
  change C.I₀ at j
  let s := pullback.fst f (chartι C I B b H j)
  let t := pullback.snd f (chartι C I B b H j)
  haveI : IsOpenImmersion (chartι C I B b H j) := (glueData C I B b H).ι_isOpenImmersion j
  haveI : IsOpenImmersion s := inferInstanceAs
    (IsOpenImmersion (pullback.fst f (chartι C I B b H j)))
  have e : s ≫ f = t ≫ chartι C I B b H j := pullback.condition
  have he : (s ≫ v) ≫ base C B b i = t ≫ base C B b j := by
    have ej : chartι C I B b H j ≫ blowupMap C I B b H = base C B b j :=
      chart_blowupMap C I B b H j
    rw [Category.assoc, hf, ← Category.assoc, e, Category.assoc, ej]
  have hc : IsCartierIdeal (I.comap ((s ≫ v) ≫ base C B b i)) := by
    rw [Category.assoc, Scheme.IdealSheafData.comap_comp]
    exact cartier_comap_open _ s hI
  change s ≫ f = s ≫ v ≫ chartι C I B b H i
  rw [e, ← Category.assoc]
  exact (glued_compat C I B b H i j (s ≫ v) t he hc).symm

theorem glued_isBlowup : IsBlowup (blowupMap C I B b H) I := by
  constructor
  · apply cartier_of_openCover _ (glueData C I B b H).openCover
    intro i
    change C.I₀ at i
    change IsCartierIdeal ((I.comap (blowupMap C I B b H)).comap (chartι C I B b H i))
    have ei : chartι C I B b H i ≫ blowupMap C I B b H = b i ≫ C.f i :=
      chart_blowupMap C I B b H i
    rw [← Scheme.IdealSheafData.comap_comp, ei, Scheme.IdealSheafData.comap_comp]
    exact (H i).1
  intro T g hg
  let E : T.OpenCover := C.pullback₁ g
  let s (i : C.I₀) : pullback g (C.f i) ⟶ T := pullback.fst g (C.f i)
  let t (i : C.I₀) : pullback g (C.f i) ⟶ C.X i := pullback.snd g (C.f i)
  have e (i : C.I₀) : s i ≫ g = t i ≫ C.f i := pullback.condition
  haveI (i : C.I₀) : IsOpenImmersion (s i) := inferInstanceAs
    (IsOpenImmersion (pullback.fst g (C.f i)))
  have hI (i : C.I₀) : IsCartierIdeal (I.comap (s i ≫ g)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact cartier_comap_open _ (s i) hg
  have hlift (i : C.I₀) : ∃ h : pullback g (C.f i) ⟶ B i, h ≫ base C B b i = s i ≫ g := by
    rw [e]
    exact (local_lifts C I B b H i (t i) ((e i) ▸ hI i)).exists
  choose h hh using hlift
  let k (i : C.I₀) : pullback g (C.f i) ⟶ (glueData C I B b H).glued := h i ≫ chartι C I B b H i
  have hk (i : C.I₀) : k i ≫ blowupMap C I B b H = s i ≫ g := by
    dsimp only [k]
    have ei : chartι C I B b H i ≫ blowupMap C I B b H = base C B b i :=
      chart_blowupMap C I B b H i
    rw [Category.assoc, ei, hh]
  have compat (i j : C.I₀) : pullback.fst (s i) (s j) ≫ k i =
      pullback.snd (s i) (s j) ≫ k j := by
    let u := pullback.fst (s i) (s j)
    let v := pullback.snd (s i) (s j)
    have euv : u ≫ s i = v ≫ s j := pullback.condition
    haveI : IsOpenImmersion u := inferInstanceAs (IsOpenImmersion (pullback.fst (s i) (s j)))
    have he : (u ≫ h i) ≫ base C B b i = (v ≫ h j) ≫ base C B b j := by
      simp only [Category.assoc, hh]
      rw [← Category.assoc u, euv, Category.assoc v]
    have hc : IsCartierIdeal (I.comap ((u ≫ h i) ≫ base C B b i)) := by
      rw [Category.assoc, hh, Scheme.IdealSheafData.comap_comp]
      exact cartier_comap_open _ u (hI i)
    simpa only [k, Category.assoc] using glued_compat C I B b H i j _ _ he hc
  let f := E.glueMorphisms k compat
  have ef (i : C.I₀) : s i ≫ f = k i := E.ι_glueMorphisms k compat i
  refine ⟨f, E.hom_ext _ _ fun i => ?_, fun f' hf' => E.hom_ext _ _ fun i => ?_⟩
  · change s i ≫ f ≫ blowupMap C I B b H = s i ≫ g
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun w => w ≫ _) (ef i)).trans (hk i))
  · change s i ≫ f' = s i ≫ f
    apply Eq.trans _ (ef i).symm
    apply chart_lift_eq C I B b H i (h i) (s i ≫ f')
    · rw [Category.assoc, hf']
      exact hh i
    · exact ((hh i).symm ▸ hI i)

end BlowupCover

namespace BlowupChart

theorem specIdeal_surj {R : CommRingCat.{u}} (I : (Spec R).IdealSheafData) :
    ∃ J : Ideal R, specIdeal J = I := by
  let e := Scheme.ΓSpecIso R
  refine ⟨(I.ideal ⟨⊤, isAffineOpen_top _⟩).map e.hom.hom, ?_⟩
  apply Scheme.IdealSheafData.ext_of_isAffine
  have he : e.inv.hom.comp e.hom.hom = RingHom.id _ :=
    congrArg CommRingCat.Hom.hom e.hom_inv_id
  have htop (L : Ideal Γ(Spec R, ⊤)) :
      (Scheme.IdealSheafData.ofIdealTop L).ideal ⟨⊤, isAffineOpen_top _⟩ = L := by simp
  rw [specIdeal, htop, Ideal.map_map]
  change Ideal.map (e.inv.hom.comp e.hom.hom) _ = _
  rw [he, Ideal.map_id]

theorem exists_isBlowup {X : Scheme.{u}} (I : X.IdealSheafData) :
    ∃ (B : Scheme.{u}) (b : B ⟶ X), IsBlowup b I := by
  let C := X.affineOpenCover.openCover
  have hlift (i : C.I₀) : ∃ (B : Scheme.{u}) (b : B ⟶ C.X i), IsBlowup b (I.comap (C.f i)) := by
    change ∃ (B : Scheme.{u}) (b : B ⟶ Spec (X.affineOpenCover.X i)), _
    obtain ⟨J, hJ⟩ := specIdeal_surj (I.comap (C.f i))
    exact ⟨blowup J, blowupMap J, hJ ▸ affine_isBlowup J⟩
  choose B b H using hlift
  exact ⟨_, _, BlowupCover.glued_isBlowup C I B b H⟩

end BlowupChart

namespace BlowupChart

open scoped nonZeroDivisors

variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]

def denominatorIdeal (B : Subalgebra A S) (d : A) : Ideal A where
  carrier := {x | ∃ b ∈ B, b * algebraMap A S d = algebraMap A S x}
  zero_mem' := ⟨0, B.zero_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨b, hb, hx⟩ ⟨c, hc, hy⟩
    exact ⟨b + c, B.add_mem hb hc, by rw [add_mul, hx, hy, map_add]⟩
  smul_mem' := by
    rintro a x ⟨b, hb, hx⟩
    exact ⟨algebraMap A S a * b, B.mul_mem (B.algebraMap_mem a) hb, by
      rw [mul_assoc, hx, smul_eq_mul, map_mul]⟩

theorem mem_denominatorIdeal (B : Subalgebra A S) (d : A) :
    d ∈ denominatorIdeal B d := ⟨1, B.one_mem, one_mul _⟩

theorem denominatorIdeal_map_le (B : Subalgebra A S) (d : A) :
    (denominatorIdeal B d).map (algebraMap A B) ≤ Ideal.span {algebraMap A B d} := by
  apply Ideal.map_le_iff_le_comap.mpr
  rintro x ⟨b, hb, hbx⟩
  exact Ideal.mem_span_singleton'.mpr ⟨⟨b, hb⟩, Subtype.ext hbx⟩

theorem finiteType_has_common_denominator (t : A) [IsLocalization.Away t S]
    {B : Subalgebra A S} (hB : B.FG) :
    ∃ n : ℕ, ∃ s : Finset S, Algebra.adjoin A (s : Set S) = B ∧
      ∀ b ∈ s, ∃ x : A, b * algebraMap A S (t ^ n) = algebraMap A S x := by
  obtain ⟨s, hs⟩ := hB
  let e (b : S) := (IsLocalization.Away.sec t b).2
  let n := s.sup e
  refine ⟨n, s, hs, ?_⟩
  intro b hb
  have hle : e b ≤ n := Finset.le_sup hb
  refine ⟨(IsLocalization.Away.sec t b).1 * t ^ (n - e b), ?_⟩
  calc
    _ = (b * algebraMap A S (t ^ e b)) * algebraMap A S (t ^ (n - e b)) := by
      rw [mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le hle]
    _ = _ := by rw [IsLocalization.Away.sec_spec t b, map_mul]

theorem finiteType_equiv_chart (t : A) [IsLocalization.Away t S]
    {B : Subalgebra A S} (hB : B.FG) :
    ∃ n : ℕ, Nonempty (chart (denominatorIdeal B (t ^ (n + 1))) (t ^ (n + 1)) ≃ₐ[A] B) := by
  obtain ⟨n, s, hs, hden⟩ := finiteType_has_common_denominator t hB
  let d := t ^ (n + 1)
  have hu : IsUnit (algebraMap A S d) := by
    change IsUnit (algebraMap A S (t ^ (n + 1)))
    rw [map_pow]
    exact IsLocalization.Away.algebraMap_pow_isUnit t (n + 1)
  let I := denominatorIdeal B d
  let F : Localization.Away d →ₐ[A] S := IsLocalization.Away.liftAlgHom d
    (f := Algebra.ofId A S) hu
  have hF : Function.Injective F := by
    change Function.Injective F.toRingHom
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d)]
    intro x y
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, F.commutes]
    refine ⟨fun h => (F.commutes x).symm.trans ((congrArg F h).trans (F.commutes y)), ?_⟩
    intro h
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers t) S).mp h
    apply (IsLocalization.eq_iff_exists (Submonoid.powers d) (Localization.Away d)).mpr
    refine ⟨⟨d ^ k, k, rfl⟩, ?_⟩
    change (t ^ (n + 1)) ^ k * x = (t ^ (n + 1)) ^ k * y
    rw [pow_succ, mul_pow, mul_assoc, mul_assoc, hk]
  have hmap : (chart I d).map F = B := by
    rw [chart, AlgHom.map_adjoin]
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨b, hb, hxb⟩ := x.prop
      have heq : F (frac d (x : A)) = b := hu.mul_left_inj.mp (by
        rw [hxb, ← F.commutes (x : A), ← frac_mul, map_mul, F.commutes])
      exact heq.symm ▸ hb
    · rw [← hs]
      apply Algebra.adjoin_le
      intro b hb
      obtain ⟨x, hx⟩ := hden b hb
      have hbB : b ∈ B := hs ▸ Algebra.subset_adjoin hb
      have hx' : b * algebraMap A S d = algebraMap A S (x * t) := by
        dsimp only [d]
        rw [pow_succ, map_mul, ← mul_assoc, hx, map_mul]
      have hxI : x * t ∈ I := ⟨b, hbB, hx'⟩
      apply Algebra.subset_adjoin
      refine ⟨frac d (x * t), ⟨⟨x * t, hxI⟩, rfl⟩, ?_⟩
      apply hu.mul_left_inj.mp
      rw [hx', ← F.commutes (x * t), ← frac_mul, map_mul, F.commutes]
  exact ⟨n, ⟨((chart I d).equivMapOfInjective F hF).trans (Subalgebra.equivOfEq _ _ hmap)⟩⟩

end BlowupChart

namespace Modification

theorem nodeRing_isReduced (k : Type u) [Field k] : IsReduced (NodeRing k) := by
  let x : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) k := MvPolynomial.X 1
  change IsReduced (_ ⧸ Ideal.span {x * y})
  rw [← Ideal.isRadical_iff_quotient_reduced]
  have hx : Prime x := MvPolynomial.X_prime
  have hy : Prime y := MvPolynomial.X_prime
  have hyx : ¬ y ∣ x := by
    intro h
    have h' := map_dvd (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : k) else 0)) h
    simp [x, y] at h'
  intro f hf
  obtain ⟨n, hf⟩ := Ideal.mem_radical_iff.mp hf
  rw [Ideal.mem_span_singleton] at hf ⊢
  have hfx : x ∣ f := hx.dvd_of_dvd_pow ((dvd_mul_right x y).trans hf)
  have hfy : y ∣ f := hy.dvd_of_dvd_pow ((dvd_mul_left y x).trans hf)
  obtain ⟨z, rfl⟩ := hfx
  obtain ⟨w, rfl⟩ := (hy.dvd_mul.mp hfy).resolve_left hyx
  exact ⟨w, (mul_assoc _ _ _).symm⟩

theorem formallyUnramified_over_field_isReduced
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [FormallyUnramified f] [LocallyOfFiniteType f] : AlgebraicGeometry.IsReduced X := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover X X.affineCover).mpr
  intro i
  let V := X.affineCover.X i
  let g : V ⟶ Spec (CommRingCat.of k) := X.affineCover.f i ≫ f
  let r : Γ(Spec (CommRingCat.of k), ⊤) ⟶ Γ(V, ⊤) := g.appTop
  let φ := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ r).hom
  haveI : FormallyUnramified g := MorphismProperty.comp_mem @FormallyUnramified
    (X.affineCover.f i) f inferInstance inferInstance
  haveI : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (X.affineCover.f i ≫ f))
  have hr : r.hom.FormallyUnramified :=
    HasRingHomProperty.appTop (P := @FormallyUnramified) g inferInstance
  have hrT : r.hom.FiniteType := HasRingHomProperty.appTop (P := @LocallyOfFiniteType) g inferInstance
  let u := (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hu : Function.Surjective u :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective
  have hφ : φ.FormallyUnramified := (RingHom.FormallyUnramified.of_surjective hu).comp hr
  have hφT : φ.FiniteType := hrT.comp (RingHom.FiniteType.of_surjective u hu)
  letI : Algebra k Γ(V, ⊤) := φ.toAlgebra
  haveI : Algebra.FormallyUnramified k Γ(V, ⊤) :=
    RingHom.formallyUnramified_algebraMap.mp hφ
  haveI : Algebra.FiniteType k Γ(V, ⊤) := RingHom.finiteType_algebraMap.mp hφT
  haveI : _root_.IsReduced Γ(V, ⊤) := Algebra.FormallyUnramified.isReduced_of_field k _
  exact isReduced_of_isAffine_isReduced V

theorem etale_isReduced {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Etale f] [AlgebraicGeometry.IsReduced Y] [IsLocallyNoetherian Y] :
    AlgebraicGeometry.IsReduced X := by
  haveI : GeometricallyReduced f := ⟨by
    intro k _ y Z fst snd H
    haveI : Etale snd := MorphismProperty.of_isPullback H inferInstance
    exact formallyUnramified_over_field_isReduced snd⟩
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f

theorem reduced_stalk_of_flat {X Y : Scheme.{u}} (e : X ⟶ Y) [Flat e] (x : X)
    [AlgebraicGeometry.IsReduced X] : _root_.IsReduced (Y.presheaf.stalk (e x)) := by
  let A := Y.presheaf.stalk (e x)
  let B := X.presheaf.stalk x
  let φ : A →+* B := (e.stalkMap x).hom
  letI : Algebra A B := φ.toAlgebra
  haveI : IsLocalHom φ := inferInstanceAs (IsLocalHom (e.stalkMap x).hom)
  haveI : Module.Flat A B := (Flat.iff_flat_stalkMap e).mp inferInstance x
  letI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact isReduced_of_injective φ (FaithfulSMul.algebraMap_injective A B)

theorem nodalCharts_isReduced {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (hf : HasNodalCharts f) : AlgebraicGeometry.IsReduced X := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨V, e, v, h₁, rfl, h₂⟩ := hf x
  haveI : Etale e := h₁
  haveI : AlgebraicGeometry.IsReduced V := by
    rcases h₂ with ⟨a, ha, _⟩ | ⟨a, ha, _⟩
    · letI : Etale a := ha
      exact etale_isReduced a
    · letI : Etale a := ha
      letI : _root_.IsReduced (NodeRing k) := nodeRing_isReduced k
      exact etale_isReduced a
  exact reduced_stalk_of_flat e v

theorem prestable_geometricallyReduced {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : IsPrestable f) : GeometricallyReduced f := by
  refine ⟨?_⟩
  intro k _ y Z fst snd H
  haveI : Flat f := hf.2.1
  haveI : Flat snd := MorphismProperty.of_isPullback H inferInstance
  let K := AlgebraicClosure k
  let e := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let W := pullback snd e
  let j : W ⟶ Z := pullback.fst snd e
  let w : W ⟶ Spec (CommRingCat.of K) := pullback.snd snd e
  have He : IsPullback j w snd e := IsPullback.of_hasPullback _ _
  have HW : IsPullback (j ≫ fst) w f (e ≫ y) := He.paste_horiz H
  let q := HW.isoPullback.hom
  haveI : AlgebraicGeometry.IsReduced (pullback f (e ≫ y)) :=
    nodalCharts_isReduced _ (hf.2.2.2.2 K (e ≫ y))
  haveI : AlgebraicGeometry.IsReduced W := isReduced_of_isOpenImmersion q
  haveI : IsSchemeTheoreticallyDominant e := by
    have htop : Function.Injective e.appTop := by
      intro a b hab
      apply (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.injective
      apply (algebraMap k K).injective
      have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k K))
      exact (ConcreteCategory.congr_hom h a).symm.trans
        ((congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom hab).trans
          (ConcreteCategory.congr_hom h b))
    rw [isSchemeTheoreticallyDominant_iff, Scheme.ker_of_isAffine,
      (RingHom.injective_iff_ker_eq_bot _).mp htop]
    exact Scheme.IdealSheafData.ext_of_isAffine (by simp)
  haveI : QuasiCompact e := by dsimp [e]; infer_instance
  haveI : IsSchemeTheoreticallyDominant j :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (pullback.fst snd e))
  haveI : QuasiCompact j := inferInstanceAs (QuasiCompact (pullback.fst snd e))
  exact IsSchemeTheoreticallyDominant.isReduced j

end Modification

namespace BlowupChart

theorem denominatorIdeal_not_le_minimal {A S : Type u} [CommRing A] [CommRing S]
    [Algebra A S] (t : A) [IsLocalization.Away t S] (n : ℕ) (B : Subalgebra A S)
    {p : Ideal A} (hp : p ∈ minimalPrimes A) : ¬ denominatorIdeal B (t ^ n) ≤ p := by
  intro h
  let K := RingHom.ker (algebraMap A S)
  have hK : K ≤ denominatorIdeal B (t ^ n) := by
    intro x hx
    exact ⟨0, B.zero_mem, (zero_mul _).trans (RingHom.mem_ker.mp hx).symm⟩
  have hp' : p ∈ K.minimalPrimes := ⟨⟨hp.isPrime, hK.trans h⟩,
    fun _ hq hqp => hp.2 ⟨hq.1, bot_le⟩ hqp⟩
  obtain ⟨x, hx, htx⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hp'
    (h (mem_denominatorIdeal B (t ^ n)))
  have hu : IsUnit (algebraMap A S (t ^ n)) := by
    rw [map_pow]
    exact IsLocalization.Away.algebraMap_pow_isUnit t n
  apply hx
  apply RingHom.mem_ker.mpr
  apply hu.mul_right_inj.mp
  simpa only [map_mul, mul_zero] using (RingHom.mem_ker.mp htx)

theorem basicOpen_contains_minimal {A : Type u} [CommRing A] [IsNoetherianRing A]
    (W : TopologicalSpace.Opens (PrimeSpectrum A)) :
    ∃ t : A, PrimeSpectrum.basicOpen t ≤ W ∧
      ∀ x : PrimeSpectrum A, x.asIdeal ∈ minimalPrimes A →
        x ∈ W → x ∈ PrimeSpectrum.basicOpen t := by
  let J := PrimeSpectrum.vanishingIdeal (W : Set (PrimeSpectrum A))ᶜ
  let M := {p : Ideal A | ∃ x : PrimeSpectrum A, x.asIdeal = p ∧ p ∈ minimalPrimes A ∧ x ∈ W}
  have hM : M.Finite := (minimalPrimes.finite_of_isNoetherianRing A).subset
    (fun _ ⟨_, _, hm, _⟩ => hm)
  have hV : PrimeSpectrum.zeroLocus (J : Set A) = (W : Set (PrimeSpectrum A))ᶜ := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    have hW : IsOpen (W : Set (PrimeSpectrum A)) := W.2
    exact hW.isClosed_compl.closure_eq
  have hJ : ¬ (J : Set A) ⊆ ⋃ p ∈ M, (p : Set A) := by
    intro h
    obtain ⟨p, ⟨x, rfl, hm, hx⟩, hle⟩ :=
      (Ideal.subset_union_prime_finite (f := id) hM (⊤ : Ideal A) ⊤
        (fun _ ⟨_, _, hp, _⟩ _ _ => hp.isPrime)).mp h
    exact (show x ∉ (W : Set (PrimeSpectrum A))ᶜ from fun hh => hh hx)
      (hV ▸ hle)
  obtain ⟨t, ht, hn⟩ := Set.not_subset.mp hJ
  refine ⟨t, ?_, fun x hm hx hmem => hn (Set.mem_biUnion ⟨x, rfl, hm, hx⟩ hmem)⟩
  intro x hx
  by_contra h
  have hzx : x ∈ PrimeSpectrum.zeroLocus (J : Set A) := hV.symm ▸ h
  exact hx (hzx ht)

end BlowupChart


namespace BlowupChart

theorem isBlowup_pullback {X Y B : Scheme.{u}} {I : X.IdealSheafData} {b : B ⟶ X}
    (H : IsBlowup b I) (i : Y ⟶ X) [IsOpenImmersion i] :
    IsBlowup (pullback.snd b i) (I.comap i) := by
  let p := pullback.fst b i
  let q := pullback.snd b i
  haveI : IsOpenImmersion p := inferInstanceAs (IsOpenImmersion (pullback.fst b i))
  have e : p ≫ b = q ≫ i := pullback.condition
  constructor
  · rw [← Scheme.IdealSheafData.comap_comp, ← e, Scheme.IdealSheafData.comap_comp]
    exact cartier_comap_open _ p H.1
  intro T g hg
  rw [← Scheme.IdealSheafData.comap_comp] at hg
  obtain ⟨f, hf, hu⟩ := H.2 T (g ≫ i) hg
  refine ⟨pullback.lift f g hf, pullback.lift_snd _ _ _, fun k hk => ?_⟩
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    apply hu
    change (k ≫ p) ≫ b = g ≫ i
    rw [Category.assoc, e, ← Category.assoc]
    exact congrArg (fun h => h ≫ i) hk
  · rwa [pullback.lift_snd]

theorem isBlowup_iso {X B B' : Scheme.{u}} {I : X.IdealSheafData}
    {b : B ⟶ X} {b' : B' ⟶ X} (h : IsBlowup b I) (h' : IsBlowup b' I) :
    ∃ e : B ≅ B', e.hom ≫ b' = b := by
  obtain ⟨f, hf, hu⟩ := h'.2 B b h.1
  obtain ⟨g, hg, hv⟩ := h.2 B' b' h'.1
  have h₁ := (h.2 B b h.1).unique (by simp only [Category.assoc, hg, hf] : (f ≫ g) ≫ b = b)
    (Category.id_comp b)
  have h₂ := (h'.2 B' b' h'.1).unique (by simp only [Category.assoc, hf, hg] : (g ≫ f) ≫ b' = b')
    (Category.id_comp b')
  exact ⟨⟨f, g, h₁, h₂⟩, hf⟩

theorem cartier_top {X : Scheme.{u}} :
    IsCartierIdeal (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨U, ⟨V, hV, rfl⟩, hx, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (⊤ : X.Opens) by trivial) (⊤ : X.Opens).2
  exact ⟨⟨V, hV⟩, hx, 1, one_mem _, by simp⟩

theorem isIso_of_isBlowup_top {X B : Scheme.{u}} {b : B ⟶ X}
    (h : IsBlowup b (⊤ : X.IdealSheafData)) : IsIso b := by
  have hC : IsCartierIdeal ((⊤ : X.IdealSheafData).comap (𝟙 X)) := by
    rw [Scheme.IdealSheafData.comap_id]
    exact cartier_top
  obtain ⟨f, hf, _⟩ := h.2 X (𝟙 X) hC
  refine ⟨⟨f, ?_, hf⟩⟩
  exact (h.2 B b h.1).unique (by simp only [Category.assoc, hf, Category.comp_id]) (Category.id_comp b)

theorem isIso_over_compl_support {X Y B : Scheme.{u}} {I : X.IdealSheafData} {b : B ⟶ X}
    (H : IsBlowup b I) (i : Y ⟶ X) [IsOpenImmersion i]
    (hi : Set.range i ⊆ (I.support : Set X)ᶜ) :
    IsIso (pullback.snd b i) := by
  have h : I.comap i = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
    apply TopologicalSpace.Closeds.ext
    ext y
    exact ⟨fun hy => (hi ⟨y, rfl⟩ hy).elim, fun hy => hy.elim⟩
  exact isIso_of_isBlowup_top (h ▸ isBlowup_pullback H i)

end BlowupChart

open MorphismProperty TopologicalSpace

namespace Modification

theorem eq_of_schemeDominant_of_isSeparated {W X Y S : Scheme.{u}}
    (p : Y ⟶ S) [IsSeparated p] {f g : X ⟶ Y} (h : f ≫ p = g ≫ p)
    (j : W ⟶ X) [IsSchemeTheoreticallyDominant j] (hj : j ≫ f = j ≫ g) : f = g := by
  let X' : Over S := Over.mk (f ≫ p)
  let Y' : Over S := Over.mk p
  let W' : Over S := Over.mk (j ≫ f ≫ p)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g
  let j' : W' ⟶ X' := Over.homMk j
  haveI : IsSeparated Y'.hom := ‹IsSeparated p›
  have hj' : j' ≫ f' = j' ≫ g' := by ext1; exact hj
  let a := (equalizer.lift j' hj').left
  let k := (equalizer.ι f' g').left
  have fac : a ≫ k = j := congr($(equalizer.lift_ι j' hj').left)
  have hk : k.ker = ⊥ := by
    have hle := a.le_ker_comp k
    rwa [fac, j.ker_eq_bot, le_bot_iff] at hle
  haveI : IsClosedImmersion k := inferInstanceAs (IsClosedImmersion (equalizer.ι f' g').left)
  haveI : IsIso k := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hk
  rw [← cancel_epi k]
  exact congr($(equalizer.condition f' g').left)

theorem lift_unique_from_pullback {U X Y W : Scheme.{u}}
    {i : U ⟶ X} {p : Y ⟶ X} {s : U ⟶ Y} (hs : IsPullback s (𝟙 U) p i)
    {f : W ⟶ Y} {l : W ⟶ U} (h : f ≫ p = l ≫ i) : f = l ≫ s := by
  let lift := hs.lift f l h
  have hl : lift = l := by
    simpa only [Category.comp_id, lift] using hs.lift_snd f l h
  rw [← hl]
  exact (hs.lift_fst f l h).symm

theorem glue_lifts {U X Y B : Scheme.{u}} (i : U ⟶ X) [QuasiCompact i]
    (p : Y ⟶ X) [IsSeparated p] (s : U ⟶ Y) (hs : IsPullback s (𝟙 U) p i)
    (b : B ⟶ X) [IsSchemeTheoreticallyDominant (pullback.fst b i)]
    (cover : B.OpenCover.{v}) (a : ∀ j, cover.X j ⟶ Y)
    (ha : ∀ j, a j ≫ p = cover.f j ≫ b) :
    ∃ q : B ⟶ Y, q ≫ p = b ∧ ∀ j, cover.f j ≫ q = a j := by
  have overlap (j k : cover.I₀) :
      pullback.fst (cover.f j) (cover.f k) ≫ a j =
        pullback.snd (cover.f j) (cover.f k) ≫ a k := by
    let x := pullback.fst (cover.f j) (cover.f k)
    let y := pullback.snd (cover.f j) (cover.f k)
    let r := x ≫ cover.f j
    let v := pullback.fst b i
    let u := pullback.fst r v
    let l := pullback.snd r v ≫ pullback.snd b i
    haveI : IsOpenImmersion x := inferInstanceAs
      (IsOpenImmersion (pullback.fst (cover.f j) (cover.f k)))
    haveI : IsOpenImmersion r := inferInstanceAs (IsOpenImmersion (x ≫ cover.f j))
    haveI : QuasiCompact v := inferInstanceAs (QuasiCompact (pullback.fst b i))
    haveI : IsSchemeTheoreticallyDominant u := inferInstanceAs
      (IsSchemeTheoreticallyDominant (pullback.fst r v))
    have hr : x ≫ cover.f j = y ≫ cover.f k := pullback.condition
    have h₁ : (x ≫ a j) ≫ p = (y ≫ a k) ≫ p := by
      calc
        (x ≫ a j) ≫ p = (x ≫ cover.f j) ≫ b := by rw [Category.assoc, ha, Category.assoc]
        _ = (y ≫ cover.f k) ≫ b := congrArg (fun m => m ≫ b) hr
        _ = (y ≫ a k) ≫ p := by rw [Category.assoc, Category.assoc, ha]
    have h₂ : (u ≫ x ≫ a j) ≫ p = l ≫ i := by
      simp only [Category.assoc, ha]
      change u ≫ r ≫ b = l ≫ i
      rw [← Category.assoc u r b]
      rw [pullback.condition (f := r), Category.assoc, pullback.condition (f := b), ← Category.assoc]
    have h₃ : (u ≫ y ≫ a k) ≫ p = l ≫ i := by
      calc
        (u ≫ y ≫ a k) ≫ p = u ≫ (y ≫ a k) ≫ p := Category.assoc _ _ _
        _ = u ≫ (x ≫ a j) ≫ p := congrArg (fun m => u ≫ m) h₁.symm
        _ = l ≫ i := (Category.assoc _ _ _).symm.trans h₂
    exact eq_of_schemeDominant_of_isSeparated p h₁ u
      ((lift_unique_from_pullback hs h₂).trans (lift_unique_from_pullback hs h₃).symm)
  let q := cover.glueMorphisms a overlap
  have hq (j : cover.I₀) : cover.f j ≫ q = a j := cover.ι_glueMorphisms a overlap j
  refine ⟨q, cover.hom_ext _ _ fun j ↦ ?_, hq⟩
  rw [← Category.assoc, hq, ha]

end Modification

theorem strictTransform_surjective {X Y Z W : Scheme.{u}} (p : Y ⟶ X) [IsProper p]
    (b : Z ⟶ X) (v : W ⟶ Z) (hv : DenseRange v)
    (s : W ⟶ Y) (hs : s ≫ p = v ≫ b) :
    let j : W ⟶ pullback p b := pullback.lift s v hs
    Function.Surjective (j.imageι ≫ pullback.snd p b) := by
  let j : W ⟶ pullback p b := pullback.lift s v hs
  let q := j.imageι ≫ pullback.snd p b
  change Function.Surjective q
  haveI : IsProper q := by dsimp [q]; infer_instance
  have hq : IsClosed (Set.range q) := by
    simpa only [Set.image_univ] using q.isClosedMap Set.univ isClosed_univ
  have hfac : j.toImage ≫ q = v := by
    change j.toImage ≫ (j.imageι ≫ pullback.snd p b) = v
    rw [← Category.assoc, j.toImage_imageι]
    exact pullback.lift_snd s v hs
  have hsub : Set.range v ⊆ Set.range q := by
    rw [← hfac]
    rintro _ ⟨x, rfl⟩
    exact ⟨j.toImage x, rfl⟩
  intro z
  exact hq.closure_subset_iff.mpr hsub (hv z)

namespace BlowupChart

theorem dense_compl_specIdeal {A : Type u} [CommRing A] (I : Ideal A)
    (h : ∀ p ∈ minimalPrimes A, ¬ I ≤ p) :
    Dense (((specIdeal I).support : Set (Spec (CommRingCat.of A)))ᶜ) := by
  rw [specIdeal, Scheme.IdealSheafData.coe_support_ofIdealTop, Spec_zeroLocus]
  have he : ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ⁻¹'
      (I.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom : Set Γ(Spec (CommRingCat.of A), ⊤))) =
      (I : Set A) := by
    exact SetLike.ext'_iff.mp (I.comap_map_of_bijective _
      (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.bijective)
  rw [he]
  intro x
  change PrimeSpectrum A at x
  haveI := x.isPrime
  obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) (I := ⊥) bot_le
  exact ((PrimeSpectrum.le_iff_specializes ⟨q, hq.isPrime⟩ x).mp hqx).mem_closed
    isClosed_closure (subset_closure (h q hq))

theorem denseRange_principal_lift {A : Type u} [CommRing A] [IsNoetherianRing A]
    {T : Scheme.{u}} (k : T ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion k] :
    ∃ (t : A) (j : Spec (CommRingCat.of (Localization.Away t)) ⟶ T),
      j ≫ k = Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t))) ∧
        DenseRange j := by
  obtain ⟨t, ht, hm⟩ := basicOpen_contains_minimal k.opensRange
  let l := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away t)))
  have hl : Set.range l = (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range _ _
  let hle : Set.range l ⊆ Set.range k := hl ▸ ht
  let j := IsOpenImmersion.lift k l hle
  have hj : j ≫ k = l := IsOpenImmersion.lift_fac _ _ _
  refine ⟨t, j, hj, fun x => ?_⟩
  rw [k.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
  have he : k '' Set.range j = Set.range l := by
    rw [← Set.range_comp]
    exact congrArg (fun f : _ ⟶ Spec (CommRingCat.of A) => Set.range f) hj
  rw [he, hl]
  haveI := (k x).isPrime
  obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le (J := (k x).asIdeal) (I := ⊥) bot_le
  have hsp := (PrimeSpectrum.le_iff_specializes ⟨q, hq.isPrime⟩ (k x)).mp hqx
  exact hsp.mem_closed isClosed_closure
    (subset_closure (hm _ hq (hsp.mem_open k.opensRange.isOpen ⟨x, rfl⟩)))

theorem affine_chart_of_modification {A : Type u} [CommRing A] [IsNoetherianRing A]
    [_root_.IsReduced A] {U Y V : Scheme.{u}} [IsAffine V]
    (i : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]
    (p : Y ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType p]
    (s : U ⟶ Y) [IsSchemeTheoreticallyDominant s] [QuasiCompact s]
    (hs : IsPullback s (𝟙 U) p i) (v : V ⟶ Y) [IsOpenImmersion v] :
    ∃ (I : Ideal A) (a : I) (e : V ≅ chartSpec I a),
      Dense (((specIdeal I).support : Set (Spec (CommRingCat.of A)))ᶜ) ∧
      e.hom ≫ baseMap I a = v ≫ p := by
  haveI : IsOpenImmersion s := MorphismProperty.of_isPullback hs.flip inferInstance
  let T := pullback s v
  let k : T ⟶ Spec (CommRingCat.of A) := pullback.fst s v ≫ i
  haveI : IsOpenImmersion k := by dsimp only [k]; infer_instance
  let l : T ⟶ V := pullback.snd s v
  haveI : IsSchemeTheoreticallyDominant l := inferInstanceAs
    (IsSchemeTheoreticallyDominant (pullback.snd s v))
  haveI : QuasiCompact l := inferInstanceAs (QuasiCompact (pullback.snd s v))
  haveI : AlgebraicGeometry.IsReduced T := isReduced_of_isOpenImmersion k
  haveI : AlgebraicGeometry.IsReduced V := IsSchemeTheoreticallyDominant.isReduced l
  obtain ⟨t, j, hj, hDj⟩ := denseRange_principal_lift k
  let S := Localization.Away t
  let f : Spec (CommRingCat.of S) ⟶ V := j ≫ l
  haveI : IsOpenImmersion (j ≫ k) := hj.symm ▸ IsOpenImmersion.of_isLocalization (S := S) t
  haveI : IsOpenImmersion j := IsOpenImmersion.of_comp j k
  haveI : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion (pullback.snd s v))
  haveI : IsOpenImmersion f := by dsimp only [f]; infer_instance
  haveI : QuasiCompact f := inferInstance
  haveI : IsDominant j := ⟨hDj⟩
  haveI : IsDominant f := by dsimp only [f]; infer_instance
  haveI : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
  let g := v ≫ p
  haveI : LocallyOfFiniteType g := by dsimp only [g]; infer_instance
  have hf : f ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A S)) := by
    have h : l ≫ v ≫ p = k := by
      rw [← Category.assoc, ← pullback.condition (f := s) (g := v), Category.assoc, hs.w,
        Category.id_comp]
    rw [show f = j ≫ l from rfl, Category.assoc, h, hj]
  let R := Γ(V, ⊤)
  let φ : A →+* R := sectionsMap g
  let ψ : R →+* S := (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom.comp f.appTop.hom
  have hψ : Function.Injective ψ :=
    (Scheme.ΓSpecIso (CommRingCat.of S)).commRingCatIsoToRingEquiv.injective.comp
      (f.app_injective ⊤)
  letI : Algebra A R := φ.toAlgebra
  have hφ : φ.FiniteType := by
    dsimp only [φ, sectionsMap]
    exact (HasRingHomProperty.appTop (P := @LocallyOfFiniteType) g inferInstance).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
        (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.surjective)
  letI : Algebra.FiniteType A R := RingHom.finiteType_algebraMap.mp hφ
  let F : R →ₐ[A] S :=
    ⟨ψ, fun a => by
      have eq := congrArg (fun m : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of A) =>
        sectionsMap m a) hf
      rw [sections_precomp, specMap_sections] at eq
      change f.appTop.hom (φ a) = (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom
        (algebraMap A S a) at eq
      exact (Scheme.ΓSpecIso (CommRingCat.of S)).commRingCatIsoToRingEquiv.eq_symm_apply.mp eq⟩
  let L := (⊤ : Subalgebra A R).map F
  have hL : L.FG := Subalgebra.FG.map F Algebra.FiniteType.out
  obtain ⟨n, ⟨E⟩⟩ := finiteType_equiv_chart t hL
  let d := t ^ (n + 1)
  let I := denominatorIdeal L d
  let a : I := ⟨d, mem_denominatorIdeal L d⟩
  let Q : R ≃ₐ[A] L := (Subalgebra.topEquiv (R := A) (A := R)).symm.trans
    ((⊤ : Subalgebra A R).equivMapOfInjective F hψ)
  let P : chart I d ≃ₐ[A] R := E.trans Q.symm
  let e : V ≅ chartSpec I a := V.isoSpec.trans
    (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso P.toRingEquiv).op)
  refine ⟨I, a, e, dense_compl_specIdeal I (fun _ hp =>
    denominatorIdeal_not_le_minimal t (n + 1) L hp), ?_⟩
  apply sectionsMap_injective
  change (sectionsMap (e.hom ≫ baseMap I a)) = φ
  have he : e.hom ≫ baseMap I a = V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) := by
    change (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom P.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (chart I d))) = _
    rw [Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    exact P.commutes x
  rw [he, sections_precomp, specMap_sections, Scheme.toSpecΓ_appTop]
  ext x
  exact (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.apply_symm_apply (φ x)

end BlowupChart

namespace BlowupChart

private theorem mem_closure_of_open_lift {U X B T W : Scheme.{u}}
    (i : U ⟶ X) [IsOpenImmersion i] (b : B ⟶ X)
    (k : T ⟶ B) (d : W ⟶ T) (hd : DenseRange d)
    (l : W ⟶ U) (h : (d ≫ k) ≫ b = l ≫ i) (x : T) :
    k x ∈ closure (Set.range (pullback.fst b i)) := by
  let m := pullback.lift (d ≫ k) l h
  have hs : k '' Set.range d ⊆ Set.range (pullback.fst b i) := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨m w, ?_⟩
    change (m ≫ pullback.fst b i) w = (d ≫ k) w
    rw [pullback.lift_fst]
  exact (closure_mono hs) (image_closure_subset_closure_image k.continuous ⟨x, hd x, rfl⟩)

theorem affine_blowup_dominant {A : Type u} [CommRing A] (I : Ideal A)
    {U : Scheme.{u}} (i : U ⟶ Spec (CommRingCat.of A))
    [IsOpenImmersion i] [QuasiCompact i] [IsSchemeTheoreticallyDominant i] :
    IsDominant (pullback.fst (blowupMap I) i) := by
  constructor
  intro x
  obtain ⟨a, y, hy⟩ := (glueData I).openCover.exists_eq x
  change ↑I at a
  change chartι I a y = x at hy
  rw [← hy]
  let S := Localization.Away (a : A)
  let k : Spec (CommRingCat.of S) ⟶ chartSpec I a :=
    Spec.map (CommRingCat.ofHom (chart I (a : A)).val.toRingHom)
  haveI : IsSchemeTheoreticallyDominant k :=
    specMap_isSchemeTheoreticallyDominant _ Subtype.val_injective
  haveI : QuasiCompact k := by dsimp only [k]; infer_instance
  let q := k ≫ baseMap I a
  have hq : q = Spec.map (CommRingCat.ofHom (algebraMap A S)) := by
    unfold q k baseMap
    rw [← Spec.map_comp]
    rfl
  haveI : Flat q := hq.symm ▸
    (show Flat (Spec.map (CommRingCat.ofHom (algebraMap A S))) from by
      letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A S))) :=
        IsOpenImmersion.of_isLocalization (a : A)
      infer_instance)
  let r := pullback.fst q i
  haveI : IsSchemeTheoreticallyDominant r :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (pullback.fst q i))
  haveI : QuasiCompact r := inferInstanceAs (QuasiCompact (pullback.fst q i))
  refine mem_closure_of_open_lift i (blowupMap I) (chartι I a) (r ≫ k)
    (inferInstance : IsDominant (r ≫ k)).denseRange (pullback.snd q i) ?_ y
  have e : chartι I a ≫ blowupMap I = baseMap I a := chart_blowupMap I a
  calc
    ((r ≫ k) ≫ chartι I a) ≫ blowupMap I = (r ≫ k) ≫ baseMap I a := by
      rw [Category.assoc, e]
    _ = r ≫ q := Category.assoc _ _ _
    _ = pullback.snd q i ≫ i := pullback.condition

theorem affine_blowup_reduced {A : Type u} [CommRing A] [_root_.IsReduced A] (I : Ideal A) :
    AlgebraicGeometry.IsReduced (blowup I) := by
  let C : (blowup I).OpenCover := (glueData I).openCover
  haveI (a : C.I₀) : AlgebraicGeometry.IsReduced (C.X a) := by
    change ↑I at a
    change AlgebraicGeometry.IsReduced (chartSpec I a)
    haveI : _root_.IsReduced (chart I (a : A)) :=
      isReduced_of_injective (chart I (a : A)).val.toRingHom Subtype.val_injective
    infer_instance
  exact AlgebraicGeometry.IsReduced.of_openCover _ C


theorem blowup_dominant_restriction {X B U : Scheme.{u}} [AlgebraicGeometry.IsReduced X]
    {I : X.IdealSheafData} {b : B ⟶ X} (H : IsBlowup b I)
    (i : U ⟶ X) [IsOpenImmersion i] [QuasiCompact i] [IsSchemeTheoreticallyDominant i] :
    IsSchemeTheoreticallyDominant (pullback.fst b i) := by
  let C := X.affineOpenCover.openCover
  let v (j : C.I₀) := C.f j
  let Q : B.OpenCover := C.pullback₁ b
  have local_data (j : C.I₀) :
      AlgebraicGeometry.IsReduced (Q.X j) ∧
      IsDominant (pullback.fst (C.pullbackHom b j) (pullback.snd i (v j))) := by
    let A := X.affineOpenCover.X j
    let φ : Spec A ⟶ X := v j
    let q : Q.X j ⟶ Spec A := C.pullbackHom b j
    let w := pullback.snd i φ
    haveI : IsOpenImmersion φ := inferInstanceAs (IsOpenImmersion (C.f j))
    haveI : AlgebraicGeometry.IsReduced (Spec A) := isReduced_of_isOpenImmersion φ
    haveI : _root_.IsReduced A := (affine_isReduced_iff A).mp inferInstance
    haveI : IsOpenImmersion w := inferInstanceAs (IsOpenImmersion (pullback.snd i φ))
    haveI : QuasiCompact w := inferInstanceAs (QuasiCompact (pullback.snd i φ))
    haveI : IsSchemeTheoreticallyDominant w :=
      inferInstanceAs (IsSchemeTheoreticallyDominant (pullback.snd i φ))
    obtain ⟨J, hJ⟩ := specIdeal_surj (I.comap φ)
    have Hq : IsBlowup q (specIdeal J) := hJ ▸ isBlowup_pullback H φ
    obtain ⟨e, he⟩ := isBlowup_iso (affine_isBlowup J) Hq
    haveI : AlgebraicGeometry.IsReduced (blowup J) := affine_blowup_reduced J
    haveI : IsOpenImmersion e.inv := inferInstance
    refine ⟨isReduced_of_isOpenImmersion e.inv, ?_⟩
    let d := pullback.fst (blowupMap J) w
    haveI : IsDominant d := affine_blowup_dominant J w
    haveI : IsDominant (d ≫ e.hom) := inferInstance
    have hd : (d ≫ e.hom) ≫ q = pullback.snd (blowupMap J) w ≫ w := by
      rw [Category.assoc, he]
      exact pullback.condition
    let f := pullback.lift (d ≫ e.hom) (pullback.snd (blowupMap J) w) hd
    have hf : f ≫ pullback.fst q w = d ≫ e.hom := pullback.lift_fst _ _ _
    haveI : IsDominant (f ≫ pullback.fst q w) := hf.symm ▸ inferInstance
    exact IsDominant.of_comp f (pullback.fst q w)
  haveI (j : Q.I₀) : AlgebraicGeometry.IsReduced (Q.X j) := (local_data j).1
  haveI : AlgebraicGeometry.IsReduced B := AlgebraicGeometry.IsReduced.of_openCover _ Q
  haveI : IsDominant (pullback.fst b i) := by
    constructor
    intro x
    obtain ⟨j, y, hy⟩ := Q.exists_eq x
    let q := C.pullbackHom b j
    let w := pullback.snd i (v j)
    let d := pullback.fst q w
    let l := pullback.snd q w ≫ pullback.fst i (v j)
    haveI : IsDominant d := (local_data j).2
    rw [← hy]
    refine mem_closure_of_open_lift i b (Q.f j) d d.denseRange l ?_ y
    calc
      (d ≫ Q.f j) ≫ b = d ≫ q ≫ v j := by
        rw [Category.assoc]
        exact congrArg (fun g => d ≫ g) (C.pullbackHom_map b j).symm
      _ = pullback.snd q w ≫ w ≫ v j := by
        rw [← Category.assoc d, pullback.condition (f := q)]
        simp only [Category.assoc]
      _ = l ≫ i := by
        rw [Category.assoc, pullback.condition (f := i)]
  exact IsSchemeTheoreticallyDominant.of_isDominant _

end BlowupChart

namespace BlowupChart

variable {A : Type u} [CommRing A]

private theorem cancel_regular {a x y : A} (ha : a ∈ A⁰) (h : x * a = y * a) :
    x = y := by
  apply sub_eq_zero.mp
  apply (mul_right_mem_nonZeroDivisors_eq_zero_iff ha).mp
  rw [sub_mul, h, sub_self]

theorem principal_factor_of_unit_product {I J : Ideal A} {r x y u : A}
    (hr : r ∈ A⁰) (hIJ : I * J = Ideal.span {r}) (hx : x ∈ I) (hy : y ∈ J)
    (hu : IsUnit u) (hxy : r * u = x * y) : x ∈ A⁰ ∧ I = Ideal.span {x} := by
  have hreg : x ∈ A⁰ ∧ y ∈ A⁰ := by
    apply mul_mem_nonZeroDivisors.mp
    rw [← hxy]
    exact mul_mem hr hu.mem_nonZeroDivisors
  refine ⟨hreg.1, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))⟩
  intro z hz
  have hzy := Ideal.mul_mem_mul hz hy
  rw [hIJ] at hzy
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hzy
  have heq : z * u = v * x := cancel_regular hreg.2 (calc
    (z * u) * y = (z * y) * u := by ac_rfl
    _ = (v * r) * u := by rw [hv]
    _ = v * (x * y) := by rw [mul_assoc, hxy]
    _ = (v * x) * y := (mul_assoc _ _ _).symm)
  obtain ⟨e, rfl⟩ := hu
  apply Ideal.mem_span_singleton'.mpr
  refine ⟨(↑e⁻¹ : A) * v, ?_⟩
  apply e.mul_left_inj.mp
  calc
    ((↑e⁻¹ : A) * v * x) * ↑e = ((↑e⁻¹ : A) * ↑e) * (v * x) := by ac_rfl
    _ = z * ↑e := by rw [Units.inv_mul, one_mul, heq]

theorem principal_factor_on_basicOpen {I J P : Ideal A} [P.IsPrime] {r : A}
    (hr : r ∈ A⁰) (hIJ : I * J = Ideal.span {r}) :
    ∃ s ∉ P, ∃ x ∈ I,
      algebraMap A (Localization.Away s) x ∈ (Localization.Away s)⁰ ∧
      I.map (algebraMap A (Localization.Away s)) =
        Ideal.span {algebraMap A (Localization.Away s) x} := by
  have hr' : r ∈ I * J := hIJ ▸ Ideal.mem_span_singleton_self r
  have hfactor : ∃ x ∈ I, ∃ y ∈ J, ∃ s ∉ P, r * s = x * y := by
    by_contra h
    have hle : I * J ≤ Ideal.span {r} * P := by
      apply Ideal.mul_le.mpr
      intro x hx y hy
      have hxy := Ideal.mul_mem_mul hx hy
      rw [hIJ] at hxy
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hxy
      rw [mul_comm s r] at hs
      by_cases hsP : s ∈ P
      · exact Ideal.mem_span_singleton_mul.mpr ⟨s, hsP, hs⟩
      · exact (h ⟨x, hx, y, hy, s, hsP, hs⟩).elim
    obtain ⟨z, hz, hzr⟩ := Ideal.mem_span_singleton_mul.mp (hle hr')
    have hz1 : z = 1 := cancel_regular hr (by simpa [mul_comm] using hzr)
    exact (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P hz (hz1 ▸ isUnit_one))
  obtain ⟨x, hx, y, hy, s, hs, hxy⟩ := hfactor
  let m := algebraMap A (Localization.Away s)
  refine ⟨s, hs, x, hx, ?_⟩
  apply principal_factor_of_unit_product (J := J.map m) (r := m r)
    (y := m y) (u := m s)
  · exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) (Localization.Away s) hr
  · rw [← Ideal.map_mul, hIJ, Ideal.map_span, Set.image_singleton]
  · exact Ideal.mem_map_of_mem _ hx
  · exact Ideal.mem_map_of_mem _ hy
  · exact IsLocalization.Away.algebraMap_isUnit s
  · simpa only [map_mul] using congrArg m hxy

end BlowupChart

namespace BlowupChart

theorem comap_mul_open {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (I J : Y.IdealSheafData) : (I * J).comap f = I.comap f * J.comap f := by
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  let e := (f.appIso U.1).commRingCatIsoToRingEquiv
  change Ideal.comap e.symm.toRingHom (_ * _) =
    Ideal.comap e.symm.toRingHom _ * Ideal.comap e.symm.toRingHom _
  exact (Ideal.comap_symm e).trans ((Ideal.map_mul _ _ _).trans
    (congrArg₂ (· * ·) (Ideal.comap_symm e).symm (Ideal.comap_symm e).symm))

theorem comap_mul_affine {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (I J : Y.IdealSheafData) :
    (I * J).comap f = I.comap f * J.comap f := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [ideal_comap_top]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  rw [ideal_comap_top, ideal_comap_top, Ideal.map_mul]

theorem specIdeal_mul {A : Type u} [CommRing A] (I J : Ideal A) :
    specIdeal (I * J) = specIdeal I * specIdeal J := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  simp [specIdeal, Ideal.map_mul]

end BlowupChart

namespace BlowupChart

theorem cartier_mul_left {X : Scheme.{u}} (I J : X.IdealSheafData)
    (H : IsCartierIdeal (I * J)) : IsCartierIdeal I := by
  intro x
  obtain ⟨V, hx, r, hr, he⟩ := H x
  let R := Γ(X, V)
  let j : Spec R ⟶ X := V.2.fromSpec
  haveI : IsOpenImmersion j := V.2.isOpenImmersion_fromSpec
  obtain ⟨P, hP⟩ := specIdeal_surj (I.comap j)
  obtain ⟨Q, hQ⟩ := specIdeal_surj (J.comap j)
  have hPQ : specIdeal (P * Q) = (I * J).comap j :=
    (specIdeal_mul P Q).trans (by rw [hP, hQ, comap_mul_open])
  have eV : j ''ᵁ (⊤ : (Spec R).Opens) = V.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact TopologicalSpace.Opens.ext V.2.range_fromSpec
  have eV' : (⟨j ''ᵁ (⊤ : (Spec R).Opens), (isAffineOpen_top _).image_of_isOpenImmersion j⟩ :
      X.affineOpens) = V := Subtype.ext eV
  have h₀ : ∃ s : Γ(Spec R, ⊤), s ∈ (Γ(Spec R, ⊤))⁰ ∧
      ((I * J).comap j).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {s} := by
    apply (principal_open_image _ j ⟨⊤, isAffineOpen_top _⟩).mpr
    exact Eq.mpr (congrArg (fun U : X.affineOpens => ∃ s : Γ(X, U),
      s ∈ (Γ(X, U))⁰ ∧ (I * J).ideal U = Ideal.span {s}) eV') ⟨r, hr, he⟩
  obtain ⟨s, hs, hspan⟩ := h₀
  let α := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  have hpq : P * Q = Ideal.span {α s} := by
    let U : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    let e := Scheme.ΓSpecIso R
    have hmap : (specIdeal (P * Q)).ideal U = (P * Q).map e.inv.hom := by
      simp [U, specIdeal, e, Scheme.IdealSheafData.ofIdealTop_ideal]
      rfl
    have h := congrArg (Ideal.map α.toRingHom)
      (hmap.symm.trans ((congrArg (fun L => L.ideal U) hPQ).trans hspan))
    have hi : α.toRingHom.comp e.inv.hom = RingHom.id _ :=
      congrArg CommRingCat.Hom.hom e.inv_hom_id
    rwa [Ideal.map_map, hi, Ideal.map_id, Ideal.map_span, Set.image_singleton] at h
  obtain ⟨y, hy⟩ : x ∈ Set.range j := V.2.range_fromSpec.symm ▸ hx
  change PrimeSpectrum R at y
  haveI := y.isPrime
  obtain ⟨a, ha, b, _, hb, hI⟩ := principal_factor_on_basicOpen
    (P := y.asIdeal) (ringEquiv_regular α hs) hpq
  let S := Localization.Away a
  let m := algebraMap R S
  let v := Spec.map (CommRingCat.ofHom m)
  obtain ⟨z, hz⟩ : y ∈ Set.range v := (PrimeSpectrum.localization_away_comap_range S a).symm ▸ ha
  have hm : ∃ t : Γ(Spec (CommRingCat.of S), ⊤), t ∈ (Γ(Spec (CommRingCat.of S), ⊤))⁰ ∧
      (I.comap (v ≫ j)).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {t} := by
    let β := (Scheme.ΓSpecIso (CommRingCat.of S)).symm.commRingCatIsoToRingEquiv
    refine ⟨β (m b), ringEquiv_regular β hb, ?_⟩
    rw [Scheme.IdealSheafData.comap_comp, ← hP, specIdeal_comap, specMap_sections,
      ← Ideal.map_map, hI, Ideal.map_span, Set.image_singleton]
    rfl
  let f := v ≫ j
  obtain ⟨t, ht, htI⟩ := (principal_open_image I f ⟨⊤, isAffineOpen_top _⟩).mp hm
  exact ⟨⟨_, (isAffineOpen_top _).image_of_isOpenImmersion f⟩, ⟨z, trivial, by
    change j (v z) = x
    rw [hz, hy]⟩, t, ht, htI⟩

end BlowupChart

namespace BlowupChart
theorem comap_map_open {X Y : Scheme.{u}} (I : X.IdealSheafData) (j : X ⟶ Y)
    [IsOpenImmersion j] [QuasiCompact j] : (I.map j).comap j = I := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have h : IsPullback I.subschemeι (𝟙 I.subscheme) j (I.subschemeι ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  unfold Scheme.IdealSheafData.map
  refine Eq.trans ?_ (congrArg (fun J : X.IdealSheafData => J.ideal U) I.ker_subschemeι)
  exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    (I.subschemeι ≫ j) I.subschemeι (𝟙 I.subscheme) j h U).symm

theorem dense_compl_support_map {X Y : Scheme.{u}} (I : X.IdealSheafData) (j : X ⟶ Y)
    [IsOpenImmersion j] [QuasiCompact j] (hI : Dense ((I.support : Set X)ᶜ)) :
    Dense (((I.map j).support : Set Y)ᶜ) := by
  have h : IsNowhereDense (I.support : Set X) :=
    (isClosed_isNowhereDense_iff_compl.mpr ⟨I.support.isClosed.isOpen_compl, hI⟩).2
  have hj : Topology.IsInducing j := j.isOpenEmbedding.isInducing
  rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
  exact (isClosed_isNowhereDense_iff_compl.mp
    ⟨isClosed_closure, (hj.isNowhereDense_image h).closure⟩).2

theorem dense_compl_support_prod {X : Scheme.{u}} {ι : Type*}
    (s : Finset ι) (I : ι → X.IdealSheafData)
    (hI : ∀ i ∈ s, Dense (((I i).support : Set X)ᶜ)) :
    Dense ((((∏ i ∈ s, I i).support) : Set X)ᶜ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      change Dense (((⊤ : X.IdealSheafData).support : Set X)ᶜ)
      simpa only [Scheme.IdealSheafData.support_top,
        TopologicalSpace.Closeds.coe_bot, Set.compl_empty] using (dense_univ : Dense (Set.univ : Set X))
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Scheme.IdealSheafData.support_mul,
        TopologicalSpace.Closeds.coe_sup, Set.compl_union]
      exact (hI i (Finset.mem_insert_self _ _)).inter_of_isOpen_left
        (ih fun j hj => hI j (Finset.mem_insert_of_mem hj)) (I i).support.isClosed.isOpen_compl


end BlowupChart

namespace BlowupChart

theorem idealSheaf_ext_of_openCover {X : Scheme.{u}} (C : X.OpenCover)
    [∀ j, IsAffine (C.X j)] {I J : X.IdealSheafData}
    (h : ∀ j, I.comap (C.f j) = J.comap (C.f j)) : I = J := by
  let U (j : C.I₀) : X.affineOpens :=
    ⟨(C.f j).opensRange, by
      rw [← Scheme.Hom.image_top_eq_opensRange]
      exact (isAffineOpen_top _).image_of_isOpenImmersion (C.f j)⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U C.iSup_opensRange
  intro j
  let V : (C.X j).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have he := congrArg (fun K : (C.X j).IdealSheafData => K.ideal V) (h j)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at he
  have he' := congrArg (Ideal.comap ((C.f j).appIso V.1).hom.hom) he
  simp only [Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.hom_inv_id,
    CommRingCat.hom_id, Ideal.comap_id] at he'
  exact Eq.mp (congrArg (fun W : X.affineOpens => I.ideal W = J.ideal W)
    (Subtype.ext (Scheme.Hom.image_top_eq_opensRange (C.f j)))) he'

theorem comap_mul {X Y : Scheme.{u}} (f : X ⟶ Y) (I J : Y.IdealSheafData) :
    (I * J).comap f = I.comap f * J.comap f := by
  let A := Y.affineCover
  let C : X.OpenCover := A.pullback₁ f
  let D : X.OpenCover := C.bind (fun i => (C.X i).affineCover)
  haveI (j : D.I₀) : IsAffine (D.X j) := by
    change IsAffine ((C.X j.1).affineCover.X j.2)
    infer_instance
  apply idealSheaf_ext_of_openCover D
  rintro ⟨i, j⟩
  let e := (C.X i).affineCover.f j
  let v : D.X ⟨i,j⟩ ⟶ X := e ≫ C.f i
  let q : D.X ⟨i,j⟩ ⟶ A.X i := e ≫ A.pullbackHom f i
  haveI : IsOpenImmersion v := Scheme.Cover.map_prop D ⟨i,j⟩
  haveI : IsOpenImmersion (A.f i) := Scheme.Cover.map_prop A i
  haveI : IsAffine (D.X ⟨i, j⟩) := by
    change IsAffine ((C.X i).affineCover.X j)
    infer_instance
  haveI : IsAffine (A.X i) := by
    change IsAffine (Spec _)
    infer_instance
  have h : v ≫ f = q ≫ A.f i := by
    change (e ≫ C.f i) ≫ f = (e ≫ A.pullbackHom f i) ≫ A.f i
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun z => e ≫ z) (A.pullbackHom_map f i).symm
  change ((I * J).comap f).comap v = (I.comap f * J.comap f).comap v
  rw [comap_mul_open v, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h]
  simp only [Scheme.IdealSheafData.comap_comp, comap_mul_open (A.f i), comap_mul_affine q]

theorem cartier_factor_prod {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData) (h : IsCartierIdeal (∏ j ∈ s, I j))
    (i : ι) (hi : i ∈ s) : IsCartierIdeal (I i) := by
  classical
  rw [← Finset.mul_prod_erase s I hi] at h
  exact cartier_mul_left _ _ h

theorem comap_finsetProd {X Y : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → Y.IdealSheafData) (f : X ⟶ Y) :
    (∏ j ∈ s, I j).comap f = ∏ j ∈ s, (I j).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Scheme.IdealSheafData.comap_top f
  | insert i s hi ih => simp only [Finset.prod_insert hi, comap_mul, ih]

theorem flat_appTop_regular {T X : Scheme.{u}} [IsAffine X] (f : T ⟶ X) [Flat f]
    {a : Γ(X, ⊤)} (ha : a ∈ (Γ(X, ⊤))⁰) : f.appTop.hom a ∈ (Γ(T, ⊤))⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro b hb
  refine T.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (⊤ : T.Opens) from hx) (⊤ : T.Opens).isOpen
  let res := T.presheaf.map (homOfLE hVU).op
  have hmap : f.appTop ≫ res = f.appLE ⊤ V (by simp) := by
    rfl
  have hr := flat_regular _ (f.flat_appLE (isAffineOpen_top X) hV (by simp)) ha
  refine ⟨V, hVU, hxV, ?_⟩
  change res b = res 0
  rw [map_zero]
  apply (mem_nonZeroDivisors_iff_left.mp hr) (res b)
  rw [← hmap, CommRingCat.comp_apply, ← map_mul, hb, map_zero]

theorem cartier_comap_of_generic_flat {T B W : Scheme.{u}} (I : B.IdealSheafData)
    (f : T ⟶ B) (j : W ⟶ T) [QuasiCompact j] [IsSchemeTheoreticallyDominant j]
    [Flat (j ≫ f)] (hI : IsCartierIdeal I) : IsCartierIdeal (I.comap f) := by
  intro x
  obtain ⟨V, hxV, a, ha, hgen⟩ := hI (f x)
  let k : Spec Γ(B, V) ⟶ B := V.2.fromSpec
  haveI : IsOpenImmersion k := V.2.isOpenImmersion_fromSpec
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ f ⁻¹ᵁ V.1 from hxV) (f ⁻¹ᵁ V.1).isOpen
  let l : Spec Γ(T, U) ⟶ T := hU.fromSpec
  haveI : IsOpenImmersion l := hU.isOpenImmersion_fromSpec
  have hrange : Set.range (l ≫ f) ⊆ Set.range k := by
    rintro _ ⟨y, rfl⟩
    rw [V.2.range_fromSpec]
    exact hUV (hU.range_fromSpec ▸ (show l y ∈ Set.range l from ⟨y, rfl⟩))
  let q := IsOpenImmersion.lift k (l ≫ f) hrange
  have hq : q ≫ k = l ≫ f := IsOpenImmersion.lift_fac _ _ _
  let w := pullback.fst l j
  let z := pullback.snd l j
  haveI : QuasiCompact w := inferInstanceAs (QuasiCompact (pullback.fst l j))
  haveI : IsSchemeTheoreticallyDominant w :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (pullback.fst l j))
  haveI : IsOpenImmersion z := inferInstanceAs (IsOpenImmersion (pullback.snd l j))
  have hflat : (w ≫ q) ≫ k = z ≫ (j ≫ f) := by
    rw [Category.assoc, hq, ← Category.assoc w, pullback.condition (f := l), Category.assoc]
  haveI : Flat ((w ≫ q) ≫ k) := hflat.symm ▸ inferInstance
  haveI : Flat (w ≫ q) := by
    let H : IsPullback (w ≫ q) (𝟙 _) k ((w ≫ q) ≫ k) :=
      IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
    exact MorphismProperty.of_isPullback H.flip inferInstance
  have eV : k ''ᵁ (⊤ : (Spec Γ(B, V)).Opens) = V.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact TopologicalSpace.Opens.ext V.2.range_fromSpec
  have eV' : (⟨k ''ᵁ (⊤ : (Spec Γ(B, V)).Opens),
      (isAffineOpen_top _).image_of_isOpenImmersion k⟩ : B.affineOpens) = V := Subtype.ext eV
  obtain ⟨r, hr, hI'⟩ : ∃ r : Γ(Spec Γ(B, V), ⊤), r ∈ (Γ(Spec Γ(B, V), ⊤))⁰ ∧
      (I.comap k).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r} := (principal_open_image I k ⟨⊤, isAffineOpen_top _⟩).mpr
    (Eq.mpr (congrArg (fun O : B.affineOpens => ∃ r : Γ(B, O),
      r ∈ (Γ(B, O))⁰ ∧ I.ideal O = Ideal.span {r}) eV') ⟨a, ha, hgen⟩)
  have hreg : q.appTop.hom r ∈ (Γ(Spec Γ(T, U), ⊤))⁰ := by
    apply regular_of_injective w.appTop.hom (w.app_injective ⊤)
    exact flat_appTop_regular (w ≫ q) hr
  have hspan : ((I.comap f).comap l).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {q.appTop.hom r} := by
    rw [← Scheme.IdealSheafData.comap_comp, ← hq, Scheme.IdealSheafData.comap_comp,
      ideal_comap_top, hI', Ideal.map_span, Set.image_singleton]
  let O : (Spec Γ(T, U)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨b, hb, hgen'⟩ :=
    (principal_open_image (I.comap f) l O).mp ⟨_, hreg, hspan⟩
  have hx : x ∈ Set.range l := hU.range_fromSpec.symm ▸ hxU
  obtain ⟨y, hy⟩ := hx
  let O' : T.affineOpens := ⟨l ''ᵁ O.1, O.2.image_of_isOpenImmersion l⟩
  exact ⟨O', ⟨y, trivial, hy⟩, b, hb, hgen'⟩

end BlowupChart

namespace BlowupChart

/- The strict transform meets every fiber over the blowup. Its image in each factor
blowup identifies a chart in which the lift can be defined. -/
theorem lift_of_cartier_charts {A : Type u} [CommRing A]
    {U Y B : Scheme.{u}} (i : U ⟶ Spec (CommRingCat.of A))
    [IsOpenImmersion i] [QuasiCompact i]
    (p : Y ⟶ Spec (CommRingCat.of A)) [IsProper p]
    (s : U ⟶ Y) (hs : IsPullback s (𝟙 U) p i)
    (b : B ⟶ Spec (CommRingCat.of A))
    [IsSchemeTheoreticallyDominant (pullback.fst b i)]
    (V : Y.OpenCover) (I : V.I₀ → Ideal A) (a : ∀ k, I k)
    (e : ∀ k, V.X k ≅ chartSpec (I k) (a k))
    (he : ∀ k, (e k).hom ≫ baseMap (I k) (a k) = V.f k ≫ p)
    (hc : ∀ k, IsCartierIdeal ((specIdeal (I k)).comap b)) :
    ∃ q : B ⟶ Y, q ≫ p = b := by
  classical
  let v := pullback.fst b i
  let t := pullback.snd b i ≫ s
  have ht : t ≫ p = v ≫ b := by
    rw [Category.assoc, hs.w, Category.id_comp]
    exact pullback.condition.symm
  let j := pullback.lift t v ht
  let r := j.imageι ≫ pullback.fst p b
  let k := j.imageι ≫ pullback.snd p b
  have hkp : r ≫ p = k ≫ b := by
    simp only [r, k, Category.assoc, pullback.condition (f := p)]
  have hjk : j.toImage ≫ k = v := by
    change j.toImage ≫ (j.imageι ≫ pullback.snd p b) = v
    rw [← Category.assoc, j.toImage_imageι, pullback.lift_snd]
  haveI : IsOpenImmersion v := inferInstanceAs (IsOpenImmersion (pullback.fst b i))
  haveI : QuasiCompact v := inferInstanceAs (QuasiCompact (pullback.fst b i))
  haveI : QuasiCompact (j ≫ pullback.snd p b) := by
    change QuasiCompact (pullback.lift t v ht ≫ _)
    rwa [pullback.lift_snd]
  haveI : QuasiCompact j := QuasiCompact.of_comp j (pullback.snd p b)
  haveI : QuasiCompact j.toImage := by
    haveI : QuasiCompact (j.toImage ≫ j.imageι) := j.toImage_imageι.symm ▸ inferInstance
    exact QuasiCompact.of_comp j.toImage j.imageι
  haveI : IsSchemeTheoreticallyDominant j.toImage := toImage_dominant j
  have hsur : Function.Surjective k := strictTransform_surjective p b v
    (inferInstance : IsDominant v).denseRange t ht
  have local_lift (x : B) : ∃ (L : Scheme.{u}) (m : L ⟶ B) (l : L ⟶ Y),
      IsOpenImmersion m ∧ x ∈ Set.range m ∧ l ≫ p = m ≫ b := by
    obtain ⟨z, hz⟩ := hsur x
    obtain ⟨u, w, hw⟩ := V.exists_eq (r z)
    let P := pullback r (V.f u)
    let f := pullback.fst r (V.f u)
    let g := pullback.snd r (V.f u)
    have hfg : f ≫ r = g ≫ V.f u := pullback.condition
    haveI : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (pullback.fst r (V.f u)))
    obtain ⟨z', hz'⟩ : z ∈ Set.range f := by
      rw [IsOpenImmersion.range_pullbackFst (V.f u) r]
      exact ⟨w, hw⟩
    let f' := f ≫ k
    let δ := pullback.fst f j.toImage
    let θ := pullback.snd f j.toImage
    haveI : QuasiCompact δ := inferInstanceAs (QuasiCompact (pullback.fst f j.toImage))
    haveI : IsSchemeTheoreticallyDominant δ :=
      inferInstanceAs (IsSchemeTheoreticallyDominant (pullback.fst f j.toImage))
    haveI : IsOpenImmersion θ := inferInstanceAs (IsOpenImmersion (pullback.snd f j.toImage))
    have hflat : δ ≫ f' = θ ≫ v := by
      change δ ≫ f ≫ k = θ ≫ v
      rw [← Category.assoc δ f k, pullback.condition (f := f), Category.assoc, hjk]
    haveI : Flat (δ ≫ f') := hflat.symm ▸ inferInstance
    let J := I u
    let a' := a u
    have H := affine_isBlowup J
    obtain ⟨l, hl, _⟩ := H.2 B b (hc u)
    have hreg : IsCartierIdeal ((specIdeal J).comap (f' ≫ b)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact cartier_comap_of_generic_flat _ f' δ (hc u)
    let m₁ := f' ≫ l
    let m₂ := g ≫ (e u).hom ≫ chartι J a'
    have hm₁ : m₁ ≫ blowupMap J = f' ≫ b := by
      simp only [m₁, Category.assoc, hl]
    have hm₂ : m₂ ≫ blowupMap J = f' ≫ b := by
      change (g ≫ (e u).hom ≫ chartι J a') ≫ blowupMap J = (f ≫ k) ≫ b
      simp only [Category.assoc]
      rw [show chartι J a' ≫ blowupMap J = baseMap J a' from chart_blowupMap J a',
        show (e u).hom ≫ baseMap J a' = V.f u ≫ p from he u,
        ← Category.assoc g, ← hfg, Category.assoc, hkp]
    have hm := (H.2 P (f' ≫ b) hreg).unique hm₁ hm₂
    have hx : l x ∈ Set.range (chartι J a') := by
      refine ⟨(e u).hom (g z'), ?_⟩
      change m₂ z' = l x
      rw [← hm]
      change l (k (f z')) = l x
      rw [hz', hz]
    let L := pullback l (chartι J a')
    let m := pullback.fst l (chartι J a')
    let n := pullback.snd l (chartι J a')
    haveI : IsOpenImmersion (chartι J a') := (glueData J).ι_isOpenImmersion a'
    haveI : IsOpenImmersion m := inferInstanceAs
      (IsOpenImmersion (pullback.fst l (chartι J a')))
    refine ⟨L, m, n ≫ (e u).inv ≫ V.f u, inferInstance, ?_, ?_⟩
    · rwa [IsOpenImmersion.range_pullbackFst (chartι J a') l]
    · have hn : m ≫ l = n ≫ chartι J a' := pullback.condition
      have hbase : (e u).inv ≫ V.f u ≫ p = baseMap J a' := by rw [← he, Iso.inv_hom_id_assoc]
      rw [Category.assoc, Category.assoc, hbase, ← chart_blowupMap J a']
      change n ≫ chartι J a' ≫ blowupMap J = m ≫ b
      rw [← Category.assoc, ← hn, Category.assoc, hl]
  choose L m l hm hx hl using local_lift
  letI (x : B) : IsOpenImmersion (m x) := hm x
  let C : B.OpenCover := {
    I₀ := B
    X := L
    f := m
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun x => ⟨x, hx x⟩, inferInstance⟩ }
  obtain ⟨q, hq, _⟩ := Modification.glue_lifts i p s hs b C l hl
  exact ⟨q, hq⟩

end BlowupChart


namespace Modification

theorem baseChange_data {X Y U V : Scheme.{u}}
    {i : U ⟶ X} {p : Y ⟶ X} {s : U ⟶ Y} (hs : IsPullback s (𝟙 U) p i)
    (v : V ⟶ X) :
    ∃ t : pullback i v ⟶ pullback p v,
      IsPullback t (pullback.fst i v) (pullback.fst p v) s ∧
      IsPullback t (𝟙 _) (pullback.snd p v) (pullback.snd i v) := by
  let u := pullback.fst i v
  let w := pullback.snd i v
  have hi : s ≫ p = i := hs.w.trans (Category.id_comp i)
  have h : (u ≫ s) ≫ p = w ≫ v := by
    rw [Category.assoc, hi]
    exact pullback.condition
  let t := pullback.lift (u ≫ s) w h
  have ht₁ : t ≫ pullback.fst p v = u ≫ s := pullback.lift_fst _ _ _
  have ht₂ : t ≫ pullback.snd p v = w := pullback.lift_snd _ _ _
  refine ⟨t, ?_, ?_⟩
  · apply IsPullback.of_right _ ht₁ (IsPullback.of_hasPullback p v).flip
    rw [ht₂, hi]
    exact (IsPullback.of_hasPullback i v).flip
  · apply IsPullback.of_right _ (ht₂.trans (Category.id_comp w).symm)
      (IsPullback.of_hasPullback p v)
    have H := (IsPullback.of_id_snd (f := u)).paste_horiz hs
    rw [ht₁, ← pullback.condition (f := i) (g := v)]
    simpa only [Category.comp_id] using H

end Modification

private theorem modification_dominated_by_blowup
    {X U Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [IsLocallyNoetherian X]
    [AlgebraicGeometry.IsReduced X]
    (i : U ⟶ X) [IsOpenImmersion i] [QuasiCompact i] [IsSchemeTheoreticallyDominant i]
    (p : Y ⟶ X) [IsProper p] (s : U ⟶ Y) [IsSchemeTheoreticallyDominant s]
    (hs : IsPullback s (𝟙 U) p i) :
    ∃ (B : Scheme.{u}) (q : B ⟶ Y) (I : X.IdealSheafData),
      Dense ((I.support : Set X)ᶜ) ∧ IsBlowup (q ≫ p) I := by
  classical
  let C := X.affineOpenCover.openCover.finiteSubcover
  let A (j : C.I₀) := X.affineOpenCover.X (X.affineOpenCover.openCover.idx j.1)
  let v (j : C.I₀) : Spec (A j) ⟶ X := C.f j
  let Y' (j : C.I₀) := pullback p (v j)
  let U' (j : C.I₀) := pullback i (v j)
  let p' (j : C.I₀) : Y' j ⟶ Spec (A j) := pullback.snd p (v j)
  let i' (j : C.I₀) : U' j ⟶ Spec (A j) := pullback.snd i (v j)
  choose s' hs₁ hs₂ using (fun j : C.I₀ => Modification.baseChange_data hs (v j))
  haveI (j : C.I₀) : IsOpenImmersion (v j) :=
    inferInstanceAs (IsOpenImmersion (C.f j))
  haveI proper_p (j : C.I₀) : IsProper (p' j) :=
    inferInstanceAs (IsProper (pullback.snd p (v j)))
  haveI open_i (j : C.I₀) : IsOpenImmersion (i' j) :=
    inferInstanceAs (IsOpenImmersion (pullback.snd i (v j)))
  haveI compact_i (j : C.I₀) : QuasiCompact (i' j) :=
    inferInstanceAs (QuasiCompact (pullback.snd i (v j)))
  haveI dominant_i (j : C.I₀) : IsSchemeTheoreticallyDominant (i' j) :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (pullback.snd i (v j)))
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : IsOpenImmersion s := MorphismProperty.of_isPullback hs.flip inferInstance
  haveI dominant_s (j : C.I₀) : IsSchemeTheoreticallyDominant (s' j) :=
    IsSchemeTheoreticallyDominant.of_isPullback (hs₁ j).flip
  haveI open_s (j : C.I₀) : IsOpenImmersion (s' j) :=
    MorphismProperty.of_isPullback (hs₂ j).flip inferInstance
  haveI (j : C.I₀) : IsLocallyNoetherian (Spec (A j)) :=
    isLocallyNoetherian_of_isOpenImmersion (v j)
  haveI noetherian_y (j : C.I₀) : IsLocallyNoetherian (Y' j) :=
    LocallyOfFiniteType.isLocallyNoetherian (p' j)
  haveI (j : C.I₀) : CompactSpace (Y' j) := QuasiCompact.compactSpace_of_compactSpace (p' j)
  let V (j : C.I₀) := (Y' j).affineCover.finiteSubcover
  have chart (j : C.I₀) (k : (V j).I₀) :
      ∃ (J : Ideal (A j)) (a : J) (e : (V j).X k ≅ BlowupChart.chartSpec J a),
        Dense (((BlowupChart.specIdeal J).support : Set (Spec (A j)))ᶜ) ∧
        e.hom ≫ BlowupChart.baseMap J a = (V j).f k ≫ p' j := by
    have hN : IsNoetherianRing (A j) := isLocallyNoetherian_Spec.mp inferInstance
    have hR : _root_.IsReduced (A j) :=
      (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion (v j))
    have hAff : IsAffine ((V j).X k) := by
      change IsAffine (Spec _)
      infer_instance
    letI : IsProper (p' j) := proper_p j
    letI : IsOpenImmersion (s' j) := open_s j
    letI : IsLocallyNoetherian (Y' j) := noetherian_y j
    exact @BlowupChart.affine_chart_of_modification (A j) _ hN hR
      (U' j) (Y' j) ((V j).X k) hAff (i' j) (open_i j) (p' j) inferInstance
      (s' j) (dominant_s j) inferInstance (hs₂ j) ((V j).f k) ((V j).map_prop k)
  choose J a e hd he using chart
  haveI (j : C.I₀) : Fintype (V j).I₀ := inferInstanceAs
    (Fintype ((Y' j).affineCover.finiteSubcover.I₀))
  -- Extend the chart centers to X and take their finite product.
  let F (k : Σ j : C.I₀, (V j).I₀) : X.IdealSheafData :=
    (BlowupChart.specIdeal (J k.1 k.2)).map (v k.1)
  let I := ∏ k ∈ Finset.univ, F k
  have hI : Dense ((I.support : Set X)ᶜ) :=
    BlowupChart.dense_compl_support_prod _ F (fun k _ =>
      BlowupChart.dense_compl_support_map _ (v k.1) (hd k.1 k.2))
  obtain ⟨B, b, H⟩ := BlowupChart.exists_isBlowup I
  haveI : IsSchemeTheoreticallyDominant (pullback.fst b i) :=
    BlowupChart.blowup_dominant_restriction H i
  let D : B.OpenCover := C.pullback₁ b
  have loc (j : C.I₀) :
      ∃ q : D.X j ⟶ Y, q ≫ p = D.f j ≫ b := by
    let q : D.X j ⟶ Spec (A j) := C.pullbackHom b j
    haveI : IsOpenImmersion (i' j) := open_i j
    haveI : QuasiCompact (i' j) := compact_i j
    haveI : IsSchemeTheoreticallyDominant (i' j) := dominant_i j
    have hq : q ≫ v j = D.f j ≫ b := C.pullbackHom_map b j
    have HB : IsBlowup q (I.comap (v j)) := BlowupChart.isBlowup_pullback H (v j)
    haveI : AlgebraicGeometry.IsReduced (Spec (A j)) := isReduced_of_isOpenImmersion (v j)
    have hqDominant : IsSchemeTheoreticallyDominant (pullback.fst q (i' j)) :=
      BlowupChart.blowup_dominant_restriction (X := Spec (A j)) HB (i' j)
    have hcart (k : (V j).I₀) : IsCartierIdeal ((BlowupChart.specIdeal (J j k)).comap q) := by
      have ht := HB.1
      change IsCartierIdeal (((∏ l ∈ Finset.univ, F l).comap (v j)).comap q) at ht
      rw [BlowupChart.comap_finsetProd Finset.univ F (v j),
        BlowupChart.comap_finsetProd Finset.univ (fun l => (F l).comap (v j)) q] at ht
      have hk := BlowupChart.cartier_factor_prod _ _ ht
        (⟨j, k⟩ : Σ j : C.I₀, (V j).I₀) (Finset.mem_univ _)
      change IsCartierIdeal ((((BlowupChart.specIdeal (J j k)).map (v j)).comap (v j)).comap q) at hk
      rwa [BlowupChart.comap_map_open] at hk
    obtain ⟨l, hl⟩ := @BlowupChart.lift_of_cartier_charts (A j) _ (U' j) (Y' j) (D.X j)
      (i' j) (open_i j) (compact_i j) (p' j) (proper_p j) (s' j) (hs₂ j)
      q hqDominant (V j) (J j) (a j) (e j) (he j) hcart
    refine ⟨l ≫ pullback.fst p (v j), ?_⟩
    have hl' : l ≫ pullback.snd p (v j) = q := hl
    rw [Category.assoc, pullback.condition (f := p), ← Category.assoc, hl', hq]
  choose q hq using loc
  obtain ⟨f, hf, _⟩ := Modification.glue_lifts i p s hs b D q hq
  exact ⟨B, f, I, hI, hf.symm ▸ H⟩


theorem OMA.solution : type_of% @OMA.S_mo_366308.main := by
  intro R K _ _ _ _ _ _ C D c d hc hd
  dsimp only
  intro f hf
  let η := Spec.map (CommRingCat.ofHom (algebraMap R K))
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  letI : IsLocalization.Away π K := localizationAway_uniformizer R K hπ
  haveI : IsOpenImmersion η := IsOpenImmersion.of_isLocalization π
  haveI : QuasiCompact η := by dsimp [η]; infer_instance
  haveI : IsSchemeTheoreticallyDominant η :=
    specMap_isSchemeTheoreticallyDominant _ (IsFractionRing.injective R K)
  haveI : IsProper c := hc.1
  haveI : IsProper d := hd.1
  haveI : Flat c := hc.2.1
  haveI : LocallyOfFinitePresentation c := hc.2.2.1
  letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated c
  let U := pullback c η
  let i : U ⟶ C := pullback.fst c η
  let f₀ : U ⟶ D := f ≫ pullback.fst d η
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  letI : GeometricallyReduced c := Modification.prestable_geometricallyReduced c hc
  letI : AlgebraicGeometry.IsReduced C := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian c
  haveI : IsSchemeTheoreticallyDominant i :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (pullback.fst c η))
  change f ≫ pullback.snd d η = pullback.snd c η at hf
  have hf₀ : i ≫ c = f₀ ≫ d := calc
    _ = pullback.snd c η ≫ η := pullback.condition
    _ = (f ≫ pullback.snd d η) ≫ η := by rw [hf]
    _ = _ := by simp only [f₀, Category.assoc, pullback.condition]
  haveI : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (pullback.fst c η))
  haveI : QuasiCompact i := inferInstanceAs (QuasiCompact (pullback.fst c η))
  obtain ⟨Y, p, q, s, hp, hq, hsf, hsd, hs⟩ := graphClosure c d i f₀ hf₀
  letI : IsProper p := hp
  letI : IsSchemeTheoreticallyDominant s := hsd
  obtain ⟨B, a, I, hI, hb⟩ := modification_dominated_by_blowup i p s hs
  let b := a ≫ p
  let g := a ≫ q
  have h : g ≫ d = b ≫ c := by simp [b, g, hq]
  refine ⟨B, b, I, g, hI, hb, h, ?_⟩
  let bη := pullback.map (b ≫ c) η c η b (𝟙 _) (𝟙 _) (by simp) (by simp)
  let gη := pullback.map (b ≫ c) η d η g (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp)
  change bη ≫ f = gη
  have hbη : bη ≫ i = pullback.fst (b ≫ c) η ≫ b := by
    simp only [bη, i, pullback.map, pullback.lift_fst]
  have hw : (pullback.fst (b ≫ c) η ≫ a) ≫ p = bη ≫ i := by
    exact (Category.assoc _ _ _).trans hbη.symm
  obtain ⟨l, hl₁, hl₂⟩ := hs.exists_lift _ _ hw
  have hl : l = bη := by simpa only [Category.comp_id] using hl₂
  rw [hl] at hl₁
  apply pullback.hom_ext
  · calc
      (bη ≫ f) ≫ pullback.fst d η = bη ≫ s ≫ q := by
        rw [hsf]; simp [f₀]
      _ = gη ≫ pullback.fst d η := by
        rw [← Category.assoc bη, hl₁]
        simp only [Category.assoc, gη, g, pullback.map, pullback.lift_fst]
  · calc
      (bη ≫ f) ≫ pullback.snd d η = bη ≫ (f ≫ pullback.snd d η) :=
        Category.assoc _ _ _
      _ = bη ≫ pullback.snd c η := congrArg (fun k : U ⟶ Spec (CommRingCat.of K) => bη ≫ k) hf
      _ = gη ≫ pullback.snd d η := by
        simp only [bη, gη, pullback.map, pullback.lift_snd, Category.comp_id]
