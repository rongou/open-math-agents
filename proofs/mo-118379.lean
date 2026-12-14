import OMAStatements.S_mo_118379

/-
Crux. For every type k in universe u with Field k and Finite k, and every
X : SchemeOver k, if IsVariety X, there exist Y : SchemeOver k and
i : Y ⟶ X such that IsOpenImmersion i.left, IsVariety Y, and IsLiftable Y.
The domain Y is nonempty by IsVariety, so its image is dense in X.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Polynomial
open OMA.S_mo_118379

universe u

private theorem finiteFieldReduction (k : Type u) [Field k] [Finite k] :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K)
      (r : 𝓞 K →+* k), Function.Surjective r := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  let n := orderOf g
  have hn : 0 < n := orderOf_pos g
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero (n : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  let F := CyclotomicField n ℚ
  letI : IsCyclotomicExtension {n} ℚ F :=
    CyclotomicField.isCyclotomicExtension n ℚ
  letI : NumberField F := inferInstanceAs (NumberField (CyclotomicField n ℚ))
  let K := ULift.{u} F
  let e : K ≃+* F := ULift.ringEquiv
  letI : NumberField K := NumberField.of_ringEquiv F K e.symm
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ F
  have hg' : IsPrimitiveRoot (g : k) n :=
    IsPrimitiveRoot.iff_orderOf.mpr orderOf_units
  have hm : minpoly ℤ hζ.toInteger = cyclotomic n ℤ := by
    rw [← minpoly.algebraMap_eq (IsFractionRing.injective (𝓞 F) F) hζ.toInteger]
    exact (cyclotomic_eq_minpoly hζ hn).symm
  let hA := IsAdjoinRoot.mkOfAdjoinEqTop
    (RingOfIntegers.isIntegral hζ.toInteger) (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ)
  have hz : (minpoly ℤ hζ.toInteger).eval₂ (Int.castRingHom k) (g : k) = 0 := by
    rw [hm, eval₂_eq_eval_map, map_cyclotomic_int]
    exact hg'.isRoot_cyclotomic hn
  let f : 𝓞 F →+* k := hA.lift (Int.castRingHom k) (g : k) hz
  have hf : Function.Surjective f := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    let x' := Units.mk0 x hx
    obtain ⟨m, hm'⟩ := (Submonoid.mem_powers_iff _ _).mp ((mem_powers_iff_mem_zpowers).mpr (hg x'))
    refine ⟨hA.root ^ m, ?_⟩
    have heq : f hA.root = (g : k) := hA.lift_root hz
    rw [map_pow, heq]
    exact congrArg (fun y : kˣ => (y : k)) hm'
  exact ⟨K, inferInstance, inferInstance, f.comp (RingOfIntegers.mapRingEquiv e).toRingHom,
    hf.comp (RingOfIntegers.mapRingEquiv e).surjective⟩

open scoped TensorProduct nonZeroDivisors

private theorem mvPolynomialIntegrallyClosed (R : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) R) := by
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
  | succ n ih =>
    letI := ih
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv

private theorem monicPrime {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {P : R[X]} (hm : P.Monic) (hi : Irreducible P) : Prime P := by
  let F := FractionRing R
  let f : R →+* F := algebraMap R F
  have hp : Prime (P.map f) :=
    irreducible_iff_prime.mp ((hm.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hi)
  refine ⟨hm.ne_zero, hi.not_isUnit, fun a b hab => ?_⟩
  have hmap : P.map f ∣ a.map f * b.map f := by
    rw [← Polynomial.map_mul]
    exact (Polynomial.map_dvd_map f (IsFractionRing.injective R F) hm).mpr hab
  exact (hp.dvd_mul.mp hmap).imp
    (Polynomial.map_dvd_map f (IsFractionRing.injective R F) hm).mp
    (Polynomial.map_dvd_map f (IsFractionRing.injective R F) hm).mp

private theorem includeRightSurjective {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] (h : Function.Surjective (algebraMap R S)) :
    Function.Surjective (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)) := by
  let f : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  change Function.Surjective f
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero f⟩
  | tmul s a =>
    obtain ⟨r, rfl⟩ := h s
    refine ⟨r • a, ?_⟩
    change 1 ⊗ₜ[R] (r • a) = algebraMap R S r ⊗ₜ[R] a
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add f a b⟩

private noncomputable def specOver (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    SchemeOver k := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

private noncomputable def specAlgIso {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  refine Over.isoMk (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op) ?_
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R A)) = Spec.map (CommRingCat.ofHom (algebraMap R B))
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact e.commutes r

private theorem hypersurfaceLift {k : Type u} [Field k] [Finite k] {n : ℕ}
    {p : (MvPolynomial (Fin n) k)[X]} (hm : p.Monic) (hi : Irreducible p)
    {b : AdjoinRoot p} (hb : b ≠ 0) : IsLiftable (specOver k (Localization.Away b)) := by
  classical
  obtain ⟨K, _, _, r, hr⟩ := finiteFieldReduction k
  let R := 𝓞 K
  letI : Algebra R k := r.toAlgebra
  let C := MvPolynomial (Fin n) R
  let f : C →+* MvPolynomial (Fin n) k := MvPolynomial.map r
  obtain ⟨P, hmap, _, hP⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (MvPolynomial.map_surjective (σ := Fin n) r hr) p) hm
  have hPi : Irreducible P := by
    apply Polynomial.Monic.irreducible_of_irreducible_map f P hP
    exact hmap.symm ▸ hi
  let A := AdjoinRoot P
  let E : k ⊗[R] C ≃ₐ[k] MvPolynomial (Fin n) k := MvPolynomial.algebraTensorAlgEquiv R k
  let f' : C →ₐ[R] k ⊗[R] C := Algebra.TensorProduct.includeRight
  have hcomp : E.toRingHom.comp f'.toRingHom = f := by
    have he (c : C) : E ((1 : k) ⊗ₜ[R] c) = f c := by
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
      rfl
    exact DFunLike.ext _ _ he
  have hPmap : (P.map f'.toRingHom).map E.toRingHom = p := by
    rw [Polynomial.map_map, hcomp, hmap]
  let e : k ⊗[R] A ≃ₐ[k] AdjoinRoot p :=
    (AdjoinRoot.tensorAlgEquiv P (P.map f'.toRingHom) rfl).trans
      (AdjoinRoot.mapAlgEquiv E _ _ (hPmap ▸ Associated.refl _))
  obtain ⟨a, ha⟩ := (e.surjective.comp
    (includeRightSurjective (R := R) (S := k) (A := A) hr)) b
  change e (1 ⊗ₜ[R] a) = b at ha
  have ha' : a ≠ 0 := by
    intro h
    exact hb (by simpa [h] using ha.symm)
  let B := Localization.Away a
  let rB : R →+* B := algebraMap R B
  let π := Spec.map (CommRingCat.ofHom rB)
  letI : IsIntegrallyClosed C := mvPolynomialIntegrallyClosed R n
  letI : IsDomain A := AdjoinRoot.isDomain_of_prime (monicPrime hP hPi)
  letI : IsDomain B := IsLocalization.Away.isDomain B ha'
  letI : Module.Free C A := hP.free_adjoinRoot
  letI : Module.Finite C A := hP.finite_adjoinRoot
  letI : Module.Flat R A := Module.Flat.trans R C A
  letI : Module.Flat R B := Module.Flat.trans R A B
  letI : Algebra.FiniteType R A := Algebra.FiniteType.trans (R := R) (S := C) inferInstance inferInstance
  letI : Algebra.FiniteType R B := Algebra.FiniteType.trans (R := R) (S := A) inferInstance inferInstance
  refine ⟨K, inferInstance, inferInstance, r, hr, Spec (.of B), π, ?_, inferInstance,
    inferInstance, ?_, ?_, ?_⟩
  · exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  · exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  · have hd : P.degree ≠ 0 := (lt_of_not_ge (fun h =>
        hPi.not_isUnit (by rw [hP.degree_le_zero_iff_eq_one.mp h]; exact isUnit_one))).ne'
    have hCA : Function.Injective (algebraMap C A) := AdjoinRoot.of.injective_of_degree_ne_zero hd
    have hRC : Function.Injective (algebraMap R C) := MvPolynomial.C_injective _ _
    have hAB : Function.Injective (algebraMap A B) :=
      IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors ha')
    have hRB : Function.Injective rB := by
      change Function.Injective (algebraMap R B)
      rw [IsScalarTower.algebraMap_eq R A B, IsScalarTower.algebraMap_eq R C A]
      exact hAB.comp (hCA.comp hRC)
    letI : Algebra K (B ⊗[R] K) := Algebra.TensorProduct.rightAlgebra
    letI : IsDomain (B ⊗[R] K) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (B ⊗[R] K)
        (show Algebra.algebraMapSubmonoid B R⁰ ≤ B⁰ from
          map_le_nonZeroDivisors_of_injective rB hRB le_rfl)
    exact IsIntegral.of_isIso (pullbackSpecIso R B K).inv
  · let e' := IsLocalization.Away.tensorProductEquivTMulRight R k a B
    let e'' : Localization.Away ((1 : k) ⊗ₜ[R] a) ≃ₐ[k] Localization.Away b :=
      IsLocalization.algEquivOfAlgEquiv
        (M := Submonoid.powers ((1 : k) ⊗ₜ[R] a)) (T := Submonoid.powers b)
        _ _ e ((Submonoid.map_powers e _).trans (congrArg Submonoid.powers ha))
    let E' := (Algebra.TensorProduct.comm R B k).toRingEquiv.trans (e'.trans e'').toRingEquiv
    letI : Algebra k (B ⊗[R] k) := Algebra.TensorProduct.rightAlgebra
    let E'' : B ⊗[R] k ≃ₐ[k] Localization.Away b :=
      { __ := E'
        commutes' := fun x => by
          change (e'.trans e'') (x ⊗ₜ[R] 1) = algebraMap k (Localization.Away b) x
          exact (e'.trans e'').commutes x }
    change Nonempty (Over.mk (pullback.snd
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R k)))) ≅ specOver k (Localization.Away b))
    let I : Over.mk (pullback.snd
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R k)))) ≅ specOver k (B ⊗[R] k) :=
      Over.isoMk (pullbackSpecIso R B k) (pullbackSpecIso_hom_snd R B k)
    exact ⟨I ≪≫ specAlgIso E''.symm⟩

open scoped nonZeroDivisors IntermediateField.algebraAdjoinAdjoin

private theorem hypersurfaceFractionModel (k F : Type u) [Field k] [PerfectField k]
    [Field F] [Algebra k F] [Algebra.EssFiniteType k F] :
    ∃ (n : ℕ) (p : (MvPolynomial (Fin n) k)[X]), p.Monic ∧ Irreducible p ∧
      ∃ (C : Subalgebra k F), Nonempty (AdjoinRoot p ≃ₐ[k] C) ∧ IsFractionRing C F := by
  classical
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  let B := Algebra.adjoin k (s : Set F)
  let E := IntermediateField.adjoin k (s : Set F)
  letI : Algebra.IsSeparable E F := hsep
  letI : Algebra.EssFiniteType E F := Algebra.EssFiniteType.of_comp k E F
  letI : Module.Finite E F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨x, hx⟩ := Field.exists_primitive_element E F
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization B⁰ x
    (Algebra.IsIntegral.isIntegral (R := E) x)
  let a : F := m • x
  have hm' : (algebraMap E F (algebraMap B E m.val)) ≠ 0 := by
    exact (map_ne_zero_iff _ (algebraMap E F).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective B E)).mpr (nonZeroDivisors.ne_zero m.prop))
  have heq : IntermediateField.adjoin E {a} = ⊤ := by
    rw [← hx]
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      subst z
      change (algebraMap E F (algebraMap B E m.val)) * x ∈ _
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin _ _ (by simp))
    · apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      have hzx : z = x := hz
      subst z
      have ha : a ∈ IntermediateField.adjoin E {a} := IntermediateField.subset_adjoin _ _ (by simp)
      have he : x = (algebraMap E F (algebraMap B E m.val))⁻¹ * a := by
        change x = _ * (algebraMap B F m.val * x)
        rw [IsScalarTower.algebraMap_apply B E F, ← mul_assoc, inv_mul_cancel₀ hm', one_mul]
      rw [he]
      exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _)) ha
  have ha : IntermediateField.adjoin k ((s : Set F) ∪ {a}) = ⊤ := by
    rw [← IntermediateField.adjoin_adjoin_left, heq, IntermediateField.restrictScalars_top]
  let D := Algebra.adjoin B ({a} : Set F)
  let C := Algebra.adjoin k ((s : Set F) ∪ {a})
  let d : D := ⟨a, Algebra.subset_adjoin (by simp)⟩
  have hDC : D.restrictScalars k = C := (Algebra.adjoin_union_eq_adjoin_adjoin _ _ _).symm
  have hd : IsIntegral B d := (isIntegral_algebraMap_iff (Subtype.val_injective (p := (· ∈ D)))).mp hm
  have hD : Algebra.adjoin B {d} = ⊤ := by
    rw [← (Subalgebra.map_injective (f := D.val) (Subtype.val_injective (p := (· ∈ D)))).eq_iff, Algebra.map_top,
      Subalgebra.range_val, AlgHom.map_adjoin, Set.image_singleton]
    rfl
  let v := hs.1.aevalEquiv
  have hsv : Set.range ((↑) : s → F) = (s : Set F) := Subtype.range_coe_subtype
  let eb : B ≃ₐ[k] MvPolynomial (Fin (Fintype.card s)) k :=
    (v.trans (Subalgebra.equivOfEq _ _ (congrArg (Algebra.adjoin k) hsv))).symm.trans
      (MvPolynomial.renameEquiv k (Fintype.equivFin s))
  letI : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv eb.symm.toRingEquiv
  let q := minpoly B d
  let p := q.map eb.toRingHom
  letI : Algebra k (AdjoinRoot q) := inferInstance
  letI : Algebra k (AdjoinRoot p) := inferInstance
  let eD : AdjoinRoot q ≃ₐ[B] D := (IsAdjoinRoot.mkOfAdjoinEqTop hd hD).adjoinRootAlgEquiv
  let eP : AdjoinRoot q ≃ₐ[k] AdjoinRoot p := AdjoinRoot.mapAlgEquiv eb q p (Associated.refl p)
  letI : IsFractionRing C F := IsFractionRing.of_field C F fun y => by
    obtain ⟨b, hb, c, hc, h⟩ := IntermediateField.mem_adjoin_iff_div.mp
      (show y ∈ IntermediateField.adjoin k ((s : Set F) ∪ {a}) from ha ▸ IntermediateField.mem_top)
    exact ⟨⟨b, hb⟩, ⟨c, hc⟩, h⟩
  refine ⟨_, p, (minpoly.monic hd).map _, ?_, C, ⟨?_⟩, inferInstance⟩
  · exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv eb.toRingEquiv).toMulEquiv).mpr (minpoly.irreducible hd)
  · exact eP.symm.trans ((eD.restrictScalars k).trans (Subalgebra.equivOfEq _ _ hDC))

private noncomputable def localSubalg {k F : Type u} [Field k] [Field F] [Algebra k F]
    (A : Subalgebra k F) [IsFractionRing A F] (a : A) (ha : a ≠ 0) : Subalgebra k F :=
  (Localization.subalgebra F (.powers a)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha)).restrictScalars k

private theorem memLocalSubalg {k F : Type u} [Field k] [Field F] [Algebra k F]
    (A : Subalgebra k F) [IsFractionRing A F] (a : A) (ha : a ≠ 0) (x : F) :
    x ∈ localSubalg A a ha ↔ ∃ (y : A) (n : ℕ), x = (y : F) * ((a : F)⁻¹)^n := by
  change x ∈ Localization.subalgebra F (Submonoid.powers a)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha) ↔ _
  rw [← Localization.subalgebra.ofField_eq]
  change (∃ (y s : A) (_ : s ∈ Submonoid.powers a),
    x = (y : F) * (s : F)⁻¹) ↔ _
  constructor
  · rintro ⟨y, s, ⟨n, rfl⟩, h⟩
    exact ⟨y, n, by simpa [inv_pow] using h⟩
  · rintro ⟨y, n, h⟩
    exact ⟨y, a^n, ⟨n, rfl⟩, by simpa [inv_pow] using h⟩

private noncomputable def localSubalgEquiv {k F : Type u} [Field k] [Field F] [Algebra k F]
    (A : Subalgebra k F) [IsFractionRing A F] (a : A) (ha : a ≠ 0) :
    Localization.Away a ≃ₐ[k] localSubalg A a ha := by
  let T := Localization.subalgebra F (.powers a) (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  change Localization.Away a ≃ₐ[k] T.restrictScalars k
  exact (IsLocalization.algEquiv (.powers a) (Localization.Away a) T).restrictScalars k

private theorem localSubalgContains {k F : Type u} [Field k] [Field F] [Algebra k F]
    (A T : Subalgebra k F) [IsFractionRing A F] [Algebra.FiniteType k T] :
    ∃ (a : A) (ha : a ≠ 0), T ≤ localSubalg A a ha := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := T)
  let d := IsLocalization.commonDenom A⁰ s (fun y : T => (y : F))
  have hd : (d.val : A) ≠ 0 := nonZeroDivisors.ne_zero d.prop
  refine ⟨d.val, hd, ?_⟩
  have hT : Algebra.adjoin k ((fun y : T => (y : F)) '' (s : Set T)) = T := by
    change Algebra.adjoin k (T.val '' (s : Set T)) = T
    rw [← AlgHom.map_adjoin, hs, Algebra.map_top, Subalgebra.range_val]
  rw [← hT, Algebra.adjoin_le_iff]
  rintro _ ⟨y, hy, rfl⟩
  change (y : F) ∈ localSubalg A d.val hd
  rw [memLocalSubalg]
  refine ⟨IsLocalization.integerMultiple A⁰ s (fun y : T => (y : F)) ⟨y, hy⟩, 1, ?_⟩
  have e := IsLocalization.map_integerMultiple A⁰ s (fun y : T => (y : F)) ⟨y, hy⟩
  change (↑(IsLocalization.integerMultiple A⁰ s (fun y : T => (y : F)) ⟨y, hy⟩) : F) =
    (d.val : F) * (y : F) at e
  rw [e, pow_one, mul_comm (d.val : F) (y : F), mul_assoc, mul_inv_cancel₀, mul_one]
  exact fun H => hd (Subtype.ext H)

private theorem commonLocalSubalg {k F : Type u} [Field k] [Field F] [Algebra k F]
    (A C : Subalgebra k F) [IsFractionRing A F] [IsFractionRing C F]
    [Algebra.FiniteType k A] [Algebra.FiniteType k C] :
    ∃ (a : A) (ha : a ≠ 0) (b : C) (hb : b ≠ 0)
      (c : localSubalg A a ha) (_ : c ≠ 0),
      Nonempty (Localization.Away b ≃ₐ[k] Localization.Away c) := by
  obtain ⟨a, ha, h⟩ := localSubalgContains A C
  let A' := localSubalg A a ha
  letI : Algebra.FiniteType A (Localization.Away a) := inferInstance
  letI : Algebra.FiniteType k (Localization.Away a) := Algebra.FiniteType.trans
    (R := k) (S := A) inferInstance inferInstance
  letI : Algebra.FiniteType k A' := Algebra.FiniteType.of_surjective (localSubalgEquiv A a ha).toAlgHom
    (localSubalgEquiv A a ha).surjective
  have hA : A ≤ A' := fun x hx => (memLocalSubalg A a ha x).mpr ⟨⟨x, hx⟩, 0, by simp⟩
  letI : IsFractionRing A' F := IsFractionRing.of_field _ _ fun x => by
    obtain ⟨⟨y, z⟩, e⟩ := IsLocalization.surj A⁰ x
    change x * (z.val : F) = (y : F) at e
    exact ⟨⟨y, hA y.prop⟩, ⟨z.val, hA z.val.prop⟩,
      (eq_div_iff (fun H => (nonZeroDivisors.ne_zero z.prop) (Subtype.ext H))).mpr e⟩
  obtain ⟨b, hb, h'⟩ := localSubalgContains C A'
  let c : A' := ⟨b, h b.prop⟩
  have hc : c ≠ 0 := fun H => hb (Subtype.ext (congrArg (fun z : A' => (z : F)) H))
  have heq : localSubalg C b hb = localSubalg A' c hc := by
    ext x
    simp only [memLocalSubalg, c]
    constructor
    · rintro ⟨y, n, rfl⟩
      exact ⟨⟨y, h y.prop⟩, n, rfl⟩
    · rintro ⟨y, n, rfl⟩
      obtain ⟨z, m, hz⟩ := (memLocalSubalg C b hb y).mp (h' y.prop)
      exact ⟨z, m + n, by rw [hz, pow_add, mul_assoc]⟩
  exact ⟨a, ha, b, hb, c, hc, ⟨(localSubalgEquiv C b hb).trans
    ((Subalgebra.equivOfEq _ _ heq).trans (localSubalgEquiv A' c hc).symm)⟩⟩

private noncomputable def specAlgMap {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) : specOver k B ⟶ specOver k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A)) = Spec.map (CommRingCat.ofHom (algebraMap k B))
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact f.commutes x)

private theorem denseLiftableOpen {k : Type u} [Field k] [Finite k] (X : SchemeOver k)
    (hX : IsVariety X) :
    ∃ (Y : SchemeOver k) (i : Y ⟶ X), IsOpenImmersion i.left ∧ IsVariety Y ∧ IsLiftable Y := by
  classical
  obtain ⟨hI, hS, hQ, hFT⟩ := hX
  let 𝒰 := X.left.affineOpenCover
  obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
  obtain ⟨j, y, hy⟩ := 𝒰.openCover.exists_eq x
  let R := 𝒰.X j
  let g : Spec R ⟶ X.left := 𝒰.openCover.f j
  letI : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (𝒰.openCover.f j))
  letI : Nonempty (Spec R) := ⟨y⟩
  letI : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion g
  letI : IsDomain R := (affine_isIntegral_iff R).mp inferInstance
  let r : k →+* R := (Spec.preimage (g ≫ X.hom)).hom
  letI : Algebra k R := r.toAlgebra
  have hg : Spec.map (CommRingCat.ofHom (algebraMap k R)) = g ≫ X.hom :=
    Spec.map_preimage _
  have hrg : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
    hg.symm ▸ inferInstanceAs (LocallyOfFiniteType (g ≫ X.hom))
  letI : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hrg)
  let F := FractionRing R
  letI : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k R F
  let f : R →ₐ[k] F := IsScalarTower.toAlgHom k R F
  let A := f.range
  let eA : R ≃ₐ[k] A := AlgEquiv.ofInjective f (IsFractionRing.injective R F)
  letI : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective eA.toAlgHom eA.surjective
  letI : IsFractionRing A F := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨x, y, _, hz⟩ := IsFractionRing.div_surjective (A := R) z
    exact ⟨eA x, eA y, hz.symm⟩
  obtain ⟨n, p, hp, hpi, C, ⟨eC⟩, hC⟩ := hypersurfaceFractionModel k F
  letI : Module.Finite (MvPolynomial (Fin n) k) (AdjoinRoot p) := hp.finite_adjoinRoot
  letI : Algebra.FiniteType k (AdjoinRoot p) :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin n) k) inferInstance inferInstance
  letI : Algebra.FiniteType k C := Algebra.FiniteType.of_surjective eC.toAlgHom eC.surjective
  obtain ⟨a, ha, b, hb, c, hc, ⟨e⟩⟩ := commonLocalSubalg A C
  let b' := eC.symm b
  have hb' : b' ≠ 0 := by simpa [b'] using hb
  let eB : Localization.Away b' ≃ₐ[k] Localization.Away b :=
    IsLocalization.algEquivOfAlgEquiv (M := .powers b') (T := .powers b) _ _ eC
      ((Submonoid.map_powers eC _).trans (congrArg _ (eC.apply_symm_apply b)))
  let A' := localSubalg A a ha
  let Y := specOver k (Localization.Away b')
  let i₁ : Y ⟶ specOver k (Localization.Away c) := (specAlgIso (eB.trans e).symm).hom
  let i₂ : specOver k (Localization.Away c) ⟶ specOver k A' :=
    specAlgMap (IsScalarTower.toAlgHom k A' (Localization.Away c))
  let i₃ : specOver k A' ⟶ specOver k (Localization.Away a) :=
    (specAlgIso (localSubalgEquiv A a ha)).hom
  let i₄ : specOver k (Localization.Away a) ⟶ specOver k A :=
    specAlgMap (IsScalarTower.toAlgHom k A (Localization.Away a))
  let i₅ : specOver k A ⟶ specOver k R := (specAlgIso eA).hom
  let i₆ : specOver k R ⟶ X := Over.homMk g hg.symm
  let i : Y ⟶ X := i₁ ≫ i₂ ≫ i₃ ≫ i₄ ≫ i₅ ≫ i₆
  letI : IsOpenImmersion i₁.left := inferInstanceAs
    (IsOpenImmersion ((Over.forget _).map (specAlgIso (eB.trans e).symm).hom))
  letI : IsOpenImmersion i₂.left := inferInstanceAs
    (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away c)))))
  letI : IsOpenImmersion i₃.left := inferInstanceAs
    (IsOpenImmersion ((Over.forget _).map (specAlgIso (localSubalgEquiv A a ha)).hom))
  letI : IsOpenImmersion i₄.left := inferInstanceAs
    (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))))
  letI : IsOpenImmersion i₅.left := inferInstanceAs
    (IsOpenImmersion ((Over.forget _).map (specAlgIso eA).hom))
  letI : IsOpenImmersion i₆.left := inferInstanceAs (IsOpenImmersion g)
  letI : IsOpenImmersion i.left := inferInstanceAs
    (IsOpenImmersion (i₁.left ≫ i₂.left ≫ i₃.left ≫ i₄.left ≫ i₅.left ≫ i₆.left))
  letI : IsDomain (AdjoinRoot p) := AdjoinRoot.isDomain_of_prime (monicPrime hp hpi)
  letI : IsDomain (Localization.Away b') := IsLocalization.Away.isDomain _ hb'
  refine ⟨Y, i, inferInstance, ⟨?_, ?_, ?_, ?_⟩, hypersurfaceLift hp hpi hb'⟩
  · exact inferInstanceAs (IsIntegral (Spec (CommRingCat.of (Localization.Away b'))))
  · rw [← Over.w i]
    infer_instance
  · exact inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away b')))))
  · rw [← Over.w i]
    infer_instance

open TopologicalSpace Topology

private theorem fieldRangePoint {k L : Type u} [Field k] [Field L] [Algebra k L]
    {X : SchemeOver k} (g : RationalPoints (L := L) X) :
    Set.range g.left = {g.left (default : Spec (CommRingCat.of L))} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change PrimeSpectrum L at y
    rw [Subsingleton.elim y (default : Spec (CommRingCat.of L))]
    rfl
  · rintro (rfl : x = g.left (default : Spec (CommRingCat.of L)))
    exact ⟨_, rfl⟩

private theorem finiteAffinePoints {k L : Type u} [Field k] [Field L] [Finite L] [Algebra k L]
    (X : SchemeOver k) [IsAffine X.left] [LocallyOfFiniteType X.hom] :
    Finite (RationalPoints (L := L) X) := by
  let e := X.left.isoSpec
  let h := e.inv ≫ X.hom
  let A := Γ(X.left, ⊤)
  let f : k →+* A := (Spec.preimage h).hom
  letI : Algebra k A := f.toAlgebra
  have hf : Spec.map (CommRingCat.ofHom (algebraMap k A)) = h := Spec.map_preimage h
  have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    hf.symm ▸ inferInstanceAs (LocallyOfFiniteType (e.inv ≫ X.hom))
  letI : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft)
  let psi : RationalPoints (L := L) X → (A →ₐ[k] L) := fun g =>
    { __ := (Spec.preimage (g.left ≫ e.hom)).hom
      commutes' := fun a => by
        have w : (g.left ≫ e.hom) ≫ h =
            Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
          simpa [h, Category.assoc] using Over.w g
        have w' := congrArg Spec.preimage w
        rw [Spec.preimage_comp, ← hf, Spec.preimage_map, Spec.preimage_map] at w'
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom w') a }
  have hinj : Function.Injective psi := by
    intro g g' hg
    apply Over.OverMorphism.ext
    apply (cancel_mono e.hom).mp
    apply Spec.homEquiv.injective
    apply CommRingCat.hom_ext
    exact congrArg AlgHom.toRingHom hg
  apply Finite.of_injective (fun g (a : Algebra.EssFiniteType.finset k A) => psi g a)
  intro g g' hg
  apply hinj
  exact Algebra.EssFiniteType.algHom_ext L (psi g) (psi g') fun a ha => congrFun hg ⟨a, ha⟩

private theorem finitePoints {k L : Type u} [Field k] [Field L] [Finite L] [Algebra k L]
    (X : SchemeOver k) [CompactSpace X.left] [LocallyOfFiniteType X.hom] :
    Finite (RationalPoints (L := L) X) := by
  classical
  let 𝒰 := X.left.affineCover.finiteSubcover
  let Y : 𝒰.I₀ → SchemeOver k := fun j => Over.mk (𝒰.f j ≫ X.hom)
  let i : ∀ j, Y j ⟶ X := fun j => Over.homMk (𝒰.f j)
  letI (j : 𝒰.I₀) : IsAffine (Y j).left :=
    inferInstanceAs (IsAffine (X.left.affineCover.finiteSubcover.X j))
  letI (j : 𝒰.I₀) : LocallyOfFiniteType (Y j).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝒰.f j ≫ X.hom))
  letI (j : 𝒰.I₀) : Finite (RationalPoints (L := L) (Y j)) := finiteAffinePoints (Y j)
  apply Finite.of_surjective (fun (g : Σ j, RationalPoints (L := L) (Y j)) => g.2 ≫ i g.1)
  intro g
  obtain ⟨j, p, hp⟩ := 𝒰.exists_eq (g.left (default : Spec (CommRingCat.of L)))
  have h : Set.range g.left ⊆ Set.range (𝒰.f j) := by
    rw [fieldRangePoint]
    exact Set.singleton_subset_iff.mpr ⟨p, hp⟩
  let l := IsOpenImmersion.lift (𝒰.f j) g.left h
  have hl : l ≫ 𝒰.f j = g.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨j, Over.homMk l ?_⟩, ?_⟩
  · change l ≫ (𝒰.f j ≫ X.hom) = _
    rw [← Category.assoc, hl, Over.w]
  · apply Over.OverMorphism.ext
    exact hl

private def onPoints {k L : Type u} [Field k] [Field L] [Algebra k L]
    (X : SchemeOver k) (S : Set X.left) : Set (RationalPoints (L := L) X) :=
  fun g => g.left (default : Spec (CommRingCat.of L)) ∈ S

private noncomputable def onPointsEquiv {k L : Type u} [Field k] [Field L] [Algebra k L]
    {X Y : SchemeOver k} (i : Y ⟶ X) [Mono i.left]
    (h : ∀ g : RationalPoints (L := L) X, g.left (default : Spec (CommRingCat.of L)) ∈ Set.range i.left →
      ∃ l : Spec (CommRingCat.of L) ⟶ Y.left, l ≫ i.left = g.left) :
    RationalPoints (L := L) Y ≃ onPoints (L := L) X (Set.range i.left) := by
  apply Equiv.ofBijective (fun g => ⟨g ≫ i, ⟨g.left (default : Spec (CommRingCat.of L)), rfl⟩⟩)
  constructor
  · intro a b hab
    apply Over.OverMorphism.ext
    exact (cancel_mono i.left).mp (congrArg (fun g : _ => g.val.left) hab)
  · intro g
    obtain ⟨l, hl⟩ := h g.val g.prop
    refine ⟨Over.homMk l ?_, ?_⟩
    · rw [← Over.w i, ← Category.assoc, hl, Over.w]
    · apply Subtype.ext
      apply Over.OverMorphism.ext
      exact hl

private def ZetaOn {k : Type u} [Field k] [Finite k]
    (X : SchemeOver k) (S : Set X.left) : Prop :=
  ∃ poles zeros : Multiset ℂ,
    (∀ α ∈ poles + zeros, HasWeilWeight (Nat.card k) (topologicalKrullDim X.left) α) ∧
    ∀ (L : Type u) [Field L] [Finite L] [Algebra k L],
      let n := Module.finrank k L
      ((onPoints (L := L) X S).ncard : ℂ) =
        (poles.map (fun α => α ^ n)).sum - (zeros.map (fun α => α ^ n)).sum

private theorem zetaOnRange {k : Type u} [Field k] [Finite k] {X Y : SchemeOver k}
    (i : Y ⟶ X) [Mono i.left] (hI : IsInducing i.left)
    (h : ∀ (L : Type u) [Field L] [Finite L] [Algebra k L]
      (g : RationalPoints (L := L) X), g.left (default : Spec (CommRingCat.of L)) ∈ Set.range i.left →
      ∃ l : Spec (CommRingCat.of L) ⟶ Y.left, l ≫ i.left = g.left)
    (hY : ZetaRH Y) : ZetaOn X (Set.range i.left) := by
  obtain ⟨p, z, hw, he⟩ := hY
  refine ⟨p, z, ?_, ?_⟩
  · intro a ha
    obtain ⟨hi, w, hw', hr⟩ := hw a ha
    refine ⟨hi, w, hw'.trans ?_, hr⟩
    exact mul_le_mul_of_nonneg_left hI.topologicalKrullDim_le (by norm_num)
  · intro L _ _ _
    dsimp
    change (Nat.card (onPoints (L := L) X (Set.range i.left)) : ℂ) = _
    rw [← Nat.card_congr (onPointsEquiv i (h L))]
    exact he L

private theorem zetaOnUnion {k : Type u} [Field k] [Finite k] {X : SchemeOver k}
    [CompactSpace X.left] [LocallyOfFiniteType X.hom] (S T : Set X.left)
    (hs : ZetaOn X S) (ht : ZetaOn X T) (hi : ZetaOn X (S ∩ T)) : ZetaOn X (S ∪ T) := by
  obtain ⟨ps, zs, ws, es⟩ := hs
  obtain ⟨pt, zt, wt, et⟩ := ht
  obtain ⟨pi, zi, wi, ei⟩ := hi
  refine ⟨ps + pt + zi, zs + zt + pi, ?_, ?_⟩
  · intro a h
    simp only [Multiset.mem_add] at h
    exact h.elim
      (fun h => h.elim (fun h => h.elim (fun h => ws a (Multiset.mem_add.mpr (Or.inl h))) (fun h => wt a (Multiset.mem_add.mpr (Or.inl h))))
        (fun h => wi a (Multiset.mem_add.mpr (Or.inr h))))
      (fun h => h.elim (fun h => h.elim (fun h => ws a (Multiset.mem_add.mpr (Or.inr h))) (fun h => wt a (Multiset.mem_add.mpr (Or.inr h))))
        (fun h => wi a (Multiset.mem_add.mpr (Or.inl h))))
  · intro L _ _ _
    letI : Finite (RationalPoints (L := L) X) := finitePoints X
    have e := Set.ncard_union_add_ncard_inter (onPoints (L := L) X S) (onPoints (L := L) X T)
    have e' := congrArg (fun n : ℕ => (n : ℂ)) e
    push_cast at e'
    have eu : onPoints (L := L) X (S ∪ T) =
        onPoints (L := L) X S ∪ onPoints (L := L) X T := rfl
    have en : onPoints (L := L) X (S ∩ T) =
        onPoints (L := L) X S ∩ onPoints (L := L) X T := rfl
    rw [← eu, ← en, es L, et L, ei L] at e'
    dsimp
    simp only [Multiset.map_add, Multiset.sum_add]
    linear_combination e'

private theorem zetaOnPartition {k : Type u} [Field k] [Finite k] {X : SchemeOver k}
    [CompactSpace X.left] [LocallyOfFiniteType X.hom] (S T : Set X.left)
    (hs : ZetaOn X S) (ht : ZetaOn X T) (h : Disjoint S T) : ZetaOn X (S ∪ T) := by
  apply zetaOnUnion S T hs ht
  rw [Set.disjoint_iff_inter_eq_empty.mp h]
  refine ⟨0, 0, by simp, ?_⟩
  intro L _ _ _
  have h0 : onPoints (L := L) X ∅ = ∅ := by ext g; rfl
  simp [h0]

open Scheme.IdealSheafData

private theorem reducedClosed {X : Scheme.{u}} (Z : Closeds X) :
    AlgebraicGeometry.IsReduced (vanishingIdeal Z).subscheme := by
  let I := vanishingIdeal Z
  letI (U : I.subschemeCover.openCover.I₀) : AlgebraicGeometry.IsReduced
      (I.subschemeCover.openCover.X U) := by
    let U' : X.affineOpens := U
    let J := I.ideal U'
    have hJ : J.IsRadical := by
      change ((vanishingIdeal Z).ideal U').IsRadical
      rw [vanishingIdeal_ideal]
      exact PrimeSpectrum.isRadical_vanishingIdeal _
    letI : _root_.IsReduced (Γ(X, U') ⧸ J) := by
      constructor
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨n, hn⟩ := hx
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (hJ ⟨n, hn⟩)
    change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Γ(X, U') ⧸ J)))
    infer_instance
  exact AlgebraicGeometry.IsReduced.of_openCover I.subscheme I.subschemeCover.openCover

private theorem morphismKerRadical {A B : Scheme.{u}} [AlgebraicGeometry.IsReduced A]
    (g : A ⟶ B) [QuasiCompact g] : g.ker.radical = g.ker := by
  apply le_antisymm _ (le_radical _)
  rw [le_def]
  intro U a ha
  rw [radical_ideal, Scheme.Hom.ker_apply] at ha
  rw [Scheme.Hom.ker_apply]
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
  rw [RingHom.mem_ker, map_pow] at hn
  exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨n, hn⟩)

private theorem liftReducedClosed {A B : Scheme.{u}} [AlgebraicGeometry.IsReduced A]
    (g : A ⟶ B) [QuasiCompact g] (Z : Closeds B) (hg : Set.range g ⊆ Z) :
    ∃ l : A ⟶ (vanishingIdeal Z).subscheme, l ≫ (vanishingIdeal Z).subschemeι = g := by
  have hs : g.ker.support ≤ Z := by
    change ((g.ker.support : Closeds B) : Set B) ⊆ Z
    rw [Scheme.Hom.support_ker]
    exact closure_minimal hg Z.isClosed
  have h := vanishingIdeal_antimono hs
  rw [vanishingIdeal_support, morphismKerRadical g] at h
  have h' : (vanishingIdeal Z).subschemeι.ker ≤ g.ker := (ker_subschemeι _).symm ▸ h
  exact ⟨IsClosedImmersion.lift _ g h', IsClosedImmersion.lift_fac _ g h'⟩

private theorem emptyZetaOn {k : Type u} [Field k] [Finite k] (X : SchemeOver k) :
    ZetaOn X ∅ := by
  refine ⟨0, 0, by simp, ?_⟩
  intro L _ _ _
  have h0 : onPoints (L := L) X ∅ = ∅ := by ext g; rfl
  simp [h0]

set_option maxHeartbeats 600000 in
private theorem zetaOnIrreducible {k : Type u} [Field k] [Finite k] (X : SchemeOver k)
    [IsSeparated X.hom] [QuasiCompact X.hom] [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (H : ∀ V : SchemeOver k, IsVariety V → IsLiftable V → ZetaRH V)
    (Z : Closeds X.left) (hirr : IsIrreducible (Z : Set X.left))
    (ih : ∀ W : Closeds X.left, W < Z → ZetaOn X W) : ZetaOn X Z := by
  classical
  let I := vanishingIdeal Z
  let Y : SchemeOver k := Over.mk (I.subschemeι ≫ X.hom)
  let j : Y ⟶ X := Over.homMk I.subschemeι
  have hsupp : (I.support : Set X.left) = Z := coe_support_vanishingIdeal Z
  have hj : Set.range j.left = Z := (range_subschemeι I).trans hsupp
  have hY : IsVariety Y := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
      refine ⟨?_, reducedClosed Z⟩
      change IrreducibleSpace (I.support : Set X.left)
      rw [hsupp]
      exact Subtype.irreducibleSpace hirr
    · exact inferInstanceAs (IsSeparated (I.subschemeι ≫ X.hom))
    · exact inferInstanceAs (QuasiCompact (I.subschemeι ≫ X.hom))
    · exact inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ X.hom))
  obtain ⟨V, v, hv, hV, hlift⟩ := denseLiftableOpen Y hY
  let i : V ⟶ X := v ≫ j
  letI : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  letI : Mono i.left := inferInstanceAs (Mono (v.left ≫ j.left))
  have hirange : Set.range i.left = j.left '' Set.range v.left := by
    change Set.range (v.left ≫ j.left) = _
    rw [show (⇑(v.left ≫ j.left)) = j.left ∘ v.left from funext (Scheme.Hom.comp_apply _ _)]
    exact Set.range_comp _ _
  have hz : ZetaOn X (Set.range i.left) := by
    apply zetaOnRange i
      (j.left.isClosedEmbedding.isInducing.comp v.left.isOpenEmbedding.isInducing)
      _ (H V hV hlift)
    intro L _ _ _ g hg
    let pt : Spec (CommRingCat.of L) := default
    have hgZ : Set.range g.left ⊆ Z := by
      rw [fieldRangePoint, Set.singleton_subset_iff]
      rw [hirange] at hg
      rw [← hj]
      obtain ⟨y, _, hy⟩ := hg
      exact ⟨y, hy⟩
    letI : QuasiCompact g.left :=
      quasiCompact_of_noetherianSpace_source (show Spec (CommRingCat.of L) ⟶ X.left from g.left)
    letI : AlgebraicGeometry.IsReduced (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L)))).left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of L)))
    obtain ⟨l, hl⟩ := liftReducedClosed g.left Z hgZ
    let gy : RationalPoints (L := L) Y := Over.homMk l (by
      change l ≫ (I.subschemeι ≫ X.hom) = _
      rw [← Category.assoc, hl, Over.w])
    have hgy : Set.range l ⊆ Set.range v.left := by
      change Set.range gy.left ⊆ Set.range v.left
      rw [fieldRangePoint, Set.singleton_subset_iff]
      rw [hirange] at hg
      obtain ⟨y, hy, hy'⟩ := hg
      have he : j.left (l pt) = j.left y := by
        rw [hy']
        rw [← Scheme.Hom.comp_apply l j.left]
        exact congrArg (fun f : Spec (CommRingCat.of L) ⟶ X.left => f pt) hl
      exact (j.left.isClosedEmbedding.injective he).symm ▸ hy
    refine ⟨IsOpenImmersion.lift v.left l hgy, ?_⟩
    change _ ≫ (v.left ≫ j.left) = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact hl
  let W : Closeds X.left := ⟨j.left '' (Set.range v.left)ᶜ,
    j.left.isClosedEmbedding.isClosedMap _ v.left.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  have hW : W < Z := by
    apply lt_of_le_not_ge
    · change j.left '' (Set.range v.left)ᶜ ⊆ Z
      rw [← hj]
      exact Set.image_subset_range _ _
    · intro h
      letI : IsIntegral V.left := hV.1
      obtain ⟨x⟩ := (inferInstance : Nonempty V.left)
      have hx : j.left (v.left x) ∈ (Z : Set X.left) := by
        rw [← hj]
        exact Set.mem_range_self _
      obtain ⟨y, hy, hy'⟩ := h hx
      exact hy ⟨x, j.left.isClosedEmbedding.injective hy' |>.symm⟩
  have hdis : Disjoint (Set.range i.left) (W : Set X.left) := by
    rw [hirange]
    exact Set.disjoint_left.mpr fun x ⟨y, hy, hy'⟩ ⟨z, hz', hz''⟩ =>
      hz' ((j.left.isClosedEmbedding.injective (hy'.trans hz''.symm)) ▸ hy)
  have hu : Set.range i.left ∪ (W : Set X.left) = Z := by
    rw [hirange]
    change j.left '' Set.range v.left ∪ j.left '' (Set.range v.left)ᶜ = Z
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ, hj]
  rw [← hu]
  exact zetaOnPartition _ _ hz (ih W hW) hdis

set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_mo_118379.main := by
  intro H k _ _ X hX
  classical
  obtain ⟨hInt, hSep, hQC, hFT⟩ := hX
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  letI : IsNoetherian X.left := ⟨⟩
  have allClosed : ∀ Z : Closeds X.left, ZetaOn X Z := by
    intro Z
    apply (wellFounded_lt (α := Closeds X.left)).induction Z
    clear Z
    intro Z ih
    rcases eq_or_ne Z ⊥ with rfl | hne
    · exact emptyZetaOn X
    by_cases hirr : IsPreirreducible (Z : Set X.left)
    · exact zetaOnIrreducible X (H k) Z ⟨Closeds.coe_nonempty.mpr hne, hirr⟩ ih
    · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hirr
      obtain ⟨S, T, hS, hT, hu, hZS, hZT⟩ := hirr
      lift S to Closeds X.left using hS
      lift T to Closeds X.left using hT
      have h₁ : Z ⊓ S < Z := inf_lt_left.mpr hZS
      have h₂ : Z ⊓ T < Z := inf_lt_left.mpr hZT
      have h₃ : (Z ⊓ S) ⊓ (Z ⊓ T) < Z := lt_of_le_of_lt inf_le_left h₁
      have h : (Z ⊓ S) ⊔ (Z ⊓ T) = Z := by
        rw [← inf_sup_left, inf_eq_left]
        exact hu
      have hu' := congrArg (fun W : Closeds X.left => (W : Set X.left)) h
      change (↑(Z ⊓ S) : Set X.left) ∪ ↑(Z ⊓ T) = ↑Z at hu'
      rw [← hu']
      exact zetaOnUnion (X := X) (↑(Z ⊓ S)) (↑(Z ⊓ T))
        (ih (Z ⊓ S) h₁) (ih (Z ⊓ T) h₂) (ih ((Z ⊓ S) ⊓ (Z ⊓ T)) h₃)
  obtain ⟨p, z, hw, he⟩ := allClosed ⊤
  refine ⟨p, z, hw, ?_⟩
  intro L _ _ _
  have h : onPoints (L := L) X (⊤ : Closeds X.left) = Set.univ := by
    ext g
    rfl
  simpa only [h, Set.ncard_univ] using he L
