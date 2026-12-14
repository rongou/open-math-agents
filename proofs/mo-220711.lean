import OMAStatements.S_mo_220711

/- Crux: In every universe u, set K = ULift ℚ, X = Proj K[X₀,X₁],
Uᵢ = D₊(Xᵢ) in X, and Dᵢ = D(Xᵢ) in the affine plane A = Spec K[X₀,X₁].
There exist an integral locally Noetherian scheme T, a morphism p : T ⟶ X,
a point z : T, a morphism π : T ⟶ A, and for every i : Fin 2 an open
immersion lᵢ : Dᵢ ⟶ T such that X is integral, p is a rank-one vector
bundle, height (genericPoint T) ≤ 2, height z = 1, height (p z) = 1,
and for every i : Fin 2, lᵢ ≫ π = Dᵢ.ι and π(z) ∉ Dᵢ.
The charts of T are affine lines over Uᵢ, with coordinates (t,s) and
(t⁻¹,ts) on the overlap. The point z is the generic point of s = 0.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace WithZero
open OMA.S_mo_220711
open scoped nonZeroDivisors

namespace OMA.Mo220711

noncomputable section

private instance top_nonempty (T : Scheme) [IsIntegral T] : Nonempty (⊤ : T.Opens) :=
  ⟨⟨(⊤ : T), Set.mem_univ _⟩⟩

private lemma ord_of_stalk {T : Scheme} [IsIntegral T] [IsLocallyNoetherian T]
    (x : T) (a : T.presheaf.stalk x) (ha : a ≠ 0) :
    0 ≤ T.ord (algebraMap _ T.functionField a) x := by
  by_cases hx : coheight x = 1
  · haveI := krullDimLE_of_coheight_le hx.le
    have hf : algebraMap _ T.functionField a ≠ 0 :=
      fun h ↦ ha ((IsFractionRing.injective _ T.functionField) (h.trans (map_zero _).symm))
    rw [Scheme.le_ord_iff hx hf]
    exact Ring.ordFrac_ge_one_of_ne_zero ha
  · simp [Scheme.ord_eq_zero_of_coheight_neq_one hx]

private lemma ord_div_of_unit_nonunit {T : Scheme} [IsIntegral T] [IsLocallyNoetherian T]
    {x : T} (hx : coheight x = 1) {a b : T.presheaf.stalk x} (ha : IsUnit a) (hb : b ≠ 0)
    (hbu : ¬ IsUnit b) :
    T.ord (algebraMap _ T.functionField a / algebraMap _ T.functionField b) x < 0 := by
  haveI := krullDimLE_of_coheight_le hx.le
  let A := T.presheaf.stalk x
  let K := T.functionField
  have hm : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have ha' : algebraMap A K a ≠ 0 := (map_ne_zero_iff _ hm).mpr ha.ne_zero
  have hb' : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ hm).mpr hb
  have hord0 : Ring.ord A b ≠ 0 := by
    intro h
    apply hbu
    rw [Ring.ord, Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff,
      Ideal.span_singleton_eq_top] at h
    exact h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (Ring.ord_ne_top (R := A) (a := b) (mem_nonZeroDivisors_iff_ne_zero.mpr hb))
  have hnpos : 0 < n := by
    by_contra! h
    apply hord0
    rw [← hn, Nat.eq_zero_of_le_zero h]
    rfl
  have hlt : (1 : ℤᵐ⁰) < ((Multiplicative.ofAdd (n : ℤ) : Multiplicative ℤ) : ℤᵐ⁰) := by
    change ((Multiplicative.ofAdd (0 : ℤ) : Multiplicative ℤ) : ℤᵐ⁰) < _
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
    exact_mod_cast hnpos
  rw [lt_iff_not_ge, Scheme.le_ord_iff hx (div_ne_zero ha' hb')]
  change ¬ (1 : ℤᵐ⁰) ≤ Ring.ordFrac A (algebraMap A K a / algebraMap A K b)
  rw [map_div₀, Ring.ordFrac_of_isUnit ha, Ring.ordFrac_eq_ord A hb,
    Ring.ordMonoidWithZeroHom_eq_coe A (mem_nonZeroDivisors_iff_ne_zero.mpr hb) hn.symm,
    one_div]
  exact (inv_lt_one_of_one_lt₀ hlt).not_ge

private lemma noSinglePole {T : Scheme} [IsIntegral T] [IsLocallyNoetherian T]
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (s : R →+* Γ(T, ⊤))
    [Algebra R T.functionField] [IsFractionRing R T.functionField]
    (hs : ∀ a, algebraMap R T.functionField a = T.germToFunctionField ⊤ (s a))
    (z : T)
    (h : ∀ d : R, Prime d → ∃ x : T, x ≠ z ∧ coheight x = 1 ∧
      ¬ IsUnit (T.presheaf.germ ⊤ x (by simp) (s d)) ∧
      ∀ a : R, ¬ d ∣ a → IsUnit (T.presheaf.germ ⊤ x (by simp) (s a)))
    (f : T.functionField) (hf : f ≠ 0)
    (hord : ∀ x : T, x ≠ z → 0 ≤ T.ord f x) :
    0 ≤ T.ord f z := by
  let a := IsFractionRing.num R f
  let b : R := IsFractionRing.den R f
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den R f).2
  let germ (x : T) := (T.presheaf.germ ⊤ x (by simp)).hom.comp s
  have hg (x : T) (c : R) : algebraMap R T.functionField c =
      algebraMap (T.presheaf.stalk x) T.functionField (germ x c) := by
    rw [hs]
    exact (Scheme.algebraMap_germ_eq_germToFunctionField T (by simp : x ∈ (⊤ : T.Opens)) (s c)).symm
  have hgne (x : T) (c : R) (hc : c ≠ 0) : germ x c ≠ 0 := by
    intro hzero
    apply hc
    apply IsFractionRing.injective R T.functionField
    rw [hg x c, hzero, map_zero, map_zero]
  have hunit : IsUnit b := by
    by_contra hbu
    obtain ⟨d, hd, hdb⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb
    have hda : ¬ d ∣ a :=
      fun hd' ↦ hd.not_isUnit ((IsFractionRing.num_den_reduced R f) hd' hdb)
    obtain ⟨x, hxz, hx, hxd, hxa⟩ := h d hd.prime
    have hxb : ¬ IsUnit (germ x b) :=
      fun hu ↦ hxd (isUnit_of_dvd_unit (map_dvd (germ x) hdb) hu)
    have hf' : f = algebraMap R T.functionField a / algebraMap R T.functionField b :=
      (IsFractionRing.mk'_num_den' R f).symm
    rw [hf', hg x a, hg x b] at hord
    exact (ord_div_of_unit_nonunit hx (hxa a hda) (hgne x b hb) hxb).not_ge (hord x hxz)
  obtain ⟨c, hc⟩ := IsFractionRing.isInteger_of_isUnit_den hunit
  rw [← hc, hg z c]
  apply ord_of_stalk
  intro hzero
  exact hf (by rw [← hc, hg z c, hzero, map_zero])

private lemma ringOrd_equiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) : Ring.ord A a = Ring.ord B (e a) := by
  have h := Order.coheight_orderIso e.idealComapOrderIso.symm (Ideal.span {a})
  rw [RingEquiv.idealComapOrderIso_symm_apply, Ideal.map_span, Set.image_singleton] at h
  rw [Ring.ord, Ring.ord, Module.length_quotient, Module.length_quotient]
  exact h.symm

private def functionFieldHom {T Z : Scheme} [IsIntegral T] [IsIntegral Z]
    (j : Z ⟶ T) (hj : j (genericPoint Z) = genericPoint T) :
    T.functionField ⟶ Z.functionField :=
  eqToHom (congrArg T.presheaf.stalk hj.symm) ≫ j.stalkMap (genericPoint Z)

private lemma functionFieldHom_on_stalk {T Z : Scheme} [IsIntegral T] [IsIntegral Z]
    (j : Z ⟶ T) (hj : j (genericPoint Z) = genericPoint T) (y : Z)
    (a : T.presheaf.stalk (j y)) :
    functionFieldHom j hj (algebraMap _ T.functionField a) =
      algebraMap _ Z.functionField (j.stalkMap y a) := by
  have hEq {x x' : T} (h : x = x') :
      eqToHom (congrArg T.presheaf.stalk h.symm) =
        T.presheaf.stalkSpecializes (specializes_of_eq h) := by
    subst x'
    simp
  change functionFieldHom j hj
      (T.presheaf.stalkSpecializes (genericPoint_specializes (j y)) a) =
    Z.presheaf.stalkSpecializes (genericPoint_specializes y) (j.stalkMap y a)
  rw [functionFieldHom, hEq, ← CommRingCat.comp_apply, ← Category.assoc,
    TopCat.Presheaf.stalkSpecializes_comp]
  exact j.stalkSpecializes_stalkMap_apply _ _ (genericPoint_specializes y) a
  exact hj

private lemma ord_transport {T Z : Scheme} [IsIntegral T] [IsIntegral Z]
    [IsLocallyNoetherian T] [IsLocallyNoetherian Z]
    (j : Z ⟶ T) [IsIso j] (f : Z.functionField) (hf : f ≠ 0) :
    ∃ g : T.functionField, g ≠ 0 ∧ ∀ y : Z, T.ord g (j y) = Z.ord f y := by
  have hj := genericPoint_eq_of_isOpenImmersion j
  let e := functionFieldHom j hj
  haveI : IsIso e := by unfold e functionFieldHom; infer_instance
  let eF := (asIso e).commRingCatIsoToRingEquiv
  let g := eF.symm f
  have hg : g ≠ 0 := (map_ne_zero_iff _ eF.symm.injective).mpr hf
  refine ⟨g, hg, fun y ↦ ?_⟩
  have hco := coheight_eq_of_isOpenImmersion (x := y) j
  by_cases hy : coheight y = 1
  · have hx := hco.trans hy
    rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hy, Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
    congr 2
    have heq : eF g = f := eF.apply_symm_apply f
    rw [← heq]
    haveI := krullDimLE_of_coheight_le hy.le
    haveI := krullDimLE_of_coheight_le hx.le
    let eS := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
    have hcomp (a : T.presheaf.stalk (j y)) :
        eF (algebraMap _ T.functionField a) = algebraMap _ Z.functionField (eS a) :=
      functionFieldHom_on_stalk j hj y a
    obtain ⟨a, b, hab⟩ := IsLocalization.exists_mk'_eq (T.presheaf.stalk (j y))⁰ g
    have hb : (b : T.presheaf.stalk (j y)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    rw [IsFractionRing.mk'_eq_div] at hab
    have ha : a ≠ 0 := by
      intro h
      exact hg (by simpa [h] using hab.symm)
    have hf' : eF g = algebraMap _ Z.functionField (eS a) /
        algebraMap _ Z.functionField (eS b) := by
      rw [← hab, map_div₀, hcomp, hcomp]
    rw [hf', ← hab]
    change Ring.ordFrac _ (_ / _) = Ring.ordFrac _ (_ / _)
    rw [map_div₀, map_div₀, Ring.ordFrac_eq_ord _ ha, Ring.ordFrac_eq_ord _ hb,
      Ring.ordFrac_eq_ord _ ((map_ne_zero_iff _ eS.injective).mpr ha),
      Ring.ordFrac_eq_ord _ ((map_ne_zero_iff _ eS.injective).mpr hb)]
    have hterm (c : T.presheaf.stalk (j y)) (hc : c ≠ 0) :
        Ring.ordMonoidWithZeroHom _ c = Ring.ordMonoidWithZeroHom _ (eS c) := by
      have hc' := mem_nonZeroDivisors_iff_ne_zero.mpr hc
      have hec := mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff _ eS.injective).mpr hc)
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hc')
      rw [Ring.ordMonoidWithZeroHom_eq_coe _ hc' hn.symm,
        Ring.ordMonoidWithZeroHom_eq_coe _ hec ((ringOrd_equiv eS c).symm.trans hn.symm)]
    rw [hterm a ha, hterm b hb]
  · simp [Scheme.ord_eq_zero_of_coheight_neq_one, hco, hy]

private lemma closed_immersion_surface {T Z : Scheme} [IsIntegral T] [IsIntegral Z]
    (j : Z ⟶ T) [IsClosedImmersion j] (z : Z)
    (hz : height z = 2) (hT : height (⊤ : T) ≤ 2) : IsIso j := by
  have hj : ∀ a b : Z, j a ≤ j b ↔ a ≤ b := by
    intro a b
    simp only [Scheme.le_iff_specializes]
    exact j.isClosedEmbedding.isInducing.specializes_iff
  have hle : height z ≤ height (j z) :=
    Order.height_le_height_apply_of_strictMono j
      (fun a b h ↦ lt_iff_le_not_ge.mpr ⟨(hj a b).mpr h.le, fun hab ↦ h.not_ge ((hj b a).mp hab)⟩) z
  have hgen : j z = (⊤ : T) := by
    by_contra hne
    have hlt : j z < (⊤ : T) := by
      refine lt_iff_le_not_ge.mpr ⟨le_top, fun hback ↦ hne ?_⟩
      exact ((Scheme.le_iff_specializes.mp hback).antisymm
        (Scheme.le_iff_specializes.mp le_top)).eq
    have hh := (Order.height_add_one_le hlt).trans hT
    rw [hz] at hle
    have hbad : (2 : ℕ∞) + 1 ≤ 2 :=
      (add_le_add_left hle 1).trans hh
    norm_num at hbad
  have hsurj : Function.Surjective j := by
    intro x
    have hc : closure ({(⊤ : T)} : Set T) ⊆ Set.range j :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨z, hgen⟩) j.isClosedEmbedding.isClosed_range
    exact hc (((genericPoint_spec T).specializes (Set.mem_univ x)).mem_closure)
  letI : Surjective j := ⟨hsurj⟩
  exact isIso_of_isClosedImmersion_of_surjective j

private lemma principal_surface {T : Scheme} [IsIntegral T] [IsLocallyNoetherian T]
    (hT : height (⊤ : T) ≤ 2) {c : T →₀ ℤ}
    (hc : c ∈ AddSubgroup.closure (PrincipalCycles T 1)) :
    ∃ f : T.functionField, f ≠ 0 ∧ ∀ x : T, c x = T.ord f x := by
  classical
  refine AddSubgroup.closure_induction (p := fun c _ ↦
    ∃ f : T.functionField, f ≠ 0 ∧ ∀ x : T, c x = T.ord f x) ?_ ?_ ?_ ?_ hc
  · intro c hc
    obtain ⟨Z, j, hj, hZ, hN, z, _, hz, f, hf, hfj, _⟩ := hc
    letI := hj
    letI := hZ
    letI := hN
    haveI := closed_immersion_surface j z (by convert hz using 1 <;> norm_num) hT
    obtain ⟨g, hg, hgord⟩ := ord_transport j f hf
    refine ⟨g, hg, fun x ↦ ?_⟩
    obtain ⟨y, rfl⟩ := j.surjective x
    exact (hfj y).trans (hgord y).symm
  · refine ⟨1, one_ne_zero, fun x ↦ ?_⟩
    have h := Scheme.ord_mul (X := T) (x := x) (f := 1) (g := 1) one_ne_zero one_ne_zero
    simp only [one_mul] at h
    simp only [Finsupp.zero_apply]
    omega
  · intro a b _ _ ha hb
    obtain ⟨f, hf, hf'⟩ := ha
    obtain ⟨g, hg, hg'⟩ := hb
    exact ⟨f * g, mul_ne_zero hf hg, fun x ↦ by simp [hf, hg, hf', hg']⟩
  · intro a _ ha
    obtain ⟨f, hf, hf'⟩ := ha
    refine ⟨f⁻¹, inv_ne_zero hf, fun x ↦ ?_⟩
    have h := Scheme.ord_mul (X := T) (x := x) hf (inv_ne_zero hf)
    rw [mul_inv_cancel₀ hf] at h
    have h₁ := Scheme.ord_mul (X := T) (x := x) (f := 1) (g := 1) one_ne_zero one_ne_zero
    simp only [one_mul] at h₁
    simp only [Finsupp.neg_apply, hf']
    omega

private lemma negative_section {X T : Scheme} [IsIntegral X] [IsIntegral T]
    [IsLocallyNoetherian T] (p : T ⟶ X) (z : T)
    (hT : height (⊤ : T) ≤ 2) (hz : height z = 1) (hp : height (p z) = 1)
    (hpole : ∀ f : T.functionField, f ≠ 0 →
      (∀ x : T, x ≠ z → 0 ≤ T.ord f x) → 0 ≤ T.ord f z) :
    ∃ a : T →₀ ℤ, IsCycleOfDim 1 a ∧ (∀ y, 0 ≤ a y) ∧
      ¬ ∃ (b : X →₀ ℤ) (c : T →₀ ℤ),
        IsCycleOfDim 0 b ∧ (∀ x, 0 ≤ b x) ∧ IsFlatPullback p b c ∧
          a - c ∈ AddSubgroup.closure (PrincipalCycles T 1) := by
  classical
  refine ⟨Finsupp.single z 1, ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x = z
    · simpa [h] using hz
    · simp [Finsupp.single_apply, h, Ne.symm h] at hx
  · intro x
    by_cases h : x = z
    · simp [h]
    · simp [Finsupp.single_apply, Ne.symm h]
  · rintro ⟨b, c, hb, hbpos, hpb, hc⟩
    have hzero : b (p z) = 0 := by
      by_contra hne
      have hh := hb (p z) hne
      rw [hp] at hh
      norm_num at hh
    have hcz : c z = 0 := by
      unfold IsFlatPullback at hpb
      specialize hpb z
      split at hpb <;> simp_all
    have hcn : ∀ y, 0 ≤ c y := by
      intro y
      unfold IsFlatPullback at hpb
      specialize hpb y
      split at hpb <;> simp [hpb, hbpos]
    have hn := (AddSubgroup.closure (PrincipalCycles T 1)).neg_mem hc
    rw [neg_sub] at hn
    obtain ⟨f, hf, hford⟩ := principal_surface hT hn
    have hneg : T.ord f z = -1 := by
      rw [← hford z]
      simp [hcz]
    have hpos := hpole f hf (fun x hx ↦ by
      rw [← hford x]
      simpa [Finsupp.single_apply, Ne.symm hx] using hcn x)
    omega

universe u

private abbrev Scalar := ULift.{u} ℚ

private abbrev PlaneRing := MvPolynomial (Fin 2) Scalar.{u}
private abbrev grading := MvPolynomial.homogeneousSubmodule (Fin 2) Scalar.{u}
local instance : GradedAlgebra grading.{u} := MvPolynomial.gradedAlgebra
private abbrev variableX (i : Fin 2) : PlaneRing.{u} := MvPolynomial.X i
private abbrev ProjLine : Scheme := Proj grading.{u}
private abbrev projOpen (i : Fin 2) : ProjLine.{u}.Opens := Proj.basicOpen grading.{u} (variableX.{u} i)
private abbrev chartRing (i : Fin 2) := HomogeneousLocalization.Away grading.{u} (variableX.{u} i)

private lemma varDegree (i : Fin 2) : variableX.{u} i ∈ grading.{u} 1 :=
  MvPolynomial.isHomogeneous_X Scalar.{u} i

private lemma projVariablesAdjoin :
    Algebra.adjoin (grading.{u} 0) (Set.range variableX.{u}) = ⊤ := by
  apply top_unique
  intro a ha
  clear ha
  induction a using MvPolynomial.induction_on with
  | C c =>
    exact (Algebra.adjoin (grading.{u} 0) (Set.range variableX.{u})).algebraMap_mem
      ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin 2) c⟩
  | add _ _ ha hb => exact add_mem ha hb
  | mul_X _ i ha => exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)

private lemma projOpenCover : ⨆ i, projOpen.{u} i = ⊤ :=
  Proj.iSup_basicOpen_eq_top' grading.{u} variableX.{u} (fun i ↦ ⟨1, varDegree.{u} i⟩) projVariablesAdjoin.{u}

private def projectiveChart (i : Fin 2) : (projOpen.{u} i).toScheme ≅ Spec (.of (chartRing.{u} i)) :=
  Proj.basicOpenIsoSpec grading.{u} (variableX.{u} i) (varDegree.{u} i) (by decide)

private abbrev projectiveMap : ProjLine.{u} ⟶ Spec (.of Scalar.{u}) :=
  Proj.toSpecZero grading.{u} ≫ Spec.map (CommRingCat.ofHom (algebraMap Scalar.{u} (grading.{u} 0)))

private lemma projectiveMap_projective : IsProjectiveOver projectiveMap.{u} := by
  exact ⟨1, 𝟙 _, inferInstance, by simp [projectiveMap]⟩

private def ratio (i j : Fin 2) : chartRing.{u} i :=
  HomogeneousLocalization.Away.mk grading.{u} (varDegree.{u} i) 1 (variableX.{u} j) (varDegree.{u} j)

private lemma ratio_self (i : Fin 2) : ratio.{u} i i = 1 := by
  apply HomogeneousLocalization.val_injective
  simp [ratio, Localization.mk_eq_mk', IsLocalization.mk'_self]

private def chartEvalNumerator (i : Fin 2) : PlaneRing.{u} →+* Polynomial Scalar.{u} :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j ↦ if j = i then 1 else Polynomial.X)

private def chartEval (i : Fin 2) : chartRing.{u} i →+* Polynomial Scalar.{u} :=
  (Localization.awayLift (chartEvalNumerator.{u} i) (variableX.{u} i)
    (by simp [chartEvalNumerator])).comp (algebraMap _ _)

private lemma chartEval_mk (i : Fin 2) (n : ℕ) (a : PlaneRing.{u}) (ha : a ∈ grading.{u} (n • 1)) :
    chartEval.{u} i (HomogeneousLocalization.Away.mk grading.{u} (varDegree.{u} i) n a ha) =
      chartEvalNumerator.{u} i a := by
  simp only [chartEval, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  rw [Localization.awayLift_mk (v := 1) (hv := by simp [chartEvalNumerator])]
  simp

private def chartParam (i j : Fin 2) : Polynomial Scalar.{u} →+* chartRing.{u} i :=
  Polynomial.eval₂RingHom
    ((HomogeneousLocalization.fromZeroRingHom grading.{u} _).comp (algebraMap Scalar.{u} (grading.{u} 0)))
    (ratio.{u} i j)

private abbrev chartC (i : Fin 2) : Scalar.{u} →+* chartRing.{u} i :=
  (HomogeneousLocalization.fromZeroRingHom grading.{u} _).comp (algebraMap Scalar.{u} (grading.{u} 0))

private lemma chartEvalParam (i j : Fin 2) (h : j ≠ i) :
    (chartEval.{u} i).comp (chartParam.{u} i j) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro c
    change chartEval.{u} i (chartParam.{u} i j (Polynomial.C c)) = Polynomial.C c
    simp only [chartParam, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact (chartEval_mk.{u} i 0 _ (by exact MvPolynomial.isHomogeneous_C (Fin 2) c)).trans
      (by simp [chartEvalNumerator])
  · simp [chartParam, ratio, chartEval_mk, chartEvalNumerator, h]

private lemma chartNumerator_monomial (i j : Fin 2) (h : j ≠ i) (e : Fin 2 → ℕ) :
    (∏ k, variableX.{u} k ^ e k) = variableX.{u} i ^ e i * variableX.{u} j ^ e j := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.prod_univ_two, mul_comm]

private lemma chartExponents (i j : Fin 2) (h : j ≠ i) (e : Fin 2 → ℕ) :
    ∑ k, e k = e i + e j := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two, add_comm]

private lemma chart_monomial (i j : Fin 2) (h : j ≠ i) (e : Fin 2 → ℕ) (n : ℕ)
    (hn : ∑ k, e k = n) (he : (∏ k, variableX.{u} k ^ e k) ∈ grading.{u} (n • 1)) :
    HomogeneousLocalization.Away.mk grading.{u} (varDegree.{u} i) n (∏ k, variableX.{u} k ^ e k) he =
      ratio.{u} i j ^ e j := by
  have hn' := (chartExponents i j h e).symm.trans hn
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_pow, ratio,
    Localization.mk_pow, pow_one, SubmonoidClass.coe_pow]
  apply Localization.mk_eq_mk_iff.mpr
  rw [Localization.r_iff_exists]
  use 1
  simp [chartNumerator_monomial i j h, ← hn', pow_add, mul_comm, mul_left_comm, mul_assoc]

private lemma chartConstants_surj : Function.Surjective (algebraMap Scalar.{u} (grading.{u} 0)) := by
  intro a
  have ha : (a : PlaneRing.{u}) ∈ MvPolynomial.homogeneousSubmodule (Fin 2) Scalar.{u} 0 := a.2
  rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at ha
  obtain ⟨c, hc⟩ := ha
  exact ⟨c, Subtype.ext hc⟩

private lemma chartParam_surj (i j : Fin 2) (h : j ≠ i) :
    Function.Surjective (chartParam.{u} i j) := by
  let f : Polynomial (grading.{u} 0) →ₐ[grading.{u} 0] chartRing.{u} i := Polynomial.aeval (ratio.{u} i j)
  have hf : f.range = ⊤ := by
    rw [← top_le_iff, ← HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top
      (varDegree.{u} i) (Fin 2) variableX.{u} projVariablesAdjoin.{u} (fun _ ↦ 1) varDegree.{u},
      Algebra.adjoin_le_iff]
    rintro _ ⟨n, e, hn, _, rfl⟩
    refine ⟨Polynomial.X ^ e j, ?_⟩
    change f (Polynomial.X ^ e j) = _
    rw [map_pow]
    change (Polynomial.aeval (ratio.{u} i j)) Polynomial.X ^ e j = _
    rw [Polynomial.aeval_X]
    exact (chart_monomial.{u} i j h e n (by simpa using hn) _).symm
  have heq : f.toRingHom.comp (Polynomial.mapRingHom (algebraMap Scalar.{u} (grading.{u} 0))) =
      chartParam.{u} i j := by
    apply Polynomial.ringHom_ext
    · intro c
      change f (Polynomial.map (algebraMap Scalar.{u} (grading.{u} 0)) (Polynomial.C c)) =
        Polynomial.eval₂ (chartC.{u} i) (ratio.{u} i j) (Polynomial.C c)
      rw [Polynomial.map_C, Polynomial.eval₂_C]
      change Polynomial.aeval (ratio.{u} i j) (Polynomial.C _) = _
      rw [Polynomial.aeval_C]
      rfl
    · change f (Polynomial.map (algebraMap Scalar.{u} (grading.{u} 0)) Polynomial.X) =
        Polynomial.eval₂ (chartC.{u} i) (ratio.{u} i j) Polynomial.X
      rw [Polynomial.map_X, Polynomial.eval₂_X]
      exact Polynomial.aeval_X _
  have hsur : Function.Surjective f := fun x => (show x ∈ f.range from hf.symm ▸ trivial)
  rw [← heq]
  exact hsur.comp (Polynomial.map_surjective _ chartConstants_surj.{u})

private def chartRingIso (i j : Fin 2) (h : j ≠ i) : Polynomial Scalar.{u} ≃+* chartRing.{u} i := by
  have hl : Function.LeftInverse (chartEval.{u} i) (chartParam.{u} i j) :=
    fun x ↦ RingHom.congr_fun (chartEvalParam.{u} i j h) x
  exact RingEquiv.ofBijective (chartParam.{u} i j) ⟨hl.injective, chartParam_surj.{u} i j h⟩

private abbrev projectiveOverlap := projOpen.{u} 0 ⊓ projOpen.{u} 1

private abbrev overlapPolynomial := variableX.{u} 0 * variableX.{u} 1

private abbrev overlapRing := HomogeneousLocalization.Away grading.{u} overlapPolynomial.{u}

private def overlapSections : CommRingCat.of overlapRing.{u} ⟶
    Γ(projectiveOverlap.{u}.toScheme, ⊤) :=
  let V := Proj.basicOpen grading.{u} overlapPolynomial.{u}
  let e : projectiveOverlap.{u}.toScheme ≅ V.toScheme :=
    ProjLine.{u}.isoOfEq (Proj.basicOpen_mul grading.{u} (f := variableX.{u} 0)
      (g := variableX.{u} 1)).symm
  Proj.awayToSection grading.{u} overlapPolynomial.{u} ≫ V.topIso.inv ≫ e.hom.appTop

private def overlapUnit : Γ(projectiveOverlap.{u}.toScheme, ⊤)ˣ := by
  let t := HomogeneousLocalization.Away.isLocalizationElem (varDegree.{u} 0) (varDegree.{u} 1)
  letI : Algebra (chartRing.{u} 0) overlapRing.{u} :=
    (HomogeneousLocalization.awayMap grading.{u} (varDegree.{u} 1) rfl).toAlgebra
  letI : IsLocalization.Away t overlapRing.{u} :=
    HomogeneousLocalization.Away.isLocalization_mul
      (varDegree.{u} 0) (varDegree.{u} 1) rfl (by decide)
  exact ((IsLocalization.Away.algebraMap_isUnit (S := overlapRing.{u}) t).map
    overlapSections.{u}.hom).unit



section TwoOpens

variable {X : Scheme.{u}} (U V : X.Opens)

private abbrev spanOpen : WalkingSpan → X.Opens
  | WalkingSpan.zero => U ⊓ V
  | WalkingSpan.left => U
  | WalkingSpan.right => V

private def spanLE : {i j : WalkingSpan} → (i ⟶ j) → spanOpen U V i ≤ spanOpen U V j
  | _, _, WalkingSpan.Hom.id _ => le_rfl
  | _, _, WalkingSpan.Hom.fst => inf_le_left
  | _, _, WalkingSpan.Hom.snd => inf_le_right

private abbrev spanCover (hUV : U ⊔ V = ⊤) : X.OpenCover where
  I₀ := WalkingSpan
  X i := (spanOpen U V i).toScheme
  f i := (spanOpen U V i).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    have hx : x ∈ U ⊔ V := hUV.symm ▸ show x ∈ (⊤ : X.Opens) from trivial
    rcases TopologicalSpace.Opens.mem_sup.mp hx with h | h
    · exact ⟨WalkingSpan.left, ⟨x, h⟩, rfl⟩
    · exact ⟨WalkingSpan.right, ⟨x, h⟩, rfl⟩

private instance spanCoverCat (hUV : U ⊔ V = ⊤) : Category (spanCover U V hUV).I₀ :=
  inferInstanceAs (Category WalkingSpan)

private instance spanCoverThin (hUV : U ⊔ V = ⊤) : Quiver.IsThin (spanCover U V hUV).I₀ :=
  inferInstanceAs (Quiver.IsThin WalkingSpan)

private lemma spanInter (i j : WalkingSpan) :
    ∃ (k : WalkingSpan) (ki : k ⟶ i) (kj : k ⟶ j),
      spanOpen U V k = spanOpen U V i ⊓ spanOpen U V j := by
  rcases i with (_ | _ | _) <;> rcases j with (_ | _ | _)
  all_goals first
    | refine ⟨_, 𝟙 _, 𝟙 _, ?_⟩; simp [spanOpen]
    | refine ⟨WalkingSpan.zero, 𝟙 _, WalkingSpan.Hom.fst, ?_⟩
      simp [spanOpen, inf_assoc, inf_left_comm, inf_comm]
    | refine ⟨WalkingSpan.zero, 𝟙 _, WalkingSpan.Hom.snd, ?_⟩
      simp [spanOpen, inf_assoc, inf_left_comm, inf_comm]
    | refine ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, 𝟙 _, ?_⟩
      simp [spanOpen, inf_assoc, inf_left_comm, inf_comm]
    | refine ⟨WalkingSpan.zero, WalkingSpan.Hom.snd, 𝟙 _, ?_⟩
      simp [spanOpen, inf_assoc, inf_left_comm, inf_comm]
    | exact ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, rfl⟩
    | exact ⟨WalkingSpan.zero, WalkingSpan.Hom.snd, WalkingSpan.Hom.fst, inf_comm ..⟩

private instance spanCoverDirected (hUV : U ⊔ V = ⊤) :
    (spanCover U V hUV).LocallyDirected where
  trans h := X.homOfLE (spanLE U V h)
  trans_id i := by
    change X.homOfLE (_ : spanOpen U V i ≤ spanOpen U V i) = 𝟙 _
    simp
  trans_comp f g := (X.homOfLE_homOfLE (spanLE U V f) (spanLE U V g)).symm
  w f := X.homOfLE_ι (spanLE U V f)
  directed {i j} x := by
    obtain ⟨k, ki, kj, hk⟩ := spanInter U V i j
    let a := pullback.fst ((spanCover U V hUV).f i) ((spanCover U V hUV).f j) x
    let b := pullback.snd ((spanCover U V hUV).f i) ((spanCover U V hUV).f j) x
    have hab : a.1 = b.1 := by
      have h := congrArg (fun f : _ ⟶ X ↦ f x)
        (pullback.condition (f := (spanCover U V hUV).f i))
      simp only [Scheme.Hom.comp_apply] at h
      exact h
    let c : (spanOpen U V k).toScheme := ⟨a.1, by rw [hk]; exact ⟨a.2, hab ▸ b.2⟩⟩
    let L := pullback.lift (X.homOfLE (spanLE U V ki)) (X.homOfLE (spanLE U V kj))
      ((X.homOfLE_ι (spanLE U V ki)).trans (X.homOfLE_ι (spanLE U V kj)).symm)
    refine ⟨k, ki, kj, c, show L c = x from ?_⟩
    apply (pullback.fst ((spanCover U V hUV).f i) ((spanCover U V hUV).f j)).injective
    change (L ≫ pullback.fst _ _) c = _
    unfold L
    rw [pullback.lift_fst]
    exact Subtype.ext (Scheme.homOfLE_apply (spanLE U V ki) c)
  property_trans f := show IsOpenImmersion (X.homOfLE (spanLE U V f)) from inferInstance

private abbrev FiberIndex := ULift.{u} (Fin 1)
private abbrev fiberVar : FiberIndex := ⟨0⟩
private abbrev projA (S : Scheme.{u}) : AffineSpace FiberIndex.{u} S ⟶ S := AffineSpace FiberIndex.{u} S ↘ S

private def fiberScaling (S : Scheme.{u}) (a : Γ(S, ⊤)ˣ) :
    AffineSpace FiberIndex.{u} S ≅ AffineSpace FiberIndex.{u} S where
  hom := AffineSpace.homOfVector (projA S)
    (fun i ↦ (projA S).appTop (a : Γ(S, ⊤)) * AffineSpace.coord S i)
  inv := AffineSpace.homOfVector (projA S)
    (fun i ↦ (projA S).appTop (↑(a⁻¹) : Γ(S, ⊤)) * AffineSpace.coord S i)
  hom_inv_id := by
    apply AffineSpace.hom_ext
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
        map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        AffineSpace.homOfVector_over, AffineSpace.homOfVector_appTop_coord]
      simp [← mul_assoc, ← map_mul]
  inv_hom_id := by
    apply AffineSpace.hom_ext
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
        map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        AffineSpace.homOfVector_over, AffineSpace.homOfVector_appTop_coord]
      simp [← mul_assoc, ← map_mul]

private abbrev leftInc : (U ⊓ V).toScheme ⟶ U.toScheme := X.homOfLE inf_le_left
private abbrev rightInc : (U ⊓ V).toScheme ⟶ V.toScheme := X.homOfLE inf_le_right

private abbrev leftGlue := AffineSpace.map FiberIndex.{u} (leftInc U V)
private abbrev rightGlue (a : Γ((U ⊓ V).toScheme, ⊤)ˣ) :=
  (fiberScaling _ a).hom ≫ AffineSpace.map FiberIndex.{u} (rightInc U V)

private def lineGluing (hUV : U ⊔ V = ⊤) (a : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    (spanCover U V hUV).RelativeGluingData where
  functor := span (leftGlue U V) (rightGlue U V a)
  natTrans := spanHomMk (projA _) (projA _) (projA _)
    (AffineSpace.map_over _) (by
      change rightGlue U V a ≫ projA V.toScheme = projA (U ⊓ V).toScheme ≫ rightInc U V
      simp [rightGlue, fiberScaling])
  equifibered := by
    intro i j f
    change WalkingSpan at i j
    change WalkingSpan.Hom i j at f
    cases f with
    | id i =>
      change IsPullback ((span (leftGlue U V) (rightGlue U V a)).map (𝟙 i)) _ _
        ((spanCover U V hUV).functorOfLocallyDirected.map (𝟙 i))
      have ht : IsIso ((span (leftGlue U V) (rightGlue U V a)).map (𝟙 i)) :=
        Functor.map_isIso _ _
      have hb : IsIso ((spanCover U V hUV).functorOfLocallyDirected.map (𝟙 i)) :=
        Functor.map_isIso _ _
      exact IsPullback.of_horiz_isIso ⟨by simp only [CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id]⟩
    | init t =>
      cases t
      · exact AffineSpace.isPullback_map (leftInc U V)
      · change IsPullback (rightGlue U V a) (projA (U ⊓ V).toScheme) (projA V.toScheme) (rightInc U V)
        refine (AffineSpace.isPullback_map (rightInc U V)).of_iso
          (fiberScaling _ a).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
        · simp [rightGlue]
        · simp [fiberScaling]

variable {U V} (hUV : U ⊔ V = ⊤) (a : Γ((U ⊓ V).toScheme, ⊤)ˣ)

private abbrev lineData := lineGluing U V hUV a
private abbrev lineSpace := (lineData hUV a).glued
private abbrev lineProj := (lineData hUV a).toBase

private instance lineInclusionOpen (i : (spanCover U V hUV).I₀) :
    IsOpenImmersion (colimit.ι (lineData hUV a).functor i) :=
  (lineData hUV a).cover.map_prop i

private def lineTriv (i : WalkingSpan) :
    (lineProj hUV a ⁻¹ᵁ spanOpen U V i).toScheme ≅ (lineData hUV a).functor.obj i :=
  (lineSpace hUV a).isoOfEq (by
    simpa [lineProj, spanCover, Scheme.Opens.opensRange_ι] using
      (lineData hUV a).toBase_preimage_eq_opensRange_ι i) ≪≫
    (colimit.ι (lineData hUV a).functor i).isoOpensRange.symm

private lemma lineTriv_ι (i : WalkingSpan) :
    (lineTriv hUV a i).hom ≫ colimit.ι (lineData hUV a).functor i =
      (lineProj hUV a ⁻¹ᵁ spanOpen U V i).ι := by
  simp [lineTriv, Scheme.Hom.isoOpensRange_inv_comp]

private lemma lineTriv_over (i : WalkingSpan) :
    (lineTriv hUV a i).hom ≫ (lineData hUV a).natTrans.app i =
      morphismRestrict (lineProj hUV a) (spanOpen U V i) := by
  apply (cancel_mono ((spanCover U V hUV).f i)).mp
  calc
    _ = (lineTriv hUV a i).hom ≫ ((lineData hUV a).natTrans.app i ≫
        (spanCover U V hUV).f i) := Category.assoc _ _ _
    _ = (lineTriv hUV a i).hom ≫ (colimit.ι (lineData hUV a).functor i ≫ lineProj hUV a) :=
      congrArg ((lineTriv hUV a i).hom ≫ ·) ((lineData hUV a).ι_toBase i).symm
    _ = (lineProj hUV a ⁻¹ᵁ spanOpen U V i).ι ≫ lineProj hUV a :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ lineProj hUV a) (lineTriv_ι hUV a i))
    _ = _ := (morphismRestrict_ι (lineProj hUV a) (spanOpen U V i)).symm

private lemma lineTriv_trans {i j : WalkingSpan} (f : i ⟶ j) :
    (lineTriv hUV a i).hom ≫ (lineData hUV a).functor.map f =
      (lineSpace hUV a).homOfLE (show lineProj hUV a ⁻¹ᵁ spanOpen U V i ≤
        lineProj hUV a ⁻¹ᵁ spanOpen U V j from fun _ hx ↦ spanLE U V f hx) ≫
        (lineTriv hUV a j).hom := by
  rw [← cancel_mono (colimit.ι (lineData hUV a).functor j)]
  calc
    _ = (lineTriv hUV a i).hom ≫ colimit.ι (lineData hUV a).functor i := by
      rw [Category.assoc, colimit.w]
    _ = (lineProj hUV a ⁻¹ᵁ spanOpen U V i).ι := lineTriv_ι hUV a i
    _ = _ := by
      rw [Category.assoc, lineTriv_ι, Scheme.homOfLE_ι]

private lemma lineTriv_left_coord (i : FiberIndex.{u}) :
    ((lineTriv hUV a WalkingSpan.zero).hom ≫ leftGlue U V).appTop (AffineSpace.coord U.toScheme i) =
      (lineTriv hUV a WalkingSpan.zero).hom.appTop (AffineSpace.coord (U ⊓ V).toScheme i) := by
  change (lineTriv hUV a WalkingSpan.zero).hom.appTop
    ((AffineSpace.map FiberIndex.{u} (leftInc U V)).appTop (AffineSpace.coord U.toScheme i)) = _
  rw [AffineSpace.map_appTop_coord]

private lemma lineTriv_right_coord (i : FiberIndex.{u}) :
    ((lineTriv hUV a WalkingSpan.zero).hom ≫ rightGlue U V a).appTop (AffineSpace.coord V.toScheme i) =
      (morphismRestrict (lineProj hUV a) (U ⊓ V)).appTop (a : Γ((U ⊓ V).toScheme, ⊤)) *
        (lineTriv hUV a WalkingSpan.zero).hom.appTop (AffineSpace.coord (U ⊓ V).toScheme i) := by
  change (lineTriv hUV a WalkingSpan.zero).hom.appTop
    ((fiberScaling _ a).hom.appTop
      ((AffineSpace.map FiberIndex.{u} (rightInc U V)).appTop (AffineSpace.coord V.toScheme i))) = _
  rw [AffineSpace.map_appTop_coord]
  change (lineTriv hUV a WalkingSpan.zero).hom.appTop
    ((AffineSpace.homOfVector _ _).appTop (AffineSpace.coord _ i)) = _
  have hcoord := AffineSpace.homOfVector_appTop_coord (projA (U ⊓ V).toScheme)
    (fun j ↦ (projA (U ⊓ V).toScheme).appTop (a : Γ((U ⊓ V).toScheme, ⊤)) *
      AffineSpace.coord (U ⊓ V).toScheme j) i
  refine (congrArg (fun z ↦ (lineTriv hUV a WalkingSpan.zero).hom.appTop z) hcoord).trans ?_
  refine (map_mul (lineTriv hUV a WalkingSpan.zero).hom.appTop.hom _ _).trans ?_
  change (((lineTriv hUV a WalkingSpan.zero).hom ≫ projA (U ⊓ V).toScheme).appTop
    (a : Γ((U ⊓ V).toScheme, ⊤))) * _ = _
  exact congrArg (fun f : (lineProj hUV a ⁻¹ᵁ (U ⊓ V)).toScheme ⟶ (U ⊓ V).toScheme ↦
    f.appTop (a : Γ((U ⊓ V).toScheme, ⊤)) * _) (lineTriv_over hUV a WalkingSpan.zero)

private lemma line_transition (i : FiberIndex.{u}) :
    ((lineSpace hUV a).homOfLE
        (show lineProj hUV a ⁻¹ᵁ (U ⊓ V) ≤ lineProj hUV a ⁻¹ᵁ V from fun _ hx ↦ hx.2) ≫
        (lineTriv hUV a WalkingSpan.right).hom).appTop (AffineSpace.coord V.toScheme i) =
      (morphismRestrict (lineProj hUV a) (U ⊓ V)).appTop (a : Γ((U ⊓ V).toScheme, ⊤)) *
        ((lineSpace hUV a).homOfLE
          (show lineProj hUV a ⁻¹ᵁ (U ⊓ V) ≤ lineProj hUV a ⁻¹ᵁ U from fun _ hx ↦ hx.1) ≫
          (lineTriv hUV a WalkingSpan.left).hom).appTop (AffineSpace.coord U.toScheme i) := by
  rw [← lineTriv_trans hUV a WalkingSpan.Hom.snd, ← lineTriv_trans hUV a WalkingSpan.Hom.fst]
  exact (lineTriv_right_coord hUV a i).trans (congrArg (_ * ·) (lineTriv_left_coord hUV a i).symm)

private lemma line_transition_rev (i : FiberIndex.{u}) :
    ((lineSpace hUV a).homOfLE
        (show lineProj hUV a ⁻¹ᵁ (V ⊓ U) ≤ lineProj hUV a ⁻¹ᵁ U from fun _ hx ↦ hx.2) ≫
        (lineTriv hUV a WalkingSpan.left).hom).appTop (AffineSpace.coord U.toScheme i) =
      (morphismRestrict (lineProj hUV a) (V ⊓ U)).appTop
        ((X.homOfLE (show V ⊓ U ≤ U ⊓ V from (inf_comm V U).le)).appTop
          (↑(a⁻¹) : Γ((U ⊓ V).toScheme, ⊤))) *
        ((lineSpace hUV a).homOfLE
          (show lineProj hUV a ⁻¹ᵁ (V ⊓ U) ≤ lineProj hUV a ⁻¹ᵁ V from fun _ hx ↦ hx.1) ≫
          (lineTriv hUV a WalkingSpan.right).hom).appTop (AffineSpace.coord V.toScheme i) := by
  let p := lineProj hUV a
  let T := lineSpace hUV a
  let e : (p ⁻¹ᵁ (V ⊓ U)).toScheme ⟶ (p ⁻¹ᵁ (U ⊓ V)).toScheme :=
    T.homOfLE (fun _ hx ↦ ⟨hx.2, hx.1⟩)
  let f : (V ⊓ U).toScheme ⟶ (U ⊓ V).toScheme :=
    X.homOfLE (show V ⊓ U ≤ U ⊓ V from (inf_comm V U).le)
  have hf : morphismRestrict p (V ⊓ U) ≫ f = e ≫ morphismRestrict p (U ⊓ V) := by
    rw [← cancel_mono (U ⊓ V).ι]
    rw [Category.assoc, show f ≫ (U ⊓ V).ι = (V ⊓ U).ι from X.homOfLE_ι _,
      morphismRestrict_ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      show e ≫ (p ⁻¹ᵁ (U ⊓ V)).ι = (p ⁻¹ᵁ (V ⊓ U)).ι from T.homOfLE_ι _]
  have h₁ : T.homOfLE (show p ⁻¹ᵁ (V ⊓ U) ≤ p ⁻¹ᵁ U from fun _ hx ↦ hx.2) =
      e ≫ T.homOfLE (show p ⁻¹ᵁ (U ⊓ V) ≤ p ⁻¹ᵁ U from fun _ hx ↦ hx.1) := by
    exact (T.homOfLE_homOfLE _ _).symm
  have h₂ : T.homOfLE (show p ⁻¹ᵁ (V ⊓ U) ≤ p ⁻¹ᵁ V from fun _ hx ↦ hx.1) =
      e ≫ T.homOfLE (show p ⁻¹ᵁ (U ⊓ V) ≤ p ⁻¹ᵁ V from fun _ hx ↦ hx.2) := by
    exact (T.homOfLE_homOfLE _ _).symm
  change _ = (morphismRestrict p (V ⊓ U)).appTop (f.appTop _) * _
  rw [h₁, h₂, Category.assoc, Category.assoc]
  change e.appTop ((_ ≫ (lineTriv hUV a WalkingSpan.left).hom).appTop _) =
    ((morphismRestrict p (V ⊓ U) ≫ f).appTop ↑(a⁻¹)) *
      e.appTop ((_ ≫ (lineTriv hUV a WalkingSpan.right).hom).appTop _)
  rw [line_transition hUV a i, hf]
  change e.appTop _ = e.appTop ((morphismRestrict p (U ⊓ V)).appTop
    (↑(a⁻¹) : Γ((U ⊓ V).toScheme, ⊤))) * e.appTop (_ * _)
  rw [← map_mul, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

private lemma line_bundle : IsVectorBundle (lineProj hUV a) 1 := by
  classical
  let W : ULift.{u} Bool → X.Opens
    | ⟨false⟩ => U
    | ⟨true⟩ => V
  have hW : (⨆ i, W i) = ⊤ := by
    apply top_unique
    rw [← hUV, sup_le_iff]
    exact ⟨le_iSup W ⟨false⟩, le_iSup W ⟨true⟩⟩
  let e : (i : ULift.{u} Bool) →
      (lineProj hUV a ⁻¹ᵁ W i).toScheme ≅ AffineSpace FiberIndex.{u} (W i).toScheme
    | ⟨false⟩ => lineTriv hUV a WalkingSpan.left
    | ⟨true⟩ => lineTriv hUV a WalkingSpan.right
  have idx (i : ULift.{u} Bool) : i = ⟨false⟩ ∨ i = ⟨true⟩ := by
    rcases i with ⟨_ | _⟩ <;> simp
  refine ⟨ULift.{u} Bool, W, hW, e, ?_, ?_⟩
  · intro i
    rcases idx i with rfl | rfl
    · exact lineTriv_over hUV a WalkingSpan.left
    · exact lineTriv_over hUV a WalkingSpan.right
  · intro i j
    rcases idx i with rfl | rfl <;> rcases idx j with rfl | rfl
    · refine ⟨fun _ _ ↦ 1, ?_⟩
      intro i
      obtain rfl : i = default := Subsingleton.elim _ _
      simp only [Finset.univ_unique, Finset.sum_singleton, map_one, one_mul]
      rfl
    · refine ⟨fun _ _ ↦ (a : Γ((U ⊓ V).toScheme, ⊤)), ?_⟩
      intro i
      obtain rfl : i = default := Subsingleton.elim _ _
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact line_transition hUV a default
    · refine ⟨fun _ _ ↦ (X.homOfLE (show V ⊓ U ≤ U ⊓ V from (inf_comm V U).le)).appTop
        (↑(a⁻¹) : Γ((U ⊓ V).toScheme, ⊤)), ?_⟩
      intro i
      obtain rfl : i = default := Subsingleton.elim _ _
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact line_transition_rev hUV a default
    · refine ⟨fun _ _ ↦ 1, ?_⟩
      intro i
      obtain rfl : i = default := Subsingleton.elim _ _
      simp only [Finset.univ_unique, Finset.sum_singleton, map_one, one_mul]
      rfl

end TwoOpens

private abbrev affinePlane : Scheme := Spec (.of PlaneRing.{u})
private abbrev planeOpen (i : Fin 2) : affinePlane.{u}.Opens := PrimeSpectrum.basicOpen (variableX.{u} i)

private lemma planeOpen_generic (i : Fin 2) :
    genericPoint affinePlane.{u} ∈ planeOpen.{u} i := by
  rw [genericPoint_eq_bot_of_affine]
  exact MvPolynomial.X_ne_zero i

private lemma planeOpen_prime (d : PlaneRing.{u}) (hd : Prime d) :
    ∃ i, (⟨Ideal.span {d}, Ideal.isPrime_span_singleton_of_prime hd⟩ : affinePlane.{u}) ∈ planeOpen.{u} i := by
  by_contra! h
  have hdiv (i : Fin 2) : d ∣ variableX.{u} i := Ideal.mem_span_singleton.mp (not_not.mp (h i))
  have ha := ((MvPolynomial.X_prime (R := Scalar.{u}) (i := (0 : Fin 2))).irreducible.dvd_iff.mp (hdiv 0)).resolve_left
    hd.not_unit
  have hh := ha.dvd.trans (hdiv 1)
  simpa [variableX, MvPolynomial.X_dvd_X] using hh

private lemma plane_no_pole {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T]
    (π : T ⟶ affinePlane.{u}) (z : T)
    (l : ∀ i, (planeOpen.{u} i).toScheme ⟶ T) [∀ i, IsOpenImmersion (l i)]
    (hl : ∀ i, l i ≫ π = (planeOpen.{u} i).ι)
    (hz : ∀ i, π z ∉ planeOpen.{u} i)
    (f : T.functionField) (hf : f ≠ 0) (hord : ∀ x : T, x ≠ z → 0 ≤ T.ord f x) :
    0 ≤ T.ord f z := by
  let W := planeOpen.{u} 0
  haveI : Nonempty W := ⟨⟨genericPoint affinePlane.{u}, planeOpen_generic.{u} 0⟩⟩
  haveI : IsIntegral W.toScheme := inferInstance
  have hη : π (genericPoint T) = genericPoint affinePlane.{u} := by
    rw [← genericPoint_eq_of_isOpenImmersion (l 0), ← Scheme.Hom.comp_apply, hl,
      genericPoint_eq_of_isOpenImmersion W.ι]
  have hσ : IsIso (π.stalkMap (genericPoint T)) := by
    rw [← genericPoint_eq_of_isOpenImmersion (l 0)]
    letI : IsOpenImmersion (l 0 ≫ π) := (hl 0).symm ▸ inferInstanceAs (IsOpenImmersion W.ι)
    letI : IsIso (π.stalkMap (l 0 (genericPoint W.toScheme)) ≫
        (l 0).stalkMap (genericPoint W.toScheme)) := by
      rw [← Scheme.Hom.stalkMap_comp]
      exact (IsOpenImmersion.iff_isIso_stalkMap.mp (show IsOpenImmersion (l 0 ≫ π) from
        (hl 0).symm ▸ inferInstanceAs (IsOpenImmersion W.ι))).2 _
    exact IsIso.of_isIso_comp_right (π.stalkMap (l 0 (genericPoint W.toScheme)))
      ((l 0).stalkMap (genericPoint W.toScheme))
  let ff := functionFieldHom π hη
  haveI : IsIso ff := by unfold ff functionFieldHom; infer_instance
  let e := (asIso ff).commRingCatIsoToRingEquiv
  letI : Algebra PlaneRing.{u} affinePlane.{u}.functionField :=
    (StructureSheaf.toStalk PlaneRing.{u} (genericPoint affinePlane.{u})).hom.toAlgebra
  letI : IsFractionRing PlaneRing.{u} affinePlane.{u}.functionField :=
    functionField_isFractionRing_of_affine (.of PlaneRing.{u})
  letI : Algebra PlaneRing.{u} T.functionField :=
    (e.toRingHom.comp (algebraMap PlaneRing.{u} affinePlane.{u}.functionField)).toAlgebra
  let e' : affinePlane.{u}.functionField ≃ₐ[PlaneRing.{u}] T.functionField :=
    { e with commutes' := fun _ ↦ rfl }
  letI : IsFractionRing PlaneRing.{u} T.functionField :=
    IsFractionRing.of_algEquiv e'
  let s : PlaneRing.{u} →+* Γ(T, ⊤) :=
    (π.appTop.hom.comp (Scheme.ΓSpecIso (.of PlaneRing.{u})).inv.hom)
  have hs (x : T) (r : PlaneRing.{u}) :
      T.presheaf.germ ⊤ x (by simp) (s r) =
        π.stalkMap x (StructureSheaf.toStalk PlaneRing.{u} (π x) r) := by
    exact (π.germ_stalkMap_apply ⊤ x (by simp) ((Scheme.ΓSpecIso (.of PlaneRing.{u})).inv r)).symm
  apply noSinglePole s ?_ z ?_ f hf hord
  · intro r
    rw [← T.algebraMap_germ_eq_germToFunctionField (by simp : genericPoint T ∈ (⊤ : T.Opens)),
      hs]
    change functionFieldHom π hη (StructureSheaf.toStalk PlaneRing.{u} (genericPoint affinePlane.{u}) r) = _
    rw [← functionFieldHom_on_stalk π hη (genericPoint T) (StructureSheaf.toStalk PlaneRing.{u} _ r)]
    congr 1
    symm
    change (affinePlane.{u}.presheaf.germ ⊤ (π (genericPoint T)) (by simp) ≫
      affinePlane.{u}.presheaf.stalkSpecializes (genericPoint_specializes _))
        ((Scheme.ΓSpecIso (.of PlaneRing.{u})).inv r) =
        (affinePlane.{u}.presheaf.germ ⊤ (genericPoint affinePlane.{u}) trivial)
          ((Scheme.ΓSpecIso (.of PlaneRing.{u})).inv r)
    rw [TopCat.Presheaf.germ_stalkSpecializes]
  · intro d hd
    let y : affinePlane.{u} := ⟨Ideal.span {d}, Ideal.isPrime_span_singleton_of_prime hd⟩
    obtain ⟨i, hi⟩ := planeOpen_prime.{u} d hd
    let y' : (planeOpen.{u} i).toScheme := ⟨y, hi⟩
    let x := l i y'
    have hπ : π x = y := by
      change π (l i y') = y
      rw [← Scheme.Hom.comp_apply, hl]
      rfl
    have hne : x ≠ z := fun h ↦ hz i (by rw [← h, hπ]; exact hi)
    have hco : coheight x = 1 := by
      rw [coheight_eq_of_isOpenImmersion (l i), ← coheight_eq_of_isOpenImmersion (planeOpen.{u} i).ι,
        ← idealHeight_eq_coheight]
      exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_ne_zero.mpr hd.ne_zero) hd.not_unit
    let px : PrimeSpectrum PlaneRing.{u} := π x
    letI : px.asIdeal.IsPrime := px.isPrime
    letI : Algebra PlaneRing.{u} (affinePlane.{u}.presheaf.stalk (π x)) :=
      StructureSheaf.stalkAlgebra PlaneRing.{u} px
    letI : IsLocalization.AtPrime (affinePlane.{u}.presheaf.stalk (π x)) px.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk PlaneRing.{u} px
    have unit_iff (r : PlaneRing.{u}) :
        IsUnit (StructureSheaf.toStalk PlaneRing.{u} (π x) r) ↔ r ∉ (π x).asIdeal :=
      IsLocalization.AtPrime.isUnit_to_map_iff (affinePlane.{u}.presheaf.stalk (π x)) px.asIdeal r
    refine ⟨x, hne, hco, ?_, ?_⟩
    · rw [hs]
      intro hu
      have hd' : d ∈ (π x).asIdeal := by
        rw [hπ]
        exact Ideal.subset_span (Set.mem_singleton d)
      exact (unit_iff d).mp (IsUnit.of_map (π.stalkMap x).hom _ hu) hd'
    · intro r hr
      rw [hs]
      apply IsUnit.map
      apply (unit_iff r).mpr
      rw [hπ]
      exact fun hm ↦ hr (Ideal.mem_span_singleton.mp hm)


private def readSection {R : CommRingCat.{u}} {S : Scheme.{u}} (f : S ⟶ Spec R) (r : R) :
    Γ(S, ⊤) := f.appTop ((Scheme.ΓSpecIso R).inv r)

private lemma readSection_comp {R : CommRingCat.{u}} {S Z : Scheme.{u}}
    (g : Z ⟶ S) (f : S ⟶ Spec R) (r : R) :
    readSection (g ≫ f) r = g.appTop (readSection f r) := rfl

private lemma readSection_SpecMap {R A : CommRingCat.{u}} {S : Scheme.{u}}
    (f : S ⟶ Spec A) (g : R ⟶ A) (r : R) :
    readSection (f ≫ Spec.map g) r = readSection f (g r) := by
  have hg := congrArg (fun h : R ⟶ Γ(Spec A, ⊤) ↦ h r) (Scheme.ΓSpecIso_inv_naturality g)
  exact congrArg (fun x ↦ f.appTop x) hg.symm

private def ratioSection (i j : Fin 2) : Γ((projOpen.{u} i).toScheme, ⊤) :=
  readSection (projectiveChart.{u} i).hom (ratio.{u} i j)

private lemma ratioSection_self (i : Fin 2) : ratioSection.{u} i i = 1 := by
  simp [ratioSection, ratio_self, readSection]

private def overlapChart :
    projectiveOverlap.{u}.toScheme ≅ Spec (.of overlapRing.{u}) :=
  ProjLine.{u}.isoOfEq (Proj.basicOpen_mul grading.{u} (f := variableX.{u} 0)
    (g := variableX.{u} 1)).symm ≪≫
      Proj.basicOpenIsoSpec grading.{u} overlapPolynomial.{u}
        (SetLike.mul_mem_graded (varDegree.{u} 0) (varDegree.{u} 1)) (by decide)

private def leftRatioMap : chartRing.{u} 0 →+* overlapRing.{u} :=
  HomogeneousLocalization.awayMap grading.{u} (varDegree.{u} 1) rfl

private def rightRatioMap : chartRing.{u} 1 →+* overlapRing.{u} :=
  HomogeneousLocalization.awayMap grading.{u} (varDegree.{u} 0) (mul_comm ..)

private lemma overlapChart_left :
    overlapChart.{u}.hom ≫ Spec.map (CommRingCat.ofHom leftRatioMap.{u}) =
      leftInc (projOpen.{u} 0) (projOpen.{u} 1) ≫ (projectiveChart.{u} 0).hom := by
  change (_ ≫ Proj.basicOpenToSpec grading.{u} overlapPolynomial.{u}) ≫ _ =
    _ ≫ Proj.basicOpenToSpec grading.{u} (variableX.{u} 0)
  unfold leftRatioMap
  rw [Category.assoc, Proj.basicOpenToSpec_SpecMap_awayMap grading.{u} (varDegree.{u} 1)
    (show overlapPolynomial.{u} = variableX.{u} 0 * variableX.{u} 1 from rfl),
    ← Category.assoc]
  congr 1
  exact ProjLine.{u}.homOfLE_homOfLE
    (Proj.basicOpen_mul grading.{u} (f := variableX.{u} 0) (g := variableX.{u} 1)).symm.le _

private lemma overlapChart_right :
    overlapChart.{u}.hom ≫ Spec.map (CommRingCat.ofHom rightRatioMap.{u}) =
      rightInc (projOpen.{u} 0) (projOpen.{u} 1) ≫ (projectiveChart.{u} 1).hom := by
  change (_ ≫ Proj.basicOpenToSpec grading.{u} overlapPolynomial.{u}) ≫ _ =
    _ ≫ Proj.basicOpenToSpec grading.{u} (variableX.{u} 1)
  unfold rightRatioMap
  rw [Category.assoc, Proj.basicOpenToSpec_SpecMap_awayMap grading.{u} (varDegree.{u} 0)
      (show overlapPolynomial.{u} = variableX.{u} 1 * variableX.{u} 0 from mul_comm ..),
    ← Category.assoc]
  congr 1
  exact ProjLine.{u}.homOfLE_homOfLE
    (Proj.basicOpen_mul grading.{u} (f := variableX.{u} 0) (g := variableX.{u} 1)).symm.le _

private lemma overlap_ratios :
    leftRatioMap.{u} (ratio.{u} 0 1) * rightRatioMap.{u} (ratio.{u} 1 0) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
  change (HomogeneousLocalization.awayMap grading.{u} (varDegree.{u} 1) rfl
      (HomogeneousLocalization.Away.mk grading.{u} (varDegree.{u} 0) 1
        (variableX.{u} 1) (varDegree.{u} 1))).val *
    (HomogeneousLocalization.awayMap grading.{u} (varDegree.{u} 0)
      (mul_comm (variableX.{u} 0) (variableX.{u} 1))
      (HomogeneousLocalization.Away.mk grading.{u} (varDegree.{u} 1) 1
        (variableX.{u} 0) (varDegree.{u} 0))).val = 1
  unfold HomogeneousLocalization.Away.mk
  rw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk]
  simp only [pow_one, Localization.mk_mul]
  let d : Submonoid.powers overlapPolynomial.{u} := ⟨overlapPolynomial.{u}, Submonoid.mem_powers _⟩
  change Localization.mk _ (d * d) = 1
  have hm : (variableX.{u} 1 * variableX.{u} 1 * (variableX.{u} 0 * variableX.{u} 0)) =
      ((d * d : Submonoid.powers overlapPolynomial.{u}) : PlaneRing.{u}) := by
    change _ = (variableX.{u} 0 * variableX.{u} 1) * (variableX.{u} 0 * variableX.{u} 1)
    ac_rfl
  rw [hm, Localization.mk_eq_mk']
  exact IsLocalization.mk'_self _ (d * d).property

private def transitionUnit : Γ(projectiveOverlap.{u}.toScheme, ⊤)ˣ where
  val := (leftInc (projOpen.{u} 0) (projOpen.{u} 1)).appTop (ratioSection.{u} 0 1)
  inv := (rightInc (projOpen.{u} 0) (projOpen.{u} 1)).appTop (ratioSection.{u} 1 0)
  val_inv := by
    change readSection (leftInc _ _ ≫ (projectiveChart.{u} 0).hom) _ *
      readSection (rightInc _ _ ≫ (projectiveChart.{u} 1).hom) _ = 1
    rw [← overlapChart_left, ← overlapChart_right, readSection_SpecMap, readSection_SpecMap]
    change (overlapChart.{u}.hom.appTop.hom.comp (Scheme.ΓSpecIso _).inv.hom)
      (leftRatioMap.{u} (ratio.{u} 0 1)) *
      (overlapChart.{u}.hom.appTop.hom.comp (Scheme.ΓSpecIso _).inv.hom)
        (rightRatioMap.{u} (ratio.{u} 1 0)) = 1
    rw [← map_mul, overlap_ratios, map_one]
  inv_val := by
    rw [mul_comm]
    change readSection (leftInc _ _ ≫ (projectiveChart.{u} 0).hom) _ *
      readSection (rightInc _ _ ≫ (projectiveChart.{u} 1).hom) _ = 1
    rw [← overlapChart_left, ← overlapChart_right, readSection_SpecMap, readSection_SpecMap]
    change (overlapChart.{u}.hom.appTop.hom.comp (Scheme.ΓSpecIso _).inv.hom)
      (leftRatioMap.{u} (ratio.{u} 0 1)) *
      (overlapChart.{u}.hom.appTop.hom.comp (Scheme.ΓSpecIso _).inv.hom)
        (rightRatioMap.{u} (ratio.{u} 1 0)) = 1
    rw [← map_mul, overlap_ratios, map_one]

private lemma projOpenSup : projOpen.{u} 0 ⊔ projOpen.{u} 1 = ⊤ := by
  rw [← projOpenCover.{u}]
  exact le_antisymm (sup_le (le_iSup _ 0) (le_iSup _ 1))
    (iSup_le fun i ↦ by fin_cases i; exacts [le_sup_left, le_sup_right])

private abbrev tautLineData := lineData projOpenSup.{u} transitionUnit.{u}
private abbrev tautLine := lineSpace projOpenSup.{u} transitionUnit.{u}
private abbrev tautProj := lineProj projOpenSup.{u} transitionUnit.{u}
private abbrev tautInc (i : WalkingSpan) : tautLineData.{u}.functor.obj i ⟶ tautLine.{u} :=
  colimit.ι tautLineData.{u}.functor i
private abbrev tautNode : Fin 2 → WalkingSpan := fun i ↦ if i = 0 then WalkingSpan.left else WalkingSpan.right

private def toPlane {S : Scheme.{u}} (f : S ⟶ Spec (.of Scalar.{u}))
    (v : Fin 2 → Γ(S, ⊤)) : S ⟶ affinePlane.{u} :=
  S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of Scalar.{u})).inv.hom) v))

private lemma toPlane_comp {S Z : Scheme.{u}} (g : Z ⟶ S)
    (f : S ⟶ Spec (.of Scalar.{u})) (v : Fin 2 → Γ(S, ⊤)) :
    g ≫ toPlane f v = toPlane (g ≫ f) (fun j ↦ g.appTop (v j)) := by
  unfold toPlane
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change g.appTop (MvPolynomial.eval₂Hom _ v (MvPolynomial.C c)) =
      MvPolynomial.eval₂Hom _ (fun j ↦ g.appTop (v j)) (MvPolynomial.C c)
    simp only [MvPolynomial.eval₂Hom_C]
    rfl
  · intro j
    change g.appTop (MvPolynomial.eval₂Hom
        (f.appTop.hom.comp (Scheme.ΓSpecIso (.of Scalar.{u})).inv.hom) v (MvPolynomial.X j)) =
      MvPolynomial.eval₂Hom ((g ≫ f).appTop.hom.comp (Scheme.ΓSpecIso (.of Scalar.{u})).inv.hom)
        (fun j ↦ g.appTop (v j)) (MvPolynomial.X j)
    exact (congrArg (fun w : Γ(S, ⊤) ↦ g.appTop w)
      (MvPolynomial.eval₂Hom_X' (f.appTop.hom.comp (Scheme.ΓSpecIso (.of Scalar.{u})).inv.hom) v j)).trans
      (MvPolynomial.eval₂Hom_X' ((g ≫ f).appTop.hom.comp (Scheme.ΓSpecIso (.of Scalar.{u})).inv.hom)
        (fun j ↦ g.appTop (v j)) j).symm

private def affineBlowdown (i : Fin 2) : AffineSpace FiberIndex.{u} (projOpen.{u} i).toScheme ⟶
    affinePlane.{u} :=
  toPlane (projA _ ≫ (projOpen.{u} i).ι ≫ projectiveMap.{u})
    (fun j ↦ (projA _).appTop (ratioSection.{u} i j) * AffineSpace.coord _ fiberVar)

private lemma blowdown_gluing :
    leftGlue (projOpen.{u} 0) (projOpen.{u} 1) ≫ affineBlowdown.{u} 0 =
    rightGlue (projOpen.{u} 0) (projOpen.{u} 1) transitionUnit.{u} ≫ affineBlowdown.{u} 1 := by
  unfold affineBlowdown
  rw [toPlane_comp, toPlane_comp]
  have h₁ : leftGlue (projOpen.{u} 0) (projOpen.{u} 1) ≫
      projA (projOpen.{u} 0).toScheme ≫ (projOpen.{u} 0).ι ≫ projectiveMap.{u} =
        projA projectiveOverlap.{u}.toScheme ≫ projectiveOverlap.{u}.ι ≫ projectiveMap.{u} := by
    simp [← Category.assoc, AffineSpace.map_over, Category.assoc]
  have h₂ : rightGlue (projOpen.{u} 0) (projOpen.{u} 1) transitionUnit.{u} ≫
      projA (projOpen.{u} 1).toScheme ≫ (projOpen.{u} 1).ι ≫ projectiveMap.{u} =
        projA projectiveOverlap.{u}.toScheme ≫ projectiveOverlap.{u}.ι ≫ projectiveMap.{u} := by
    unfold rightGlue
    simp [← Category.assoc, AffineSpace.map_over, Category.assoc, fiberScaling]
  rw [h₁, h₂]
  congr 1
  funext j
  have hleft : leftGlue (projOpen.{u} 0) (projOpen.{u} 1) ≫ projA (projOpen.{u} 0).toScheme =
      projA projectiveOverlap.{u}.toScheme ≫ leftInc (projOpen.{u} 0) (projOpen.{u} 1) :=
    AffineSpace.map_over _
  have hright : rightGlue (projOpen.{u} 0) (projOpen.{u} 1) transitionUnit.{u} ≫
      projA (projOpen.{u} 1).toScheme =
      projA projectiveOverlap.{u}.toScheme ≫ rightInc (projOpen.{u} 0) (projOpen.{u} 1) := by
    simp [rightGlue, fiberScaling]
  rw [map_mul, map_mul]
  change ((leftGlue _ _ ≫ projA _).appTop (ratioSection.{u} 0 j)) *
      (AffineSpace.map FiberIndex.{u} (leftInc _ _)).appTop (AffineSpace.coord _ fiberVar) =
    ((rightGlue _ _ transitionUnit.{u} ≫ projA _).appTop (ratioSection.{u} 1 j)) *
      (fiberScaling projectiveOverlap.{u}.toScheme transitionUnit.{u}).hom.appTop
        ((AffineSpace.map FiberIndex.{u} (rightInc _ _)).appTop (AffineSpace.coord _ fiberVar))
  rw [hleft, hright, AffineSpace.map_appTop_coord, AffineSpace.map_appTop_coord]
  have hcoord := AffineSpace.homOfVector_appTop_coord (projA projectiveOverlap.{u}.toScheme)
    (fun j ↦ (projA _).appTop (transitionUnit.{u} : Γ(projectiveOverlap.{u}.toScheme, ⊤)) *
      AffineSpace.coord projectiveOverlap.{u}.toScheme j) fiberVar
  change _ = _ * (AffineSpace.homOfVector _ _).appTop _
  simp only [hcoord]
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hj with rfl | rfl
  · rw [ratioSection_self, map_one, one_mul]
    change _ = (projA projectiveOverlap.{u}.toScheme).appTop
      (↑(transitionUnit.{u}⁻¹) : Γ(projectiveOverlap.{u}.toScheme, ⊤)) * (_ * _)
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · rw [ratioSection_self, map_one, one_mul]
    rfl

private def tautBlowdown : tautLine.{u} ⟶ affinePlane.{u} :=
  colimit.desc _ (Cocone.mk _ {
    app := fun
      | WalkingSpan.zero => leftGlue (projOpen.{u} 0) (projOpen.{u} 1) ≫ affineBlowdown.{u} 0
      | WalkingSpan.left => affineBlowdown.{u} 0
      | WalkingSpan.right => affineBlowdown.{u} 1
    naturality := by
      intro i j f
      change WalkingSpan at i j
      change WalkingSpan.Hom i j at f
      cases f with
      | id i => simp
      | init t =>
        cases t
        · exact (Category.comp_id _).symm
        · exact ((Category.comp_id _).trans blowdown_gluing.{u}).symm })

private lemma tautInc_blowdown (i : Fin 2) :
    tautInc.{u} (tautNode i) ≫ tautBlowdown.{u} =
      (show tautLineData.{u}.functor.obj (tautNode i) ⟶ affinePlane.{u} from
        (show AffineSpace FiberIndex.{u} (projOpen.{u} i).toScheme =
          tautLineData.{u}.functor.obj (tautNode i) by fin_cases i <;> rfl) ▸ affineBlowdown.{u} i) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · exact colimit.ι_desc _ WalkingSpan.left
  · exact colimit.ι_desc _ WalkingSpan.right


set_option maxHeartbeats 1600000 in
private def otherIndex (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private lemma otherIndex_ne (i : Fin 2) : otherIndex i ≠ i := by
  fin_cases i <;> decide

private lemma index_cases (i j : Fin 2) : j = i ∨ j = otherIndex i := by
  fin_cases i <;> fin_cases j <;> decide

private abbrev fiberRing (i : Fin 2) := MvPolynomial FiberIndex.{u} (chartRing.{u} i)
private abbrev fiberX (i : Fin 2) : fiberRing.{u} i := MvPolynomial.X fiberVar

private def chartSubst (i : Fin 2) : PlaneRing.{u} →+* fiberRing.{u} i :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (chartC.{u} i))
    (fun j ↦ MvPolynomial.C (ratio.{u} i j) * fiberX.{u} i)

set_option maxHeartbeats 1600000 in
private lemma chartSubst_X (i j : Fin 2) :
    chartSubst.{u} i (variableX.{u} j) = MvPolynomial.C (ratio.{u} i j) * fiberX.{u} i :=
  MvPolynomial.eval₂Hom_X' (MvPolynomial.C.comp (chartC.{u} i))
    (fun j : Fin 2 ↦ MvPolynomial.C (ratio.{u} i j) * fiberX.{u} i) j

private lemma chartSubst_X_self (i : Fin 2) :
    chartSubst.{u} i (variableX.{u} i) = fiberX.{u} i := by
  rw [chartSubst_X, ratio_self, map_one, one_mul]

private abbrev planeLoc (i : Fin 2) := Localization.Away (variableX.{u} i)
private abbrev fiberLoc (i : Fin 2) := Localization.Away (fiberX.{u} i)

private def planeLocUnit (i : Fin 2) : (planeLoc.{u} i)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := planeLoc.{u} i) (variableX.{u} i)).unit

private def chartLiftBase (i : Fin 2) : chartRing.{u} i →+* planeLoc.{u} i :=
  (Polynomial.eval₂RingHom ((algebraMap PlaneRing.{u} (planeLoc.{u} i)).comp MvPolynomial.C)
    (algebraMap PlaneRing.{u} (planeLoc.{u} i) (variableX.{u} (otherIndex i)) *
      ↑(planeLocUnit.{u} i)⁻¹)).comp
      (chartRingIso.{u} i (otherIndex i) (otherIndex_ne i)).symm.toRingHom

private lemma chartLiftBase_C (i : Fin 2) (c : Scalar.{u}) :
    chartLiftBase.{u} i (chartC.{u} i c) =
      algebraMap PlaneRing.{u} (planeLoc.{u} i) (MvPolynomial.C c) := by
  let e := chartRingIso.{u} i (otherIndex i) (otherIndex_ne i)
  have hc : e (Polynomial.C c) = chartC.{u} i c := Polynomial.eval₂_C ..
  rw [← hc]
  change Polynomial.eval₂RingHom _ _ (e.symm (e (Polynomial.C c))) = _
  rw [e.symm_apply_apply]
  exact Polynomial.eval₂_C ..

private lemma chartLiftBase_ratio (i : Fin 2) :
    chartLiftBase.{u} i (ratio.{u} i (otherIndex i)) =
      algebraMap PlaneRing.{u} (planeLoc.{u} i) (variableX.{u} (otherIndex i)) *
        ↑(planeLocUnit.{u} i)⁻¹ := by
  let e := chartRingIso.{u} i (otherIndex i) (otherIndex_ne i)
  have hx : e Polynomial.X = ratio.{u} i (otherIndex i) := Polynomial.eval₂_X ..
  rw [← hx]
  change Polynomial.eval₂RingHom _ _ (e.symm (e Polynomial.X)) = _
  rw [e.symm_apply_apply]
  exact Polynomial.eval₂_X ..

private def chartLift (i : Fin 2) : fiberRing.{u} i →+* planeLoc.{u} i :=
  MvPolynomial.eval₂Hom (chartLiftBase.{u} i) (fun _ ↦ ↑(planeLocUnit.{u} i))

private lemma chartLift_C (i : Fin 2) (c : chartRing.{u} i) :
    chartLift.{u} i (MvPolynomial.C c) = chartLiftBase.{u} i c :=
  MvPolynomial.eval₂Hom_C _ _ _

private lemma chartLift_X (i : Fin 2) (j : FiberIndex.{u}) :
    chartLift.{u} i (MvPolynomial.X j) = ↑(planeLocUnit.{u} i) :=
  MvPolynomial.eval₂Hom_X' (chartLiftBase.{u} i)
    (fun _ : FiberIndex.{u} ↦ (↑(planeLocUnit.{u} i) : planeLoc.{u} i)) j

private lemma chartLift_subst (i : Fin 2) :
    (chartLift.{u} i).comp (chartSubst.{u} i) = algebraMap PlaneRing.{u} (planeLoc.{u} i) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change chartLift.{u} i (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c)) = _
    rw [MvPolynomial.eval₂Hom_C]
    exact (chartLift_C.{u} i _).trans (chartLiftBase_C.{u} i c)
  · intro j
    change chartLift.{u} i (chartSubst.{u} i (variableX.{u} j)) = _
    rw [chartSubst_X, map_mul, chartLift_C, chartLift_X]
    rcases index_cases i j with rfl | rfl
    · rw [ratio_self, map_one, one_mul]
      exact IsUnit.unit_spec _
    · rw [chartLiftBase_ratio, mul_assoc, Units.inv_mul, mul_one]

private abbrev fiberLocAlg (i : Fin 2) := algebraMap (fiberRing.{u} i) (fiberLoc.{u} i)
private abbrev planeLocAlg (i : Fin 2) := algebraMap PlaneRing.{u} (planeLoc.{u} i)

private def chartLocFwd (i : Fin 2) : planeLoc.{u} i →+* fiberLoc.{u} i :=
  IsLocalization.Away.lift (variableX.{u} i)
    (g := (fiberLocAlg.{u} i).comp (chartSubst.{u} i))
    (by
      change IsUnit (fiberLocAlg.{u} i (chartSubst.{u} i (variableX.{u} i)))
      rw [chartSubst_X_self]
      exact IsLocalization.Away.algebraMap_isUnit (fiberX.{u} i))

private lemma chartLocFwd_algebraMap (i : Fin 2) (a : PlaneRing.{u}) :
    chartLocFwd.{u} i (planeLocAlg.{u} i a) = fiberLocAlg.{u} i (chartSubst.{u} i a) :=
  IsLocalization.Away.lift_eq _ _ _

private def chartLocBwd (i : Fin 2) : fiberLoc.{u} i →+* planeLoc.{u} i :=
  IsLocalization.Away.lift (fiberX.{u} i) (g := chartLift.{u} i)
    (by rw [chartLift_X]; exact Units.isUnit _)

private lemma chartLocBwd_algebraMap (i : Fin 2) (a : fiberRing.{u} i) :
    chartLocBwd.{u} i (fiberLocAlg.{u} i a) = chartLift.{u} i a :=
  IsLocalization.Away.lift_eq _ _ _

private lemma chartLoc_left (i : Fin 2) :
    (chartLocBwd.{u} i).comp (chartLocFwd.{u} i) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (variableX.{u} i))
  apply RingHom.ext
  intro a
  change chartLocBwd.{u} i (chartLocFwd.{u} i (planeLocAlg.{u} i a)) = planeLocAlg.{u} i a
  rw [chartLocFwd_algebraMap, chartLocBwd_algebraMap]
  exact DFunLike.congr_fun (chartLift_subst.{u} i) a

private lemma chartLoc_right (i : Fin 2) :
    (chartLocFwd.{u} i).comp (chartLocBwd.{u} i) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (fiberX.{u} i))
  apply MvPolynomial.ringHom_ext
  · have h : (chartLocFwd.{u} i).comp (chartLiftBase.{u} i) =
      (fiberLocAlg.{u} i).comp MvPolynomial.C := by
      let e := chartRingIso.{u} i (otherIndex i) (otherIndex_ne i)
      have hc (c : Scalar.{u}) : e (Polynomial.C c) = chartC.{u} i c := Polynomial.eval₂_C ..
      have hx : e Polynomial.X = ratio.{u} i (otherIndex i) := Polynomial.eval₂_X ..
      suffices h : ((chartLocFwd.{u} i).comp (chartLiftBase.{u} i)).comp e.toRingHom =
          ((fiberLocAlg.{u} i).comp MvPolynomial.C).comp e.toRingHom by
        apply RingHom.ext
        intro a
        have ha := DFunLike.congr_fun h (e.symm a)
        change chartLocFwd.{u} i (chartLiftBase.{u} i (e (e.symm a))) =
          fiberLocAlg.{u} i (MvPolynomial.C (e (e.symm a))) at ha
        rwa [e.apply_symm_apply] at ha
      apply Polynomial.ringHom_ext
      · intro c
        change chartLocFwd.{u} i (chartLiftBase.{u} i (e (Polynomial.C c))) =
          fiberLocAlg.{u} i (MvPolynomial.C (e (Polynomial.C c)))
        rw [hc, chartLiftBase_C, chartLocFwd_algebraMap]
        rw [chartSubst, MvPolynomial.eval₂Hom_C]
        rfl
      · change chartLocFwd.{u} i (chartLiftBase.{u} i (e Polynomial.X)) =
          fiberLocAlg.{u} i (MvPolynomial.C (e Polynomial.X))
        rw [hx, chartLiftBase_ratio, map_mul, chartLocFwd_algebraMap, chartSubst_X,
          map_mul, mul_assoc]
        have hunit : fiberLocAlg.{u} i (fiberX.{u} i) =
            chartLocFwd.{u} i (↑(planeLocUnit.{u} i) : planeLoc.{u} i) := by
          rw [show (↑(planeLocUnit.{u} i) : planeLoc.{u} i) =
            planeLocAlg.{u} i (variableX.{u} i) from IsUnit.unit_spec _,
            chartLocFwd_algebraMap, chartSubst_X_self]
        rw [hunit, ← map_mul, Units.mul_inv, map_one, mul_one]
    intro a
    change chartLocFwd.{u} i (chartLocBwd.{u} i (fiberLocAlg.{u} i (MvPolynomial.C a))) =
      fiberLocAlg.{u} i (MvPolynomial.C a)
    rw [chartLocBwd_algebraMap, chartLift_C]
    exact DFunLike.congr_fun h a
  · intro j
    have hj : j = fiberVar := Subsingleton.elim _ _
    subst j
    change chartLocFwd.{u} i (chartLocBwd.{u} i (fiberLocAlg.{u} i (fiberX.{u} i))) =
      fiberLocAlg.{u} i (fiberX.{u} i)
    rw [chartLocBwd_algebraMap, chartLift_X]
    change chartLocFwd.{u} i (planeLocAlg.{u} i (variableX.{u} i)) = _
    rw [chartLocFwd_algebraMap, chartSubst_X_self]

private def chartLocIso (i : Fin 2) : planeLoc.{u} i ≃+* fiberLoc.{u} i :=
  RingEquiv.ofRingHom (chartLocFwd.{u} i) (chartLocBwd.{u} i) (chartLoc_right.{u} i) (chartLoc_left.{u} i)

private def fiberAffine (i : Fin 2) :
    AffineSpace FiberIndex.{u} (projOpen.{u} i).toScheme ≅ Spec (.of (fiberRing.{u} i)) :=
  { hom := AffineSpace.map _ (projectiveChart.{u} i).hom
    inv := AffineSpace.map _ (projectiveChart.{u} i).inv
    hom_inv_id := by rw [← AffineSpace.map_comp, Iso.hom_inv_id, AffineSpace.map_id]
    inv_hom_id := by rw [← AffineSpace.map_comp, Iso.inv_hom_id, AffineSpace.map_id] } ≪≫
      AffineSpace.SpecIso _ _

private abbrev fiberOpen (i : Fin 2) : (Spec (.of (fiberRing.{u} i))).Opens :=
  PrimeSpectrum.basicOpen (fiberX.{u} i)

private def planeOpenToFiber (i : Fin 2) :
    (planeOpen.{u} i).toScheme ⟶ Spec (.of (fiberRing.{u} i)) :=
  (basicOpenIsoSpecAway (R := .of PlaneRing.{u}) (variableX.{u} i)).hom ≫
    Spec.map (CommRingCat.ofHom (chartLocIso.{u} i).symm.toRingHom) ≫
    (basicOpenIsoSpecAway (R := .of (fiberRing.{u} i)) (fiberX.{u} i)).inv ≫
    (fiberOpen.{u} i).ι

private instance (i : Fin 2) : IsOpenImmersion (planeOpenToFiber.{u} i) := by
  unfold planeOpenToFiber
  letI : IsIso (Spec.map (CommRingCat.ofHom (chartLocIso.{u} i).symm.toRingHom)) :=
    isIso_SpecMap_iff.mpr (chartLocIso.{u} i).symm.bijective
  rw [← Category.assoc, ← Category.assoc]
  letI hi : IsOpenImmersion (fiberOpen.{u} i).ι := inferInstance
  exact IsOpenImmersion.comp _ (fiberOpen.{u} i).ι

private lemma planeOpenToFiber_over (i : Fin 2) :
    planeOpenToFiber.{u} i ≫ Spec.map (CommRingCat.ofHom (chartSubst.{u} i)) =
      (planeOpen.{u} i).ι := by
  have hring : (CommRingCat.ofHom (chartSubst.{u} i)) ≫
      CommRingCat.ofHom (fiberLocAlg.{u} i) ≫
        CommRingCat.ofHom (chartLocIso.{u} i).symm.toRingHom =
        CommRingCat.ofHom (planeLocAlg.{u} i) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change chartLocBwd.{u} i (fiberLocAlg.{u} i (chartSubst.{u} i r)) = _
    rw [chartLocBwd_algebraMap]
    exact DFunLike.congr_fun (chartLift_subst.{u} i) r
  unfold planeOpenToFiber
  simp only [Category.assoc]
  rw [← basicOpenIsoSpecAway_hom_SpecMap (R := .of (fiberRing.{u} i)) (fiberX.{u} i)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp, hring,
    basicOpenIsoSpecAway_hom_SpecMap (R := .of PlaneRing.{u})]


private lemma max_height_two (K : Type u) [Field K]
    (M : Ideal (Polynomial (Polynomial K))) [hM : M.IsMaximal] : M.height ≤ 2 := by
  let I := Ideal.comap Polynomial.C M
  haveI : I.IsPrime := hM.isPrime.comap _
  have hI : I ≠ ⊥ := by
    intro heq
    have hb : (⊥ : Ideal (Polynomial K)).IsMaximal := heq ▸
      Polynomial.isMaximal_comap_C_of_isMaximal M (fun a ha ↦ by
        have : a ∈ I := ha
        simpa [heq] using this)
    have hproper : Ideal.span ({Polynomial.X} : Set (Polynomial K)) ≠ ⊤ := by
      simpa [Ideal.span_singleton_eq_top] using (Polynomial.not_isUnit_X (R := K))
    have hx := hb.eq_of_le hproper bot_le
    have := Ideal.subset_span (Set.mem_singleton (Polynomial.X : Polynomial K))
    rw [← hx] at this
    exact Polynomial.X_ne_zero this
  letI : I.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hI
  letI : Field ((Polynomial K) ⧸ I) := Ideal.Quotient.field I
  let f := Polynomial.mapRingHom (Ideal.Quotient.mk I)
  have hf : Function.Surjective f :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f = I.map Polynomial.C := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
  have hkM : RingHom.ker f ≤ M := by
    rw [hker]
    exact Ideal.map_le_iff_le_comap.mpr le_rfl
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal I
  obtain ⟨h, hh⟩ := Submodule.IsPrincipal.principal (M.map f)
  obtain ⟨b, hb⟩ := hf h
  have hker' : RingHom.ker f = Ideal.span {Polynomial.C g} := by
    rw [hker]
    change Ideal.map Polynomial.C I = _
    rw [hg, Ideal.map_span, Set.image_singleton]
  have hb' : (Ideal.span ({b} : Set (Polynomial (Polynomial K)))).map f = M.map f := by
    rw [hh, Ideal.map_span, Set.image_singleton, hb]
  have hspan : M = Ideal.span {b, Polynomial.C g} := by
    have hm := Ideal.comap_map_of_surjective' f hf M
    rw [sup_eq_left.mpr hkM] at hm
    have hmb := Ideal.comap_map_of_surjective' f hf (Ideal.span {b})
    rw [hb', hm, hker', ← Ideal.span_insert] at hmb
    exact hmb
  classical
  let s : Finset (Polynomial (Polynomial K)) := {b, Polynomial.C g}
  have hms : Ideal.span (↑s : Set (Polynomial (Polynomial K))) = M := by
    simpa [s] using hspan.symm
  have hmin : M ∈ (Ideal.span (↑s : Set (Polynomial (Polynomial K)))).minimalPrimes := by
    rw [hms, Ideal.minimalPrimes_eq_subsingleton_self]
    simp
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans
    (by exact_mod_cast (Finset.card_insert_le _ _).trans (by simp [s]) :
      (s.card : ℕ∞) ≤ 2)

private lemma pid_height_one (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (p : Ideal R) [p.IsPrime] : p.height ≤ 1 :=
  Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes p p
    (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; simp)

private lemma ring_dim_two (K : Type u) [Field K] :
    ringKrullDim (Polynomial (Polynomial K)) ≤ 2 := by
  rw [ringKrullDim, krullDim_eq_iSup_height]
  apply iSup_le
  intro x
  haveI := x.isPrime
  rw [← x.height_eq_orderHeight]
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal x.asIdeal x.isPrime.ne_top
  exact WithBot.coe_le_coe.mpr
    ((show x.asIdeal.height ≤ M.height from Ideal.height_mono hle).trans (max_height_two K M))

private lemma ring_dim_one (K : Type u) [Field K] :
    ringKrullDim (Polynomial K) ≤ 1 := by
  rw [ringKrullDim, krullDim_eq_iSup_height]
  apply iSup_le
  intro x
  haveI := x.isPrime
  rw [← x.height_eq_orderHeight]
  exact WithBot.coe_le_coe.mpr (pid_height_one _ x.asIdeal)

private def specOrderDual (R : CommRingCat.{u}) :
    (Spec R : Type u) ≃o (PrimeSpectrum R)ᵒᵈ where
  toEquiv := Equiv.refl _
  map_rel_iff' := fun {x y} ↦ (PrimeSpectrum.le_iff_specializes y x).trans
    Scheme.le_iff_specializes.symm

private lemma scheme_dim_spec (R : CommRingCat.{u}) : krullDim (Spec R : Type u) = ringKrullDim R := by
  rw [krullDim_eq_of_orderIso (specOrderDual R), krullDim_orderDual]
  rfl

private def schemeIsoOrder {X Y : Scheme.{u}} (e : X ≅ Y) : X ≃o Y where
  toFun := e.hom
  invFun := e.inv
  left_inv x := congrArg (fun f : X ⟶ X ↦ f x) e.hom_inv_id
  right_inv y := congrArg (fun f : Y ⟶ Y ↦ f y) e.inv_hom_id
  map_rel_iff' := by
    intro x y
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact e.hom.isOpenEmbedding.isInducing.specializes_iff

private lemma scheme_integral_cover {X : Scheme.{u}} (c : X.OpenCover)
    (hc : ∀ i, IsIntegral (c.X i)) (x : X) (hx : ∀ i, x ∈ Set.range (c.f i)) : IsIntegral X := by
  letI : ∀ i, IsIntegral (c.X i) := hc
  letI (i : c.I₀) : IsOpenImmersion (c.f i) := c.map_prop i
  haveI : ∀ y : X, _root_.IsReduced (X.presheaf.stalk y) := fun y ↦ by
    obtain ⟨i, y', rfl⟩ := c.exists_eq y
    exact isReduced_of_injective ((c.f i).stalkMap y').hom (by
      exact (asIso ((c.f i).stalkMap y')).commRingCatIsoToRingEquiv.injective)
  haveI : IsReduced X := isReduced_of_isReduced_stalk _
  let g (i : c.I₀) := c.f i (genericPoint (c.X i))
  have spec (i : c.I₀) (y : c.X i) : g i ⤳ c.f i y :=
    (genericPoint_specializes y).map (c.f i).continuous
  have hall (i j : c.I₀) : g i ∈ Set.range (c.f j) := by
    obtain ⟨y, hy⟩ := hx i
    apply (spec i y).mem_open (c.f j).isOpenEmbedding.isOpen_range
    exact hy.symm ▸ hx j
  have hsame (i j : c.I₀) : g i = g j := by
    obtain ⟨wi, hwi⟩ := hall j i
    obtain ⟨wj, hwj⟩ := hall i j
    exact ((hwi ▸ spec i wi).antisymm (hwj ▸ spec j wj)).eq
  obtain ⟨i, _, _⟩ := c.exists_eq x
  have hg : IsGenericPoint (g i) (Set.univ : Set X) := by
    rw [isGenericPoint_iff_specializes]
    intro y
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨j, w, rfl⟩ := c.exists_eq y
    rw [hsame i j]
    exact spec j w
  haveI : IrreducibleSpace X := (irreducibleSpace_def X).mpr (by
    change IsIrreducible (Set.univ : Set X)
    rw [← hg.def]
    exact isIrreducible_singleton.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private lemma height_top_le_of_openCover {T : Scheme} [IsIntegral T]
    (c : T.OpenCover) (n : ℕ) (hd : ∀ i, krullDim (c.X i) ≤ n) : height (⊤ : T) ≤ n := by
  apply WithBot.coe_le_coe.mp
  rw [height_top_eq_krullDim, krullDim_eq_iSup_coheight]
  apply iSup_le
  intro x
  obtain ⟨i, y, hy⟩ := c.exists_eq x
  have h₁ : coheight x = coheight y := by
    rw [← hy]
    exact coheight_eq_of_isOpenImmersion (c.f i)
  rw [h₁]
  exact (coheight_le_krullDim y).trans (hd i)

private lemma spec_readSection {R A : CommRingCat.{u}} (f : R ⟶ A) (x : R) :
    readSection (Spec.map f) x = (Scheme.ΓSpecIso A).inv (f x) := by
  exact (congrArg (fun g : R ⟶ Γ(Spec A, ⊤) ↦ g x) (Scheme.ΓSpecIso_inv_naturality f)).symm

private lemma projectiveChart_over (i : Fin 2) :
    (projectiveChart.{u} i).inv ≫ (projOpen.{u} i).ι ≫ projectiveMap.{u} =
      Spec.map (CommRingCat.ofHom (chartC.{u} i)) := by
  unfold projectiveMap projectiveChart projOpen
  rw [Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

private lemma fiberAffine_over (i : Fin 2) :
    (fiberAffine.{u} i).inv ≫ projA (projOpen.{u} i).toScheme =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : chartRing.{u} i →+* fiberRing.{u} i)) ≫
        (projectiveChart.{u} i).inv := by
  change ((AffineSpace.SpecIso FiberIndex.{u} (.of (chartRing.{u} i))).inv ≫
    AffineSpace.map _ (projectiveChart.{u} i).inv) ≫ _ = _
  rw [Category.assoc, AffineSpace.map_over, ← Category.assoc, AffineSpace.SpecIso_inv_over]

private lemma fiberAffine_coord (i : Fin 2) :
    (fiberAffine.{u} i).inv.appTop (AffineSpace.coord (projOpen.{u} i).toScheme fiberVar) =
      (Scheme.ΓSpecIso (.of (fiberRing.{u} i))).inv (fiberX.{u} i) := by
  change (AffineSpace.SpecIso FiberIndex.{u} (.of (chartRing.{u} i))).inv.appTop
    ((AffineSpace.map FiberIndex.{u} (projectiveChart.{u} i).inv).appTop
      (AffineSpace.coord (projOpen.{u} i).toScheme fiberVar)) = _
  rw [AffineSpace.map_appTop_coord]
  exact AffineSpace.SpecIso_inv_appTop_coord _ _

private lemma fiberAffine_ratio (i j : Fin 2) :
    ((fiberAffine.{u} i).inv ≫ projA (projOpen.{u} i).toScheme).appTop (ratioSection.{u} i j) =
      (Scheme.ΓSpecIso (.of (fiberRing.{u} i))).inv (MvPolynomial.C (ratio.{u} i j)) := by
  change readSection (((fiberAffine.{u} i).inv ≫ projA (projOpen.{u} i).toScheme) ≫
    (projectiveChart.{u} i).hom) (ratio.{u} i j) = _
  rw [fiberAffine_over, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact spec_readSection _ _

private lemma ΓSpecIso_cancel (R : CommRingCat.{u}) (x : R) :
    (Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv x) = x :=
  congrArg (fun f : R ⟶ R ↦ f x) (Scheme.ΓSpecIso R).inv_hom_id

private lemma fiberAffine_blowdown (i : Fin 2) :
    (fiberAffine.{u} i).inv ≫ affineBlowdown.{u} i = Spec.map (CommRingCat.ofHom (chartSubst.{u} i)) := by
  rw [affineBlowdown, toPlane_comp]
  have hp : (fiberAffine.{u} i).inv ≫ projA (projOpen.{u} i).toScheme ≫
      (projOpen.{u} i).ι ≫ projectiveMap.{u} =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C.comp (chartC.{u} i))) := by
    rw [← Category.assoc, fiberAffine_over, Category.assoc, projectiveChart_over, ← Spec.map_comp]
    rfl
  rw [hp]
  unfold toPlane
  rw [← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change (Scheme.ΓSpecIso (.of (fiberRing.{u} i))).hom
      (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c)) = chartSubst.{u} i (MvPolynomial.C c)
    rw [MvPolynomial.eval₂Hom_C]
    change (Scheme.ΓSpecIso (.of (fiberRing.{u} i))).hom (readSection (Spec.map (CommRingCat.ofHom (MvPolynomial.C.comp (chartC.{u} i)))) c) = _
    rw [spec_readSection]
    rw [ΓSpecIso_cancel]
    exact (MvPolynomial.eval₂Hom_C _ _ _).symm
  · intro j
    change (Scheme.ΓSpecIso (.of (fiberRing.{u} i))).hom
      (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X j)) = chartSubst.{u} i (MvPolynomial.X j)
    rw [MvPolynomial.eval₂Hom_X']
    simp only [map_mul]
    change (Scheme.ΓSpecIso (.of (fiberRing.{u} i))).hom
        (((fiberAffine.{u} i).inv ≫ projA (projOpen.{u} i).toScheme).appTop (ratioSection.{u} i j)) *
      (Scheme.ΓSpecIso (.of (fiberRing.{u} i))).hom
        ((fiberAffine.{u} i).inv.appTop (AffineSpace.coord (projOpen.{u} i).toScheme fiberVar)) = _
    rw [fiberAffine_ratio, fiberAffine_coord, chartSubst_X]
    exact congrArg₂ (· * ·) (ΓSpecIso_cancel (.of (fiberRing.{u} i)) _)
      (ΓSpecIso_cancel (.of (fiberRing.{u} i)) _)

private def tautChartInc (i : Fin 2) :
    AffineSpace FiberIndex.{u} (projOpen.{u} i).toScheme ⟶ tautLine.{u} :=
  Fin.cases (tautInc.{u} WalkingSpan.left)
    (fun j : Fin 1 ↦ Fin.cases (tautInc.{u} WalkingSpan.right) (fun k ↦ k.elim0) j) i

private def tautFiberInc (i : Fin 2) : Spec (.of (fiberRing.{u} i)) ⟶ tautLine.{u} :=
  (fiberAffine.{u} i).inv ≫ tautChartInc.{u} i

private instance (i : Fin 2) : IsOpenImmersion (tautFiberInc.{u} i) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · change IsOpenImmersion ((fiberAffine.{u} 0).inv ≫ tautInc.{u} WalkingSpan.left)
    exact @IsOpenImmersion.comp _ _ _ (fiberAffine.{u} 0).inv (tautInc.{u} WalkingSpan.left)
      inferInstance (tautLineData.{u}.cover.map_prop WalkingSpan.left)
  · change IsOpenImmersion ((fiberAffine.{u} 1).inv ≫ tautInc.{u} WalkingSpan.right)
    exact @IsOpenImmersion.comp _ _ _ (fiberAffine.{u} 1).inv (tautInc.{u} WalkingSpan.right)
      inferInstance (tautLineData.{u}.cover.map_prop WalkingSpan.right)

private lemma tautFiberInc_blowdown (i : Fin 2) :
    tautFiberInc.{u} i ≫ tautBlowdown.{u} = Spec.map (CommRingCat.ofHom (chartSubst.{u} i)) := by
  have h : tautChartInc.{u} i ≫ tautBlowdown.{u} = affineBlowdown.{u} i := by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · change tautInc.{u} WalkingSpan.left ≫ tautBlowdown.{u} = affineBlowdown.{u} 0
      exact colimit.ι_desc _ _
    · change tautInc.{u} WalkingSpan.right ≫ tautBlowdown.{u} = affineBlowdown.{u} 1
      exact colimit.ι_desc _ _
  rw [tautFiberInc, Category.assoc, h, fiberAffine_blowdown]

private lemma tautFiberInc_over (i : Fin 2) :
    tautFiberInc.{u} i ≫ tautProj.{u} =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : chartRing.{u} i →+* fiberRing.{u} i)) ≫
        (projectiveChart.{u} i).inv ≫ (projOpen.{u} i).ι := by
  have h : tautChartInc.{u} i ≫ tautProj.{u} = projA _ ≫ (projOpen.{u} i).ι := by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · exact tautLineData.{u}.ι_toBase WalkingSpan.left
    · exact tautLineData.{u}.ι_toBase WalkingSpan.right
  rw [tautFiberInc, Category.assoc, h, ← Category.assoc, fiberAffine_over, Category.assoc]

private def tautPlaneChart (i : Fin 2) : (planeOpen.{u} i).toScheme ⟶ tautLine.{u} :=
  planeOpenToFiber.{u} i ≫ tautFiberInc.{u} i

private instance (i : Fin 2) : IsOpenImmersion (tautPlaneChart.{u} i) := by
  unfold tautPlaneChart
  infer_instance

private lemma tautPlaneChart_over (i : Fin 2) :
    tautPlaneChart.{u} i ≫ tautBlowdown.{u} = (planeOpen.{u} i).ι := by
  rw [tautPlaneChart, Category.assoc, tautFiberInc_blowdown, planeOpenToFiber_over]

private def overlapPoint : projectiveOverlap.{u}.toScheme := by
  let ev := MvPolynomial.eval (R := Scalar.{u}) (fun _ : Fin 2 ↦ 1)
  let f := (Localization.awayLift ev overlapPolynomial.{u}
    (by simp [ev, overlapPolynomial, variableX])).comp
    ({ toFun := fun a ↦ a.val
       map_zero' := by simp
       map_one' := HomogeneousLocalization.val_one
       map_add' := fun a b ↦ HomogeneousLocalization.val_add a b
       map_mul' := fun a b ↦ HomogeneousLocalization.val_mul a b } :
        overlapRing.{u} →+* Localization.Away overlapPolynomial.{u})
  exact overlapChart.{u}.inv (PrimeSpectrum.comap f (⊥ : PrimeSpectrum Scalar.{u}))

private instance (i : Fin 2) : IsDomain (chartRing.{u} i) :=
  let e := chartRingIso.{u} i (otherIndex i) (otherIndex_ne i)
  e.symm.injective.isDomain e.symm.toRingHom

private lemma proj_isIntegral : IsIntegral ProjLine.{u} := by
  have h (i : Fin 2) : IsIntegral (projOpen.{u} i).toScheme := by
    letI : Nonempty (projOpen.{u} i).toScheme := ⟨(projectiveChart.{u} i).inv (⊥ : PrimeSpectrum (chartRing.{u} i))⟩
    exact isIntegral_of_isOpenImmersion (projectiveChart.{u} i).hom
  letI : Nonempty projectiveOverlap.{u} := ⟨overlapPoint.{u}⟩
  letI : IsIntegral (projOpen.{u} 0).toScheme := h 0
  have hW : IsIntegral projectiveOverlap.{u}.toScheme :=
    isIntegral_of_isOpenImmersion (leftInc (projOpen.{u} 0) (projOpen.{u} 1))
  refine scheme_integral_cover (spanCover _ _ projOpenSup.{u}) ?_ overlapPoint.{u}.1 ?_
  · intro i
    change WalkingSpan at i
    rcases i with _ | (_ | _)
    · exact hW
    · exact h 0
    · exact h 1
  · intro i
    change WalkingSpan at i
    rcases i with _ | (_ | _)
    · exact ⟨overlapPoint.{u}, rfl⟩
    · exact ⟨⟨overlapPoint.{u}.1, overlapPoint.{u}.2.1⟩, rfl⟩
    · exact ⟨⟨overlapPoint.{u}.1, overlapPoint.{u}.2.2⟩, rfl⟩

private instance : IsIntegral ProjLine.{u} := proj_isIntegral.{u}

private def fiberRingPoly (i : Fin 2) :
    fiberRing.{u} i ≃+* Polynomial (Polynomial Scalar.{u}) :=
  (MvPolynomial.uniqueAlgEquiv _ _).toRingEquiv.trans
    (Polynomial.mapEquiv (chartRingIso.{u} i (otherIndex i) (otherIndex_ne i)).symm)

private instance (i : Fin 2) : IsDomain (fiberRing.{u} i) :=
  (fiberRingPoly.{u} i).injective.isDomain (fiberRingPoly.{u} i).toRingHom

private instance taut_leftGlue_open : IsOpenImmersion (leftGlue (projOpen.{u} 0) (projOpen.{u} 1)) :=
  MorphismProperty.of_isPullback (AffineSpace.isPullback_map (leftInc (projOpen.{u} 0) (projOpen.{u} 1))).flip inferInstance

private lemma taut_isIntegral : IsIntegral tautLine.{u} := by
  let x : tautLineData.{u}.functor.obj WalkingSpan.zero :=
    AffineSpace.homOfVector (𝟙 projectiveOverlap.{u}.toScheme) (fun _ : FiberIndex.{u} ↦ 0) overlapPoint.{u}
  have h (i : Fin 2) : IsIntegral (AffineSpace FiberIndex.{u} (projOpen.{u} i).toScheme) := by
    letI : Nonempty (AffineSpace FiberIndex.{u} (projOpen.{u} i).toScheme) :=
      ⟨(fiberAffine.{u} i).inv (⊥ : PrimeSpectrum (fiberRing.{u} i))⟩
    exact isIntegral_of_isOpenImmersion (fiberAffine.{u} i).hom
  refine scheme_integral_cover tautLineData.{u}.cover ?_ (tautInc.{u} WalkingSpan.zero x) ?_
  · intro i
    change WalkingSpan at i
    rcases i with _ | (_ | _)
    · letI : Nonempty (AffineSpace FiberIndex.{u} projectiveOverlap.{u}.toScheme) := ⟨x⟩
      letI := h 0
      exact @isIntegral_of_isOpenImmersion _ _ (leftGlue (projOpen.{u} 0) (projOpen.{u} 1))
        taut_leftGlue_open.{u} inferInstance ⟨x⟩
    · exact h 0
    · exact h 1
  · intro i
    change WalkingSpan at i
    rcases i with _ | (_ | _)
    · exact ⟨x, rfl⟩
    · exact ⟨_, congrArg (fun f : tautLineData.{u}.functor.obj WalkingSpan.zero ⟶ tautLine.{u} ↦ f x)
        (colimit.w tautLineData.{u}.functor WalkingSpan.Hom.fst)⟩
    · exact ⟨_, congrArg (fun f : tautLineData.{u}.functor.obj WalkingSpan.zero ⟶ tautLine.{u} ↦ f x)
        (colimit.w tautLineData.{u}.functor WalkingSpan.Hom.snd)⟩

private instance : IsIntegral tautLine.{u} := taut_isIntegral.{u}

private lemma projChart_dim (i : Fin 2) : krullDim (projOpen.{u} i).toScheme ≤ 1 := by
  rw [krullDim_eq_of_orderIso (schemeIsoOrder (projectiveChart.{u} i)), scheme_dim_spec,
    ringKrullDim, krullDim_eq_of_orderIso (PrimeSpectrum.comapEquiv
      (chartRingIso.{u} i (otherIndex i) (otherIndex_ne i)).symm)]
  exact ring_dim_one Scalar.{u}

private lemma fiberChart_dim (i : Fin 2) :
    krullDim (AffineSpace FiberIndex.{u} (projOpen.{u} i).toScheme) ≤ 2 := by
  rw [krullDim_eq_of_orderIso (schemeIsoOrder (fiberAffine.{u} i)), scheme_dim_spec]
  change krullDim (PrimeSpectrum (fiberRing.{u} i)) ≤ 2
  let e : PrimeSpectrum (fiberRing.{u} i) ≃o PrimeSpectrum (Polynomial (Polynomial Scalar.{u})) :=
    @PrimeSpectrum.comapEquiv (fiberRing.{u} i) (Polynomial (Polynomial Scalar.{u})) _ _ (fiberRingPoly.{u} i)
  rw [krullDim_eq_of_orderIso e]
  exact ring_dim_two Scalar.{u}

private lemma dim_le_of_open {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    krullDim X ≤ krullDim Y := by
  rw [krullDim_eq_iSup_coheight]
  apply iSup_le
  intro x
  rw [← coheight_eq_of_isOpenImmersion f]
  exact coheight_le_krullDim (f x)

private lemma base_dim : height (⊤ : ProjLine.{u}) ≤ 1 := by
  apply height_top_le_of_openCover (spanCover _ _ projOpenSup.{u}) 1
  intro i
  change WalkingSpan at i
  rcases i with _ | (_ | _)
  · exact (dim_le_of_open (leftInc _ _)).trans (projChart_dim.{u} 0)
  · exact projChart_dim.{u} 0
  · exact projChart_dim.{u} 1

private lemma taut_dim : height (⊤ : tautLine.{u}) ≤ 2 := by
  apply height_top_le_of_openCover tautLineData.{u}.cover 2
  intro i
  change WalkingSpan at i
  rcases i with _ | (_ | _)
  · exact (@dim_le_of_open _ _ (leftGlue (projOpen.{u} 0) (projOpen.{u} 1))
      taut_leftGlue_open.{u}).trans (fiberChart_dim.{u} 0)
  · exact fiberChart_dim.{u} 0
  · exact fiberChart_dim.{u} 1

private lemma taut_noetherian : IsLocallyNoetherian tautLine.{u} := by
  have h (i : Fin 2) : IsLocallyNoetherian (AffineSpace FiberIndex.{u} (projOpen.{u} i).toScheme) := by
    haveI : IsNoetherianRing (fiberRing.{u} i) := isNoetherianRing_of_ringEquiv _ (fiberRingPoly.{u} i).symm
    exact isLocallyNoetherian_of_isOpenImmersion (fiberAffine.{u} i).hom
  refine (isLocallyNoetherian_iff_openCover tautLineData.{u}.cover).mpr ?_
  intro i
  change WalkingSpan at i
  rcases i with _ | (_ | _)
  · letI := h 0
    exact @isLocallyNoetherian_of_isOpenImmersion _ _ (leftGlue (projOpen.{u} 0) (projOpen.{u} 1))
      taut_leftGlue_open.{u} inferInstance
  · exact h 0
  · exact h 1

private def fiberZeroEval (i : Fin 2) : fiberRing.{u} i →+* chartRing.{u} i :=
  MvPolynomial.eval (fun _ ↦ 0)

private def sectionPoint : PrimeSpectrum (fiberRing.{u} 0) :=
  PrimeSpectrum.comap (fiberZeroEval.{u} 0) (⊥ : PrimeSpectrum (chartRing.{u} 0))

private def tautZ : tautLine.{u} := tautFiberInc.{u} 0 sectionPoint.{u}

private lemma taut_z_image (i : Fin 2) : tautBlowdown.{u} tautZ.{u} ∉ planeOpen.{u} i := by
  change (tautFiberInc.{u} 0 ≫ tautBlowdown.{u}) sectionPoint.{u} ∉ _
  rw [tautFiberInc_blowdown]
  change (PrimeSpectrum.comap (chartSubst.{u} 0) sectionPoint.{u}) ∉
    PrimeSpectrum.basicOpen (variableX.{u} i)
  rw [PrimeSpectrum.mem_basicOpen, not_not]
  change chartSubst.{u} 0 (variableX.{u} i) ∈ sectionPoint.{u}.asIdeal
  change fiberZeroEval.{u} 0 (chartSubst.{u} 0 (variableX.{u} i)) = 0
  rw [chartSubst_X, map_mul]
  simp [fiberZeroEval, fiberX]

private lemma section_projection (x : PrimeSpectrum (chartRing.{u} 0)) :
    (tautFiberInc.{u} 0 ≫ tautProj.{u}) (PrimeSpectrum.comap (fiberZeroEval.{u} 0) x) =
      ((projectiveChart.{u} 0).inv ≫ (projOpen.{u} 0).ι) x := by
  rw [tautFiberInc_over]
  change ((projectiveChart.{u} 0).inv ≫ (projOpen.{u} 0).ι)
    (PrimeSpectrum.comap MvPolynomial.C (PrimeSpectrum.comap (fiberZeroEval.{u} 0) x)) = _
  congr 1
  apply PrimeSpectrum.ext
  ext a
  change fiberZeroEval.{u} 0 (MvPolynomial.C a) ∈ x.asIdeal ↔ a ∈ x.asIdeal
  simp [fiberZeroEval]

private def baseClosed : PrimeSpectrum (chartRing.{u} 0) :=
  PrimeSpectrum.comap ((Polynomial.evalRingHom 0).comp (chartEval.{u} 0)) (⊥ : PrimeSpectrum Scalar.{u})

private lemma baseClosed_nonzero : baseClosed.{u} ≠ ⊥ := by
  intro h
  have hx : chartParam.{u} 0 1 Polynomial.X = ratio.{u} 0 1 := Polynomial.eval₂_X ..
  have he := DFunLike.congr_fun (chartEvalParam.{u} 0 1 (by decide)) Polynomial.X
  change chartEval.{u} 0 (chartParam.{u} 0 1 Polynomial.X) = Polynomial.X at he
  rw [hx] at he
  have hm : ratio.{u} 0 1 ∈ baseClosed.{u}.asIdeal := by
    change Polynomial.evalRingHom 0 (chartEval.{u} 0 (ratio.{u} 0 1)) = 0
    simp [he]
  rw [h] at hm
  change ratio.{u} 0 1 = 0 at hm
  exact Polynomial.X_ne_zero (he.symm.trans (by simp [hm]))

private lemma open_strictMono {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    StrictMono f := by
  intro x y h
  have hle (a b : X) : f a ≤ f b ↔ a ≤ b := by
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact f.isOpenEmbedding.isInducing.specializes_iff
  exact lt_iff_le_not_ge.mpr ⟨(hle x y).mpr h.le, fun h' ↦ h.not_ge ((hle y x).mp h')⟩

private lemma primeSpec_lt {R : CommRingCat.{u}} {x y : PrimeSpectrum R} (h : x < y) :
    (show (Spec R : Type u) from y) < (show (Spec R : Type u) from x) :=
  (specOrderDual R).symm.strictMono (show (show (PrimeSpectrum R)ᵒᵈ from y) < x from h)

private lemma taut_base_height : height (tautProj.{u} tautZ.{u}) = 1 := by
  have h₁ := (height_mono (show tautProj.{u} tautZ.{u} ≤ ⊤ from le_top)).trans base_dim.{u}
  apply le_antisymm h₁
  have hlt : ((projectiveChart.{u} 0).inv ≫ (projOpen.{u} 0).ι) baseClosed.{u} <
      tautProj.{u} tautZ.{u} := by
    change _ < (tautFiberInc.{u} 0 ≫ tautProj.{u}) (PrimeSpectrum.comap (fiberZeroEval.{u} 0) ⊥)
    rw [section_projection]
    exact open_strictMono _ (primeSpec_lt (bot_lt_iff_ne_bot.mpr baseClosed_nonzero.{u}))
  exact (by simp : (1 : ℕ∞) ≤ height (((projectiveChart.{u} 0).inv ≫ (projOpen.{u} 0).ι) baseClosed.{u}) + 1).trans
    (height_add_one_le hlt)

private lemma taut_z_height : height tautZ.{u} = 1 := by
  let y := PrimeSpectrum.comap (fiberZeroEval.{u} 0) baseClosed.{u}
  have hlt : sectionPoint.{u} < y := by
    refine lt_iff_le_not_ge.mpr ⟨Ideal.comap_mono (show (⊥ : Ideal (chartRing.{u} 0)) ≤ baseClosed.{u}.asIdeal from bot_le), ?_⟩
    intro h
    apply baseClosed_nonzero.{u}
    apply le_antisymm ?_ bot_le
    intro a ha
    have hm : MvPolynomial.C a ∈ y.asIdeal := by simpa [y, fiberZeroEval] using ha
    have := h hm
    change fiberZeroEval.{u} 0 (MvPolynomial.C a) = 0 at this
    simpa [fiberZeroEval] using this
  have h₁ : (1 : ℕ∞) ≤ height tautZ.{u} :=
    (by simp : (1 : ℕ∞) ≤ height (tautFiberInc.{u} 0 y) + 1).trans
      (height_add_one_le (open_strictMono _ (primeSpec_lt hlt)))
  have hneq : sectionPoint.{u} ≠ (⊥ : PrimeSpectrum (fiberRing.{u} 0)) := by
    intro he
    have hx : fiberX.{u} 0 ∈ sectionPoint.{u}.asIdeal := by
      change fiberZeroEval.{u} 0 (fiberX.{u} 0) = 0
      simp [fiberZeroEval, fiberX]
    rw [he] at hx
    exact MvPolynomial.X_ne_zero fiberVar hx
  have ht := open_strictMono (tautFiberInc.{u} 0) (primeSpec_lt (bot_lt_iff_ne_bot.mpr hneq))
  have h₂ := (height_add_one_le ht).trans ((height_mono le_top).trans taut_dim.{u})
  change height tautZ.{u} + 1 ≤ 2 at h₂
  have h₂' : height tautZ.{u} + 1 ≤ (1 : ℕ∞) + 1 := by
    rw [one_add_one_eq_two]
    exact h₂
  exact le_antisymm (by simpa using h₂') h₁

private structure TautologicalData where
  XIntegral : IsIntegral ProjLine.{u}
  T : Scheme
  TIntegral : IsIntegral T
  TNoetherian : IsLocallyNoetherian T
  p : T ⟶ ProjLine.{u}
  bundle : IsVectorBundle p 1
  z : T
  dimension_le : letI := TIntegral; height (⊤ : T) ≤ 2
  section_height : height z = 1
  base_height : height (p z) = 1
  blowdown : T ⟶ affinePlane.{u}
  planeChart : ∀ i, (planeOpen.{u} i).toScheme ⟶ T
  openImmersions : ∀ i, IsOpenImmersion (planeChart i)
  over_plane : ∀ i, planeChart i ≫ blowdown = (planeOpen.{u} i).ι
  image_of_section : ∀ i, blowdown z ∉ planeOpen.{u} i

private lemma tautologicalData : Nonempty TautologicalData.{u} := by
  exact ⟨⟨proj_isIntegral.{u}, tautLine.{u}, taut_isIntegral.{u}, taut_noetherian.{u},
    tautProj.{u}, line_bundle projOpenSup.{u} transitionUnit.{u}, tautZ.{u}, taut_dim.{u}, 
    taut_z_height.{u}, taut_base_height.{u}, tautBlowdown.{u}, tautPlaneChart.{u},
    fun _ ↦ inferInstance, tautPlaneChart_over.{u}, taut_z_image.{u}⟩⟩

end

end OMA.Mo220711

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220711.main) := by
  intro h
  obtain ⟨D⟩ := OMA.Mo220711.tautologicalData
  letI := D.XIntegral
  letI := D.TIntegral
  letI := D.TNoetherian
  letI : ∀ i, IsOpenImmersion (D.planeChart i) := D.openImmersions
  have hPole := OMA.Mo220711.plane_no_pole D.blowdown D.z D.planeChart D.over_plane D.image_of_section
  obtain ⟨a, ha, ha0, hnot⟩ := OMA.Mo220711.negative_section D.p D.z
    D.dimension_le D.section_height D.base_height hPole
  exact hnot (h OMA.Mo220711.projectiveMap D.p D.XIntegral OMA.Mo220711.projectiveMap_projective
    0 1 D.bundle a (by simpa using ha) ha0)
