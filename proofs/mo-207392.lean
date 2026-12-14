import OMAStatements.S_mo_207392
import Mathlib.RingTheory.DedekindDomain.Dvr

/- Crux: For every field k and every i : Fin 2, the degree-zero localization
of k[X₀,X₁] at Xᵢ is isomorphic to Polynomial k. The isomorphism sends every
fraction a / Xᵢⁿ of homogeneous degree zero to a with Xᵢ replaced by 1 and
the other variable replaced by Polynomial.X. -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization TopologicalSpace
open OMA.S_mo_207392

universe u

namespace OMA

private abbrev grading (k : Type u) [Field k] :=
  MvPolynomial.homogeneousSubmodule (Fin 2) k

local instance (k : Type u) [Field k] : GradedAlgebra (grading k) :=
  MvPolynomial.gradedAlgebra

private abbrev coord (k : Type u) [Field k] (i : Fin 2) : MvPolynomial (Fin 2) k :=
  MvPolynomial.X i

private lemma coord_mem (k : Type u) [Field k] (i : Fin 2) : coord k i ∈ grading k 1 :=
  MvPolynomial.isHomogeneous_X k i

private abbrev Chart (k : Type u) [Field k] (i : Fin 2) :=
  Away (grading k) (coord k i)

private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private lemma other_ne (i : Fin 2) : other i ≠ i := by
  fin_cases i <;> decide

private lemma degree_two (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]

private def dehom (k : Type u) [Field k] (i : Fin 2) :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then 1 else Polynomial.X)

private lemma dehom_monomial (k : Type u) [Field k] (i : Fin 2)
    (d : Fin 2 →₀ ℕ) (a : k) :
    dehom k i (MvPolynomial.monomial d a) = Polynomial.C a * Polynomial.X ^ d (other i) := by
  rw [MvPolynomial.monomial_fin_two]
  fin_cases i <;> simp [dehom, other, mul_assoc]

private lemma dehom_eq_zero (k : Type u) [Field k] (i : Fin 2)
    (p : MvPolynomial (Fin 2) k) (n : ℕ) (hp : p.IsHomogeneous n)
    (h : dehom k i p = 0) : p = 0 := by
  classical
  ext d
  rw [MvPolynomial.coeff_zero]
  by_contra hd
  have hd' : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hd
  have he := congrArg (fun f : Polynomial k => f.coeff (d (other i))) h
  change (dehom k i p).coeff (d (other i)) = _ at he
  nth_rw 1 [← p.support_sum_monomial_coeff] at he
  simp only [map_sum, Polynomial.finsetSum_coeff, dehom_monomial,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at he
  rw [Finset.sum_eq_single d] at he
  · exact hd (by simpa using he)
  · intro b hb hbd
    have hbdeg : b.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (MvPolynomial.mem_support_iff.mp hb)
    have hddeg : d.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp hd
    have hne : b (other i) ≠ d (other i) := by
      intro heq
      apply hbd
      have hsum := hbdeg.trans hddeg.symm
      rw [degree_two, degree_two] at hsum
      apply Finsupp.ext
      intro j
      fin_cases i <;> fin_cases j <;> simp [other] at heq ⊢ <;> omega
    simp [Ne.symm hne]
  · exact fun hh => (hh hd').elim

private lemma dehom_coord (k : Type u) [Field k] (i : Fin 2) :
    dehom k i (coord k i) = 1 := by
  simp [dehom]

private def chartEval (k : Type u) [Field k] (i : Fin 2) : Chart k i →+* Polynomial k :=
  (Localization.awayLift (dehom k i) (coord k i)
    (isUnit_iff_exists_inv.mpr ⟨1, by simp [dehom_coord]⟩)).comp (algebraMap _ _)

private lemma chartEval_mk (k : Type u) [Field k] (i : Fin 2)
    (n : ℕ) (a : MvPolynomial (Fin 2) k) (ha : a ∈ grading k (n • (1 : ℕ))) :
    chartEval k i (Away.mk (grading k) (coord_mem k i) n a ha) =
      dehom k i a := by
  change Localization.awayLift (dehom k i) (coord k i)
      (isUnit_iff_exists_inv.mpr ⟨1, by simp [dehom_coord]⟩)
      (Localization.mk a ⟨coord k i ^ n, n, rfl⟩) = _
  rw [Localization.awayLift_mk, one_pow, mul_one]
  simp [dehom_coord]

private def constantsAt (k : Type u) [Field k] (v : MvPolynomial (Fin 2) k) :
    k →+* Away (grading k) v :=
  (fromZeroRingHom (grading k) _).comp
    ((GradedRing.projZeroRingHom' (grading k)).comp MvPolynomial.C)

private abbrev chartConstants (k : Type u) [Field k] (i : Fin 2) : k →+* Chart k i :=
  constantsAt k (coord k i)

private lemma const_mem (k : Type u) [Field k] (a : k) :
    (MvPolynomial.C a : MvPolynomial (Fin 2) k) ∈ grading k (0 • (1 : ℕ)) :=
  MvPolynomial.isHomogeneous_C _ _

private lemma constantsAt_mk (k : Type u) [Field k] (v : MvPolynomial (Fin 2) k)
    (hv : v ∈ grading k 1) (a : k) :
    constantsAt k v a = Away.mk (grading k) hv 0 (MvPolynomial.C a) (const_mem k a) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk ((GradedRing.projZeroRingHom' (grading k))
    (MvPolynomial.C a)).val 1 = Localization.mk (MvPolynomial.C a) (1 : Submonoid.powers _)
  congr 1
  exact DirectSum.decompose_of_mem_same (grading k) (MvPolynomial.isHomogeneous_C _ a)

private lemma chartEval_constants (k : Type u) [Field k] (i : Fin 2) (a : k) :
    chartEval k i (chartConstants k i a) = Polynomial.C a := by
  rw [constantsAt_mk k _ (coord_mem k i), chartEval_mk]
  simp [dehom]

private def chartVariable (k : Type u) [Field k] (i : Fin 2) : Chart k i :=
  Away.mk (grading k) (coord_mem k i) 1 (coord k (other i))
    (coord_mem k (other i))

private lemma chartEval_variable (k : Type u) [Field k] (i : Fin 2) :
    chartEval k i (chartVariable k i) = Polynomial.X := by
  rw [chartVariable, chartEval_mk]
  simp [dehom, other_ne]

private def chartEquiv (k : Type u) [Field k] (i : Fin 2) : Chart k i ≃+* Polynomial k := by
  refine RingEquiv.ofBijective (chartEval k i) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (𝒜 := grading k)
      (f := coord k i) (coord_mem k i) x
    rw [chartEval_mk] at hx
    have ha' : a = 0 := dehom_eq_zero k i a (n • 1) ha hx
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, ha', Localization.mk_zero, val_zero]
  · let ψ := Polynomial.eval₂RingHom (chartConstants k i) (chartVariable k i)
    have hψ : (chartEval k i).comp ψ = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro a
        simp [ψ, chartEval_constants]
      · simp [ψ, chartEval_variable]
    exact fun p => ⟨ψ p, RingHom.congr_fun hψ p⟩

private lemma contradict_range {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [Surjective f] (Q : Y) [IsDiscreteValuationRing (Y.presheaf.stalk Q)]
    (hn : ¬ Function.Surjective (pullbackFunctionField f))
    (he : ∃ P : X, f P = Q ∧
      ((pullbackFunctionField f).comp
        (algebraMap (Y.presheaf.stalk Q) Y.functionField)).range =
        (algebraMap (X.presheaf.stalk P) X.functionField).range) : False := by
  obtain ⟨P, -, he⟩ := he
  apply hn
  intro x
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (X.presheaf.stalk P) x
  have lift (c : X.presheaf.stalk P) :
      ∃ z, pullbackFunctionField f z = algebraMap _ X.functionField c := by
    have hc : algebraMap (X.presheaf.stalk P) X.functionField c ∈
        ((pullbackFunctionField f).comp
          (algebraMap (Y.presheaf.stalk Q) Y.functionField)).range := by
      rw [he]
      exact ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := hc
    exact ⟨algebraMap _ Y.functionField d, hd⟩
  obtain ⟨a', ha⟩ := lift a
  obtain ⟨b', hb⟩ := lift b
  exact ⟨a' / b', by rw [map_div₀, ha, hb]⟩

private lemma pullback_range_dvr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [Surjective f] (Q : Y) [IsDiscreteValuationRing (Y.presheaf.stalk Q)] :
    IsDiscreteValuationRing (((pullbackFunctionField f).comp
      (algebraMap (Y.presheaf.stalk Q) Y.functionField)).range) := by
  let g := (pullbackFunctionField f).comp (algebraMap (Y.presheaf.stalk Q) Y.functionField)
  have hg : Function.Injective g :=
    (pullbackFunctionField f).injective.comp (IsFractionRing.injective _ _)
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (RingEquiv.ofBijective g.rangeRestrict
      ⟨fun _ _ he => hg (congrArg Subtype.val he), g.rangeRestrict_surjective⟩)

private abbrev line (k : Type u) [Field k] : Scheme.{u} := Proj (grading k)

private abbrev lineS (k : Type u) [Field k] : line k ⟶ Spec (CommRingCat.of k) :=
  (projectiveSpaceOver k 1).hom

private lemma irrelevant_le_coords (k : Type u) [Field k] :
    (HomogeneousIdeal.irrelevant (grading k)).toIdeal ≤ Ideal.span (Set.range (coord k)) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro n hn p hp
  have hmem : p ∈ MvPolynomial.idealOfVars (Fin 2) k ^ n := by
    apply (MvPolynomial.mem_pow_idealOfVars_iff n p).mpr
    intro d hd
    change p.IsHomogeneous n at hp
    rw [Finsupp.degree_eq_weight_one]
    exact (hp (MvPolynomial.mem_support_iff.mp hd)).ge
  exact Ideal.pow_le_self hn.ne' hmem

private abbrev lineCover (k : Type u) [Field k] : (line k).OpenCover where
  I₀ := Fin 2
  X i := Spec (CommRingCat.of (Chart k i))
  f i := Proj.awayι (grading k) (coord k i) (coord_mem k i) Nat.one_pos
  mem₀ := (Proj.affineOpenCoverOfIrrelevantLESpan (grading k) (coord k)
    (m := fun _ => 1) (coord_mem k) (fun _ => Nat.one_pos) (irrelevant_le_coords k)).openCover.mem₀

private lemma away_over (k : Type u) [Field k] (v : MvPolynomial (Fin 2) k)
    (hv : v ∈ grading k 1) :
    Proj.awayι (grading k) v hv Nat.one_pos ≫ lineS k =
      Spec.map (CommRingCat.ofHom (constantsAt k v)) := by
  change (Proj.awayι (grading k) v hv Nat.one_pos ≫
      Proj.toSpecZero (grading k)) ≫
      Spec.map (CommRingCat.ofHom
        ((GradedRing.projZeroRingHom' (grading k)).comp MvPolynomial.C)) = _
  rw [Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private lemma chart_over (k : Type u) [Field k] (i : Fin 2) :
    (lineCover k).f i ≫ lineS k = Spec.map (CommRingCat.ofHom (chartConstants k i)) :=
  away_over k _ (coord_mem k i)

private lemma lineSmooth (k : Type u) [Field k] : Smooth (lineS k) := by
  let : ∀ i, IsAffine ((lineCover k).X i) := fun _ => inferInstance
  apply HasRingHomProperty.of_source_openCover (P := @Smooth.{u}) (lineCover k)
  intro i
  apply HasRingHomProperty.appTop (P := @Smooth.{u}) _ _
  rw [chart_over, HasRingHomProperty.Spec_iff (P := @Smooth.{u})]
  let e := (chartEquiv k i).toCommRingCatIso
  have he : CommRingCat.ofHom (chartConstants k i) ≫ e.hom =
      CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact chartEval_constants k i a
  apply (RingHom.Smooth.respectsIso.cancel_right_isIso
    (CommRingCat.ofHom (chartConstants k i)) e.hom).mp
  rw [← CommRingCat.hom_comp, he]
  change RingHom.Smooth (algebraMap k (Polynomial k))
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

private lemma lineStalkSmooth (k : Type u) [Field k] (P : line k) :
    ((lineS k).stalkMap P).hom.FormallySmooth := by
  let := lineSmooth k
  exact Scheme.Hom.mem_smoothLocus.mp (by simp [(lineS k).smoothLocus_eq_top])

private def lineGeneric (k : Type u) [Field k] : ProjectiveSpectrum (grading k) where
  asHomogeneousIdeal := ⊥
  isPrime := by
    change (⊥ : Ideal (MvPolynomial (Fin 2) k)).IsPrime
    infer_instance
  not_irrelevant_le := by
    intro h
    have hx := HomogeneousIdeal.mem_irrelevant_of_mem (grading k) Nat.one_pos (coord_mem k 0)
    have he : coord k 0 = 0 := Ideal.mem_bot.mp (h hx)
    exact MvPolynomial.X_ne_zero 0 he

private instance lineIntegral (k : Type u) [Field k] : IsIntegral (line k) := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  constructor
  · apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set (ProjectiveSpectrum (grading k)))
    have he : closure ({lineGeneric k} : Set (ProjectiveSpectrum (grading k))) = Set.univ := by
      rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
        ProjectiveSpectrum.vanishingIdeal_singleton]
      exact ProjectiveSpectrum.zeroLocus_bot _
    rw [← he]
    exact isIrreducible_singleton.closure
  · apply (IsReduced.iff_of_openCover _ (lineCover k)).mpr
    intro i
    change IsReduced (Spec (CommRingCat.of (Chart k i)))
    let : IsDomain (Chart k i) := Function.Injective.isDomain _ (chartEquiv k i).injective
    infer_instance

private abbrev polySpec (k : Type u) [Field k] := Spec (CommRingCat.of (Polynomial k))

private def chartIso (k : Type u) [Field k] (i : Fin 2) :
    polySpec k ≅ (lineCover k).X i :=
  Scheme.Spec.mapIso (chartEquiv k i).toCommRingCatIso.op

private def chartIncl (k : Type u) [Field k] (i : Fin 2) : polySpec k ⟶ line k :=
  (chartIso k i).hom ≫ (lineCover k).f i

private instance (k : Type u) [Field k] (i : Fin 2) : IsOpenImmersion (chartIncl k i) := by
  unfold chartIncl
  have hc : IsOpenImmersion ((lineCover k).f i) := (lineCover k).map_prop i
  have hi : IsOpenImmersion (chartIso k i).hom := by infer_instance
  exact MorphismProperty.comp_mem _ _ _ hi hc

private lemma polyDim (k : Type u) [Field k] : topologicalKrullDim (polySpec k) = 1 := by
  change topologicalKrullDim (PrimeSpectrum (Polynomial k)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  apply IsPrincipalIdealRing.ringKrullDim_eq_one
  intro h
  exact Polynomial.not_isUnit_X (isUnit_iff_exists_inv.mpr (h.mul_inv_cancel Polynomial.X_ne_zero))

private lemma lineDim (k : Type u) [Field k] : topologicalKrullDim (line k) = 1 := by
  have hc (i : Fin 2) : topologicalKrullDim ((lineCover k).X i) = 1 :=
    ((chartIso k i).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.trans (polyDim k)
  apply le_antisymm
  · change Order.krullDim (IrreducibleCloseds (line k)) ≤ 1
    rw [Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro Z
    let z := Z.isIrreducible.genericPoint
    let U := lineCover k
    let i := U.idx z
    obtain ⟨y, hy⟩ := U.covers z
    let Y : IrreducibleCloseds (U.X i) :=
      ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hmap : IrreducibleCloseds.map (U.f i) (U.f i).continuous Y = Z := by
      apply SetLike.coe_injective
      change closure ((U.f i) '' closure {y}) = (Z : Set (line k))
      rw [closure_image_closure (U.f i).continuous, Set.image_singleton, hy]
      exact Z.isIrreducible.closure_genericPoint Z.isClosed
    rw [← hmap, (U.f i).isOpenEmbedding.coheight_map]
    exact (Order.coheight_le_krullDim Y).trans (hc i).le
  · rw [← polyDim k]
    exact (chartIncl k 0).isOpenEmbedding.isInducing.topologicalKrullDim_le

private lemma lineProjective (k : Type u) [Field k] : IsProjectiveCurve (lineS k) := by
  have h : IsClosedImmersion (𝟙 (line k)) := inferInstance
  exact ⟨lineDim k, 1, 𝟙 _, h, Category.id_comp _⟩

private def polyZero (k : Type u) [Field k] : Spec (CommRingCat.of k) ⟶ polySpec k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))

private def lineZeroSection (k : Type u) [Field k] : Spec (CommRingCat.of k) ⟶ line k :=
  polyZero k ≫ chartIncl k 0

private lemma lineZeroSection_over (k : Type u) [Field k] :
    lineZeroSection k ≫ lineS k = 𝟙 _ := by
  rw [lineZeroSection, chartIncl, Category.assoc, Category.assoc, chart_over]
  change polyZero k ≫ Spec.map (CommRingCat.ofHom (chartEquiv k 0).toRingHom) ≫ _ = _
  rw [polyZero, ← Spec.map_comp, ← Spec.map_comp]
  have he : (CommRingCat.ofHom (chartConstants k 0) ≫
      CommRingCat.ofHom (chartEquiv k 0).toRingHom) ≫
      CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)) = 𝟙 (CommRingCat.of k) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change Polynomial.eval 0 (chartEval k 0 (chartConstants k 0 a)) = a
    rw [chartEval_constants, Polynomial.eval_C]
  rw [he, Spec.map_id]

private def lineQ (k : Type u) [Field k] : line k :=
  lineZeroSection k (⊥ : PrimeSpectrum k)

private lemma lineQ_closed (k : Type u) [Field k] : IsClosed ({lineQ k} : Set (line k)) := by
  have := isClosedImmersion_of_comp_eq_id (lineS k) (lineZeroSection k) (lineZeroSection_over k)
  convert (lineZeroSection k).isClosedEmbedding.isClosed_range using 1
  ext x
  constructor
  · rintro (rfl : x = lineQ k)
    exact ⟨(⊥ : PrimeSpectrum k), rfl⟩
  · rintro ⟨y, rfl⟩
    exact congrArg (lineZeroSection k) (Subsingleton.elim y (⊥ : PrimeSpectrum k))

private lemma lineQ_dvr (k : Type u) [Field k] :
    IsDiscreteValuationRing ((line k).presheaf.stalk (lineQ k)) := by
  let q : PrimeSpectrum (Polynomial k) := polyZero k (⊥ : PrimeSpectrum k)
  have hq : q.asIdeal ≠ ⊥ := by
    intro he
    apply Polynomial.X_ne_zero (R := k)
    apply Ideal.mem_bot.mp
    rw [← he]
    change Polynomial.eval 0 Polynomial.X ∈ (⊥ : Ideal k)
    simp
  let : IsDiscreteValuationRing (Localization.AtPrime q.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (Polynomial k) hq (Localization.AtPrime q.asIdeal)
  let e := asIso ((chartIncl k 0).stalkMap q) ≪≫ Spec.stalkIso (CommRingCat.of (Polynomial k)) q
  let e' : Localization.AtPrime q.asIdeal ≃+* (line k).presheaf.stalk (lineQ k) :=
    e.symm.commRingCatIsoToRingEquiv
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e'

private def squareHom {A : Type u} [CommRing A] (h : (2 : A) = 0) : A →+* A where
  toFun a := a ^ 2
  map_one' := one_pow _
  map_zero' := zero_pow (by decide)
  map_mul' a b := mul_pow a b 2
  map_add' a b := by
    calc
      (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h, zero_mul, add_zero]

private lemma two_sections {k : Type u} [Field k] [CharP k 2] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (U : X.Opens) : (2 : Γ(X, U)) = 0 := by
  let f : k →+* Γ(X, U) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U (by simp)).hom
  calc
    (2 : Γ(X, U)) = f (2 : k) := (map_natCast f 2).symm
    _ = f 0 := congrArg f (CharP.cast_eq_zero k 2)
    _ = 0 := map_zero f

private abbrev squarePsh (X : Scheme.{u}) (h : ∀ U : X.Opens, (2 : Γ(X, U)) = 0) :
    X.toPresheafedSpace.Hom X.toPresheafedSpace where
  base := 𝟙 _
  c :=
    { app := fun U => CommRingCat.ofHom (squareHom (h U.unop))
      naturality := by
        intro U V i
        ext a
        change (X.presheaf.map i a) ^ 2 = X.presheaf.map i (a ^ 2)
        exact (map_pow (X.presheaf.map i).hom a 2).symm }

private lemma squarePsh_stalk (X : Scheme.{u}) (h : ∀ U : X.Opens, (2 : Γ(X, U)) = 0)
    (x : X) (a : X.presheaf.stalk x) : (squarePsh X h).stalkMap x a = a ^ 2 := by
  obtain ⟨U, hx, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have hg := PresheafedSpace.stalkMap_germ_apply (squarePsh X h) U x hx s
  change (squarePsh X h).stalkMap x (X.presheaf.germ U x hx s) =
    X.presheaf.germ U x hx (s ^ 2) at hg
  exact hg.trans (map_pow (X.presheaf.germ U x hx).hom s 2)

private def squareScheme (X : Scheme.{u}) (h : ∀ U : X.Opens, (2 : Γ(X, U)) = 0) :
    X ⟶ X :=
  ⟨⟨squarePsh X h, fun x => ⟨fun a ha =>
    (isUnit_pow_iff two_ne_zero).mp (squarePsh_stalk X h x a ▸ ha)⟩⟩⟩

private instance (X : Scheme.{u}) (h : ∀ U : X.Opens, (2 : Γ(X, U)) = 0) :
    Surjective (squareScheme X h) :=
  ⟨fun x => ⟨x, rfl⟩⟩

private lemma square_over {k : Type u} [Field k] [CharP k 2] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) :
    squareScheme X (two_sections s) ≫ s =
      s ≫ Spec.map (CommRingCat.ofHom (frobenius k 2)) := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso _).inv ≫ (squareScheme X (two_sections s) ≫ s).appTop =
    (Scheme.ΓSpecIso _).inv ≫ (s ≫ Spec.map _).appTop
  simp only [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  ext a
  let t := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom
  change (t a) ^ 2 = t (a ^ 2)
  exact (map_pow t a 2).symm

private lemma pullback_squares {X : Scheme.{u}} [IsIntegral X]
    (h : ∀ U : X.Opens, (2 : Γ(X, U)) = 0) (g : X ⟶ X)
    [Surjective (squareScheme X h ≫ g)] (a : X.functionField) :
    ∃ b : X.functionField, pullbackFunctionField (squareScheme X h ≫ g) a = b ^ 2 := by
  unfold pullbackFunctionField
  rw [Scheme.Hom.stalkMap_comp]
  exact ⟨_, squarePsh_stalk X h _ _⟩

private lemma dvr_nonsquare {X : Scheme.{u}} [IsIntegral X] (Q : X)
    [IsDiscreteValuationRing (X.presheaf.stalk Q)] :
    ∃ a : X.functionField, ∀ b : X.functionField, a ≠ b ^ 2 := by
  let A := X.presheaf.stalk Q
  let F := X.functionField
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible A
  refine ⟨algebraMap A F p, fun b he => ?_⟩
  have hi : IsIntegral A (b ^ 2) := he ▸ isIntegral_algebraMap
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := A) (by decide : 0 < (2 : ℕ)) hi
  have hpa : p = a * a := IsFractionRing.injective A F <| by rw [map_mul, ha, ← pow_two, he]
  have hu : IsUnit a := (hp.isUnit_or_isUnit hpa).elim id id
  exact hp.not_isUnit (hpa.symm ▸ hu.mul hu)

private def coeffGraded {k : Type u} [Field k] (f : k →+* k) : grading k →+*ᵍ grading k where
  toRingHom := MvPolynomial.map f
  map_mem := fun h => MvPolynomial.IsHomogeneous.map h f

private lemma coeffGraded_coord {k : Type u} [Field k] (f : k →+* k) (i : Fin 2) :
    coeffGraded f (coord k i) = coord k i :=
  MvPolynomial.map_X f i

private lemma coeffGraded_irrelevant {k : Type u} [Field k] (f : k →+* k) :
    HomogeneousIdeal.irrelevant (grading k) ≤
      (HomogeneousIdeal.irrelevant (grading k)).map (coeffGraded f) := by
  change (HomogeneousIdeal.irrelevant (grading k)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant (grading k)).map (coeffGraded f)).toIdeal
  rw [HomogeneousIdeal.toIdeal_map]
  apply (irrelevant_le_coords k).trans
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [← coeffGraded_coord f i]
  apply Ideal.mem_map_of_mem
  exact HomogeneousIdeal.mem_irrelevant_of_mem (grading k) Nat.one_pos (coord_mem k i)

private def coeffProj {k : Type u} [Field k] (f : k →+* k) : line k ⟶ line k :=
  Proj.map (coeffGraded f) (coeffGraded_irrelevant f)

private lemma coeffProj_over {k : Type u} [Field k] (f : k →+* k) :
    coeffProj f ≫ lineS k = lineS k ≫ Spec.map (CommRingCat.ofHom f) := by
  apply (lineCover k).hom_ext
  intro i
  change Proj.awayι (grading k) (coord k i) (coord_mem k i) Nat.one_pos ≫
      (coeffProj f ≫ lineS k) = _
  have aux (v : MvPolynomial (Fin 2) k) (hv : v ∈ grading k 1)
      (he : coeffGraded f (coord k i) = v) :
      Proj.awayι (grading k) v hv Nat.one_pos ≫ (coeffProj f ≫ lineS k) =
        Spec.map (CommRingCat.ofHom (constantsAt k v)) ≫
          Spec.map (CommRingCat.ofHom f) := by
    subst v
    rw [coeffProj, Proj.awayι_comp_map_assoc, away_over, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change Away.map (coeffGraded f) (coord k i) (chartConstants k i a) =
      constantsAt k (coeffGraded f (coord k i)) (f a)
    rw [constantsAt_mk k _ (coord_mem k i), Away.map_mk]
    refine Eq.trans ?_ (constantsAt_mk k _ ((coeffGraded f).map_mem (coord_mem k i)) (f a)).symm
    apply HomogeneousLocalization.val_injective
    change Localization.mk (MvPolynomial.map f (MvPolynomial.C a)) 1 =
      Localization.mk (MvPolynomial.C (f a)) 1
    rw [MvPolynomial.map_C]
    case hs => exact coord_mem k i
  calc
    _ = Spec.map (CommRingCat.ofHom (chartConstants k i)) ≫
        Spec.map (CommRingCat.ofHom f) := aux _ (coord_mem k i) (coeffGraded_coord f i)
    _ = _ := (congrArg (fun t => t ≫ Spec.map (CommRingCat.ofHom f))
      (chart_over k i).symm).trans (Category.assoc _ _ _)

private lemma coeffProj_comp_symm {k : Type u} [Field k] (e : k ≃+* k) :
    coeffProj e.symm.toRingHom ≫ coeffProj e.toRingHom = 𝟙 (line k) := by
  unfold coeffProj
  rw [← Proj.map_comp]
  have he : (coeffGraded e.symm.toRingHom).comp (coeffGraded e.toRingHom) =
      GradedRingHom.id (grading k) := by
    apply GradedRingHom.ext
    intro p
    change MvPolynomial.map e.symm.toRingHom (MvPolynomial.map e.toRingHom p) = p
    ext d
    simp [MvPolynomial.coeff_map]
  have aux (g : grading k →+*ᵍ grading k)
      (hg : HomogeneousIdeal.irrelevant (grading k) ≤
        (HomogeneousIdeal.irrelevant (grading k)).map g)
      (he' : g = GradedRingHom.id (grading k)) : Proj.map g hg = 𝟙 (line k) := by
    subst g
    exact Proj.map_id
  exact aux _ _ he

private instance {k : Type u} [Field k] (e : k ≃+* k) :
    Surjective (coeffProj e.toRingHom) :=
  ⟨fun x => ⟨coeffProj e.symm.toRingHom x, by
    change (coeffProj e.symm.toRingHom ≫ coeffProj e.toRingHom) x = x
    rw [coeffProj_comp_symm]
    rfl⟩⟩

private abbrev relativeSquare (k : Type u) [Field k] [IsAlgClosed k] [CharP k 2] :
    line k ⟶ line k :=
  squareScheme (line k) (two_sections (lineS k)) ≫ coeffProj (frobeniusEquiv k 2).symm.toRingHom

private lemma relativeSquare_over (k : Type u) [Field k] [IsAlgClosed k] [CharP k 2] :
    relativeSquare k ≫ lineS k = lineS k := by
  rw [relativeSquare, Category.assoc, coeffProj_over, ← Category.assoc, square_over,
    Category.assoc, ← Spec.map_comp]
  have he : CommRingCat.ofHom (frobeniusEquiv k 2).symm.toRingHom ≫
      CommRingCat.ofHom (frobenius k 2) = 𝟙 (CommRingCat.of k) := by
    ext a
    exact frobenius_apply_frobeniusEquiv_symm k 2 a
  rw [he, Spec.map_id, Category.comp_id]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207392.main) := by
  intro H
  let k := AlgebraicClosure (ULift (ZMod 2))
  let f := OMA.relativeSquare k
  let Q := OMA.lineQ k
  let : IsDiscreteValuationRing ((OMA.line k).presheaf.stalk Q) := OMA.lineQ_dvr k
  let R := ((pullbackFunctionField f).comp
    (algebraMap ((OMA.line k).presheaf.stalk Q) (OMA.line k).functionField)).range
  have hn : ¬ Function.Surjective (pullbackFunctionField f) := by
    obtain ⟨a, ha⟩ := OMA.dvr_nonsquare Q
    intro hf
    obtain ⟨b, hb⟩ := hf a
    obtain ⟨c, hc⟩ := OMA.pullback_squares (OMA.two_sections (OMA.lineS k))
      (OMA.coeffProj (frobeniusEquiv k 2).symm.toRingHom) b
    exact ha c (hb.symm.trans hc)
  apply OMA.contradict_range f Q hn
  exact H k (OMA.line k) (OMA.line k) (OMA.lineS k) (OMA.lineS k)
    (OMA.lineProjective k) (OMA.lineProjective k) f (OMA.relativeSquare_over k)
    Q (OMA.lineQ_closed k) (OMA.lineStalkSmooth k Q) (fun P _ => OMA.lineStalkSmooth k P)
    R (OMA.pullback_range_dvr f Q) le_rfl
