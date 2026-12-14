import OMAStatements.S_mo_224760
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-
Geometric crux

private theorem hyperplane_component
    (X : Scheme) (f : X ⟶ complexBase)
    [IsIntegral X] [Smooth f] (hproj : IsProjectiveOverComplex f)
    (hdim : 1 < topologicalKrullDim X)
    (p : complexBase ⟶ X) (hp : p ≫ f = 𝟙 complexBase) :
    ∃ (n : ℕ) (j : X ⟶ projectiveSpace n)
      (ℓ : MvPolynomial (Fin (n + 1)) ℂ)
      (Z : Scheme) (s : Z ⟶ X) (r : complexBase ⟶ Z),
      IsClosedImmersion j ∧ j ≫ projectiveSpaceToBase n = f ∧
      ℓ.IsHomogeneous 1 ∧
      IsIntegral Z ∧ IsClosedImmersion s ∧ Smooth (s ≫ f) ∧
      0 < topologicalKrullDim Z ∧ r ≫ s = p ∧
      Set.range s ≠ Set.univ ∧
      Set.range s ⊆ j ⁻¹' ((hyperplaneOpen n ℓ : Set (projectiveSpace n))ᶜ)
-/

open scoped TensorProduct
open KaehlerDifferential

private theorem formallySmooth_principal_quotient_of_derivation
    (K A : Type) [CommRing K] [CommRing A] [Algebra K A]
    [Algebra.FormallySmooth K A] (h : A)
    (D : Derivation K A (A ⧸ Ideal.span {h})) (hD : D h = 1) :
    Algebra.FormallySmooth K (A ⧸ Ideal.span {h}) := by
  let I : Ideal A := Ideal.span {h}
  let B := A ⧸ I
  let P : Algebra.Extension K B := ⟨A, _, Function.surjInv_eq Ideal.Quotient.mk_surjective⟩
  haveI : Algebra.FormallySmooth K P.Ring := ‹Algebra.FormallySmooth K A›
  have hker : P.ker = I := Ideal.mk_ker
  let x : P.ker := ⟨h, hker.symm ▸ Ideal.subset_span (Set.mem_singleton h)⟩
  let c : P.Cotangent := Algebra.Extension.Cotangent.mk x
  let l : Ω[A⁄K] →ₗ[A] P.Cotangent :=
    ((LinearMap.toSpanSingleton B P.Cotangent c).restrictScalars A).comp D.liftKaehlerDifferential
  let L : P.CotangentSpace →ₗ[B] P.Cotangent := l.liftBaseChange B
  refine (P.formallySmooth_iff_split_injection).mpr ⟨L, ?_⟩
  have hc : L (P.cotangentComplex c) = c := by
    rw [Algebra.Extension.cotangentComplex_mk]
    change l.liftBaseChange B (1 ⊗ₜ[A] KaehlerDifferential.D K A h) = c
    simp [l, hD]
  apply LinearMap.ext
  intro z
  obtain ⟨z, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective z
  have hz : (z : A) ∈ I := SetLike.le_def.mp (le_of_eq hker) z.prop
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hz
  have hzx : z = r • x := Subtype.ext (hr.trans (mul_comm _ _))
  change L (P.cotangentComplex (Algebra.Extension.Cotangent.mk z)) =
    Algebra.Extension.Cotangent.mk z
  rw [hzx, map_smul]
  change L (P.cotangentComplex ((algebraMap A B r) • c)) = (algebraMap A B r) • c
  rw [map_smul, map_smul, hc]


private theorem formallySmooth_principal_quotient
    (K A : Type) [CommRing K] [CommRing A] [Algebra K A]
    [Algebra.FormallySmooth K A] (h : A)
    (transverse : ∀ (m : Ideal (A ⧸ Ideal.span {h})) [m.IsMaximal],
      ∃ d : Derivation K A ((A ⧸ Ideal.span {h}) ⧸ m), d h ≠ 0) :
    Algebra.FormallySmooth K (A ⧸ Ideal.span {h}) := by
  let B := A ⧸ Ideal.span {h}
  let w : Ω[A⁄K] := KaehlerDifferential.D K A h
  let v : B ⊗[A] Ω[A⁄K] := 1 ⊗ₜ[A] w
  let ev : (B ⊗[A] Ω[A⁄K] →ₗ[B] B) →ₗ[B] B :=
    { toFun := fun l ↦ l v
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have htop : ev.range = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal ev.range hn
    letI := hm
    obtain ⟨d, hd⟩ := transverse m
    let π : B →ₗ[B] B ⧸ m := (Ideal.Quotient.mkₐ B m).toLinearMap
    let L : B ⊗[A] Ω[A⁄K] →ₗ[B] B ⧸ m := d.liftKaehlerDifferential.liftBaseChange B
    obtain ⟨g, hg⟩ := Module.projective_lifting_property π L
      (Ideal.Quotient.mk_surjective (I := m))
    have hgv : g v ∈ m := hle (LinearMap.mem_range_self ev g)
    have eq : π (g v) = L v := LinearMap.congr_fun hg v
    have hL : L v = d h := by simp [L, v, w]
    apply hd
    rw [← hL, ← eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hgv
  obtain ⟨l, hl⟩ := (LinearMap.range_eq_top.mp htop) 1
  let j : Ω[A⁄K] →ₗ[A] B ⊗[A] Ω[A⁄K] := TensorProduct.mk A B Ω[A⁄K] 1
  let D : Derivation K A B :=
    ((l.restrictScalars A).comp j).compDer (KaehlerDifferential.D K A)
  apply formallySmooth_principal_quotient_of_derivation K A h D
  exact hl

private theorem tangent_of_vanishing_generators
    (k A ι : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.Smooth k A] (g : ι → A) (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (p : A →ₐ[k] k) (hp : ∀ j, p (g j) = 0) (hn : ∃ j, g j ≠ 0) :
    letI : Algebra A k := p.toRingHom.toAlgebra
    ∃ (d : Derivation k A k), ∃ j, d (g j) ≠ 0 := by
  letI : Algebra A k := p.toRingHom.toAlgebra
  haveI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq
    (R := k) (S := A) (A := k) fun t ↦ (p.commutes t).symm
  have hs : Function.Surjective p := fun t ↦ ⟨algebraMap k A t, p.commutes t⟩
  let P : Algebra.Extension k k := ⟨A, _, Function.surjInv_eq hs⟩
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have htop : P.ker ≠ ⊤ := RingHom.ker_ne_top _
  have hbot : P.ker ≠ ⊥ := by
    obtain ⟨j, hj⟩ := hn
    intro h
    have H : g j ∈ P.ker := hp j
    exact hj (by simpa [h] using H)
  have hnt : Nontrivial P.Cotangent := by
    by_contra H
    have H' : Subsingleton P.ker.Cotangent := not_nontrivial_iff_subsingleton.mp H
    have I := P.ker.cotangent_subsingleton_iff.mp H'
    exact ((P.ker.isIdempotentElem_iff_eq_bot_or_top (IsNoetherian.noetherian _)).mp I).elim hbot htop
  haveI : Algebra.FormallySmooth k P.Ring := by
    change Algebra.FormallySmooth k A
    infer_instance
  obtain ⟨l, hl⟩ := P.formallySmooth_iff_split_injection.mp inferInstance
  obtain ⟨z, hz⟩ : ∃ z : P.Cotangent, z ≠ 0 := exists_ne 0
  obtain ⟨a, ha⟩ := Module.Projective.exists_dual_ne_zero k hz
  let j : Ω[A⁄k] →ₗ[A] k ⊗[A] Ω[A⁄k] := TensorProduct.mk A k Ω[A⁄k] 1
  let d : Derivation k A k :=
    (((a.comp l).restrictScalars A).comp j).compDer (KaehlerDifferential.D k A)
  refine ⟨d, ?_⟩
  by_contra! Hd
  have Hzero : d = 0 := Derivation.ext_of_adjoin_eq_top _ hg (by
    rintro _ ⟨i, rfl⟩
    exact Hd i)
  obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective z
  have hval : d (x : A) = a (l (P.cotangentComplex (Algebra.Extension.Cotangent.mk x))) := by
    rw [Algebra.Extension.cotangentComplex_mk]
    rfl
  change d (x : A) = a ((l.comp P.cotangentComplex) (Algebra.Extension.Cotangent.mk x)) at hval
  rw [hl, LinearMap.id_apply, Hzero] at hval
  exact ha hval.symm

private theorem transverse_vanishing_generators
    (k A ι : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.Smooth k A] (g : ι → A) (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (p : A →ₐ[k] k) (hp : ∀ j, p (g j) = 0) (hn : ∃ j, g j ≠ 0)
    (L : Type) [Field L] [Algebra k L] (e : A →ₐ[k] L) (he : ∀ j, e (g j) = 0) :
    letI : Algebra A L := e.toRingHom.toAlgebra
    ∃ (d : Derivation k A L) (c : ι → k), (∃ j, c j ≠ 0) ∧
      ∀ j, d (g j) = algebraMap k L (c j) := by
  letI : Algebra A k := p.toRingHom.toAlgebra
  letI : Algebra A L := e.toRingHom.toAlgebra
  haveI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq
    (R := k) (S := A) (A := k) fun t ↦ (p.commutes t).symm
  haveI : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq
    (R := k) (S := A) (A := L) fun t ↦ (e.commutes t).symm
  have H : e = (Algebra.ofId k L).comp p := AlgHom.ext_of_adjoin_eq_top hg (by
    rintro _ ⟨i, rfl⟩
    simp [he, hp])
  let a : k →ₗ[A] L :=
    { (Algebra.ofId k L).toLinearMap.toAddMonoidHom with
      map_smul' := fun t z ↦ by
        simp only [RingHom.id_apply, AlgHom.toLinearMap_apply, AddMonoidHom.coe_coe, Algebra.smul_def]
        change algebraMap k L (p t * z) = e t * algebraMap k L z
        rw [map_mul, congrFun (congrArg DFunLike.coe H) t]
        rfl }
  obtain ⟨d, hd⟩ := tangent_of_vanishing_generators k A ι g hg p hp hn
  exact ⟨a.compDer d, d ∘ g, hd, fun _ ↦ rfl⟩

section TensorDerivation

variable (k S A T L : Type)
    [CommRing k] [CommRing S] [CommRing A] [CommRing T] [CommRing L]
    [Algebra k S] [Algebra k A] [Algebra k T] [Algebra k L]
    [Algebra S T] [Algebra A T] [Algebra T L] [Algebra A L] [Algebra S L]
    [IsScalarTower k S T] [IsScalarTower k A T] [IsScalarTower k A L]
    [IsScalarTower A T L] [IsScalarTower S T L] [Algebra.IsPushout k S A T]

private noncomputable def tensorDerivation
    (d : Derivation k A L) : Derivation S T L :=
  ((d.liftKaehlerDifferential.liftBaseChange T).comp
    (tensorKaehlerEquiv k S A T).symm.toLinearMap).compDer (KaehlerDifferential.D S T)

private theorem tensorDerivation_algebraMap
    (d : Derivation k A L) (a : A) :
    tensorDerivation k S A T L d (algebraMap A T a) = d a := by
  change d.liftKaehlerDifferential.liftBaseChange T
    ((tensorKaehlerEquiv k S A T).symm (KaehlerDifferential.D S T (algebraMap A T a))) = _
  rw [show (tensorKaehlerEquiv k S A T).symm
      (KaehlerDifferential.D S T (algebraMap A T a)) = 1 ⊗ₜ[A] KaehlerDifferential.D k A a by
    apply (tensorKaehlerEquiv k S A T).injective
    rw [LinearEquiv.apply_symm_apply, tensorKaehlerEquiv_tmul_D, one_smul]]
  simp

end TensorDerivation

private theorem derivation_polynomial_extension
    (k ι L : Type) [Field k] [Field L] [Algebra k L]
    [Algebra (MvPolynomial ι k) L] [IsScalarTower k (MvPolynomial ι k) L]
    [Algebra.FormallySmooth (MvPolynomial ι k) L] [DecidableEq ι] (j : ι) :
    ∃ d : Derivation k L L, ∀ i,
      d (algebraMap (MvPolynomial ι k) L (MvPolynomial.X i)) =
        if i = j then 1 else 0 := by
  classical
  let P := MvPolynomial ι k
  let T := TrivSqZeroExt L L
  let x (i : ι) : T := ⟨algebraMap P L (MvPolynomial.X i), if i = j then 1 else 0⟩
  let a : P →ₐ[k] T := MvPolynomial.aeval x
  letI : Algebra P T := a.toRingHom.toAlgebra
  have ha : (TrivSqZeroExt.fstHom k L L).comp a = IsScalarTower.toAlgHom k P L := by
    apply MvPolynomial.algHom_ext
    intro i
    change (a (MvPolynomial.X i)).fst = algebraMap P L (MvPolynomial.X i)
    rw [show a (MvPolynomial.X i) = x i from MvPolynomial.aeval_X x i]
    rfl
  let π : T →ₐ[P] L :=
    { (TrivSqZeroExt.fstHom k L L).toRingHom with
      commutes' := fun t ↦ AlgHom.congr_fun ha t }
  have hs : Function.Surjective π := TrivSqZeroExt.fst_surjective
  have hn : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2, TrivSqZeroExt.kerIdeal_sq L L⟩
  let b : L →ₐ[P] T := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id P L) π hs hn
  have hb (y : L) : (b y).fst = y :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id P L) π hs hn y
  let d : Derivation k L L :=
    { toFun := fun y ↦ (b y).snd
      map_add' := fun y z ↦ by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun t y ↦ by
        change (b (t • y)).snd = t • (b y).snd
        rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply k P L, b.commutes]
        change (a (algebraMap k P t) * b y).snd = _
        rw [a.commutes, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          smul_zero, add_zero]
        exact (algebraMap_smul L t (b y).snd)
      map_one_eq_zero' := by simp
      leibniz' := fun y z ↦ by
        change (b (y * z)).snd = y * (b z).snd + z * (b y).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hb, hb, op_smul_eq_smul]
        rfl }
  refine ⟨d, fun i ↦ ?_⟩
  change (b (algebraMap P L (MvPolynomial.X i))).snd = _
  rw [b.commutes]
  change (a (MvPolynomial.X i)).snd = _
  rw [show a (MvPolynomial.X i) = x i from MvPolynomial.aeval_X x i]
  rfl

open nonZeroDivisors

private theorem smooth_after_inverting_nonzero
    (P B : Type) [CommRing P] [IsDomain P] [CommRing B]
    [Algebra P B] [Algebra.FinitePresentation P B]
    [Algebra.FormallySmooth (FractionRing P) (FractionRing P ⊗[P] B)] :
    ∃ d : P, d ≠ 0 ∧ Algebra.Smooth P (Localization.Away (algebraMap P B d)) := by
  let K := FractionRing P
  let C := K ⊗[P] B
  letI : Algebra B C := Algebra.TensorProduct.rightAlgebra
  haveI : IsLocalization (Algebra.algebraMapSubmonoid B P⁰) C := IsLocalization.tensorRight K P⁰
  haveI : Algebra.FormallySmooth P K := .of_isLocalization P⁰
  haveI : Algebra.FormallySmooth P C := .comp P K C
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal
    (Algebra.smoothLocus P B)ᶜ).mp Algebra.isOpen_smoothLocus.isClosed_compl
  have hcont : ∀ x : PrimeSpectrum C,
      PrimeSpectrum.comap (algebraMap B C) x ∈ Algebra.smoothLocus P B := by
    intro x
    let q := PrimeSpectrum.comap (algebraMap B C) x
    haveI : IsLocalization.AtPrime (Localization.AtPrime x.asIdeal) q.asIdeal :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (Algebra.algebraMapSubmonoid B P⁰) _ x.asIdeal
    haveI : Algebra.FormallySmooth C (Localization.AtPrime x.asIdeal) :=
      .of_isLocalization x.asIdeal.primeCompl
    haveI : Algebra.FormallySmooth P (Localization.AtPrime x.asIdeal) := .comp P C _
    change Algebra.FormallySmooth P (Localization.AtPrime q.asIdeal)
    let E : Localization.AtPrime x.asIdeal ≃ₐ[P] Localization.AtPrime q.asIdeal :=
      (IsLocalization.algEquiv q.asIdeal.primeCompl
        (Localization.AtPrime x.asIdeal) (Localization.AtPrime q.asIdeal)).restrictScalars P
    refine Algebra.FormallySmooth.of_equiv (R := P)
      (A := Localization.AtPrime x.asIdeal) (B := Localization.AtPrime q.asIdeal)
      { E.toRingEquiv with commutes' := ?_ }
    exact E.commutes
  have htop : I.map (algebraMap B C) = ⊤ := by
    apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
    rw [Ideal.map, PrimeSpectrum.zeroLocus_span, ← PrimeSpectrum.preimage_comap_zeroLocus, ← hI]
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (hcont x)
  have hunit : IsLocalization.mk' C (1 : B) (1 : Algebra.algebraMapSubmonoid B P⁰) ∈
      I.map (algebraMap B C) := by
    rw [htop]
    trivial
  rw [IsLocalization.mk'_mem_map_algebraMap_iff] at hunit
  obtain ⟨_, ⟨d, hd, rfl⟩, hdI⟩ := hunit
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
  apply Algebra.basicOpen_subset_smoothLocus_iff_smooth.mp
  intro x hx
  by_contra hn
  have hmem : x ∈ PrimeSpectrum.zeroLocus (I : Set B) := hI ▸ hn
  exact hx (hmem (by simpa using hdI))

open scoped BigOperators

private theorem exists_eval_ne_zero_all
    (k ι J : Type) [Field k] [Infinite k] [Fintype J]
    (d : J → MvPolynomial ι k) (hd : ∀ j, d j ≠ 0) :
    ∃ c : ι → k, ∀ j, MvPolynomial.eval c (d j) ≠ 0 := by
  classical
  let D : MvPolynomial ι k := ∏ j, d j
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd j
  have H : ∃ c : ι → k, MvPolynomial.eval c D ≠ 0 := by
    by_contra! H
    exact hD (MvPolynomial.funext fun c ↦ (H c).trans (map_zero _).symm)
  obtain ⟨c, hc⟩ := H
  refine ⟨c, fun j ↦ ?_⟩
  unfold D at hc
  rw [map_prod] at hc
  exact Finset.prod_ne_zero_iff.mp hc j (Finset.mem_univ j)

set_option synthInstance.maxHeartbeats 65000 in
set_option maxHeartbeats 1000000 in
private theorem generic_principal_smooth
    (k A ι : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [Fintype ι] (g : ι → A)
    (transverse : ∀ (L : Type) [Field L] [Algebra k L] (e : A →ₐ[k] L),
      (∀ j, e (g j) = 0) →
      letI : Algebra A L := e.toRingHom.toAlgebra
      ∃ (d : Derivation k A L) (c : ι → k), (∃ j, c j ≠ 0) ∧
        ∀ j, d (g j) = algebraMap k L (c j)) :
    let P := MvPolynomial ι k
    let K := FractionRing P
    let h : K ⊗[k] A := ∑ j, (algebraMap P K (MvPolynomial.X j)) ⊗ₜ[k] g j
    Algebra.FormallySmooth K ((K ⊗[k] A) ⧸ Ideal.span {h}) := by
  classical
  dsimp only
  let P := MvPolynomial ι k
  let K := FractionRing P
  let T := K ⊗[k] A
  let t (j : ι) : K := algebraMap P K (MvPolynomial.X j)
  let h : T := ∑ j, t j ⊗ₜ[k] g j
  change Algebra.FormallySmooth K (T ⧸ Ideal.span {h})
  apply formallySmooth_principal_quotient K T h
  let B := T ⧸ Ideal.span {h}
  intro m hm
  letI : CommRing B := Ideal.Quotient.commRing _
  letI : m.IsTwoSided := ⟨fun b ha ↦ mul_comm b _ ▸ m.smul_mem b ha⟩
  let L := B ⧸ m
  letI : Field L := Ideal.Quotient.field m
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra P T := ((algebraMap K T).comp (algebraMap P K)).toAlgebra
  letI : Algebra A B := Ideal.Quotient.algebra A
  letI : Algebra P B := Ideal.Quotient.algebra P
  letI : Algebra T L := Ideal.Quotient.algebra T
  letI : Algebra A L := Ideal.Quotient.algebra A
  letI : Algebra P L := Ideal.Quotient.algebra P
  haveI : IsScalarTower A T L := IsScalarTower.of_algebraMap_eq
    (R := A) (S := T) (A := L) fun _ ↦ rfl
  haveI : IsScalarTower k T L := IsScalarTower.of_algebraMap_eq
    (R := k) (S := T) (A := L) fun _ ↦ rfl
  haveI : IsScalarTower K T L := IsScalarTower.of_algebraMap_eq
    (R := K) (S := T) (A := L) fun _ ↦ rfl
  haveI : IsScalarTower k A L := IsScalarTower.to₁₂₄ k A T L
  letI : SMul P K := (inferInstance : Algebra P K).toSMul
  letI : SMul K L := (inferInstance : Algebra K L).toSMul
  letI : SMul P L := (inferInstance : Algebra P L).toSMul
  haveI : IsScalarTower P K L := IsScalarTower.of_algebraMap_eq
    (R := P) (S := K) (A := L) fun _ ↦ rfl
  haveI : IsScalarTower k K L := IsScalarTower.to₁₂₄ k K T L
  haveI : IsScalarTower k P L := IsScalarTower.to₁₂₄ k P K L
  let e : A →ₐ[k] L := IsScalarTower.toAlgHom k A L
  have he (a : A) : e a = algebraMap T L (algebraMap A T a) := rfl
  have ht (j : ι) : t j ⊗ₜ[k] g j =
      algebraMap K T (t j) * algebraMap A T (g j) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.right_algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  haveI : IsScalarTower A T L := IsScalarTower.of_algebraMap_eq
    (R := A) (S := T) (A := L) fun _ ↦ rfl
  by_cases hz : ∀ j, e (g j) = 0
  · obtain ⟨d, c, ⟨j, hj⟩, hc⟩ := transverse L e hz
    let d0 : Derivation k A L := d
    let D := tensorDerivation k K A T L d0
    refine ⟨D, ?_⟩
    have H : D h = algebraMap P L (∑ i, MvPolynomial.X i * MvPolynomial.C (c i)) := by
      change D (∑ i, t i ⊗ₜ[k] g i) = _
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ht, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
      have HD : D (algebraMap A T (g i)) = d0 (g i) :=
        tensorDerivation_algebraMap k K A T L d0 (g i)
      rw [HD, show d0 (g i) = d (g i) from rfl, hc, Algebra.smul_def, map_mul]
      rw [← IsScalarTower.algebraMap_apply K T L, ← IsScalarTower.algebraMap_apply P K L]
      rw [MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply k P L]
    rw [H]
    have hinj : Function.Injective (algebraMap P L) :=
      (algebraMap K L).injective.comp (IsFractionRing.injective P K)
    apply (map_ne_zero_iff _ hinj).mpr
    intro eq
    let m := Finsupp.single j (1 : ℕ)
    have Hc : (∑ i, MvPolynomial.coeff m
        (MvPolynomial.X i * MvPolynomial.C (c i))) = 0 := by
      exact (MvPolynomial.coeff_sum Finset.univ _ m).symm.trans
        ((congrArg (MvPolynomial.coeff m) eq).trans (MvPolynomial.coeff_zero m))
    have Hother (i : ι) (hi : i ≠ j) : MvPolynomial.coeff m
        (MvPolynomial.X i * MvPolynomial.C (c i)) = 0 := by
      have hne : m ≠ Finsupp.single i (1 : ℕ) := by
        intro hji
        have Hji := congrFun (congrArg DFunLike.coe hji) i
        simpa [m, Finsupp.single_apply, hi] using Hji
      rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_neg hne.symm, mul_zero]
    have HS := Finset.sum_eq_single (s := Finset.univ)
      (f := fun i ↦ MvPolynomial.coeff m (MvPolynomial.X i * MvPolynomial.C (c i)))
      j (fun i _ hi ↦ Hother i hi) (fun h ↦ (h (Finset.mem_univ j)).elim)
    rw [HS] at Hc
    exact hj (by simpa [m, mul_comm (MvPolynomial.X _), MvPolynomial.coeff_C_mul] using Hc)
  · push_neg at hz
    obtain ⟨j, hj⟩ := hz
    haveI : Algebra.FormallySmooth P K := .of_isLocalization P⁰
    haveI : Algebra.FormallySmooth K L := Algebra.FormallySmooth.of_perfectField
    haveI : Algebra.FormallySmooth P L := .comp P K L
    obtain ⟨d, hd⟩ := derivation_polynomial_extension k ι L j
    let dK := d.compAlgebraMap K
    let dT := d.compAlgebraMap T
    haveI : Algebra.IsPushout k A K T := (inferInstance : Algebra.IsPushout k K A T).symm
    let D := (tensorDerivation k A K T L dK).restrictScalars k - dT
    have hD (x : K) : D (algebraMap K T x) = 0 := by
      change tensorDerivation k A K T L dK (algebraMap K T x) -
        d (algebraMap T L (algebraMap K T x)) = 0
      rw [tensorDerivation_algebraMap, ← IsScalarTower.algebraMap_apply K T L]
      exact sub_self _
    let DK : Derivation K T L :=
      Derivation.mk'
        { toFun := D
          map_add' := map_add D
          map_smul' := fun s x ↦ by
            change D (s • x) = s • D x
            rw [Algebra.smul_def s x, D.leibniz, hD, smul_zero, add_zero,
              algebraMap_smul T s (D x)] }
        D.leibniz
    refine ⟨DK, ?_⟩
    have hh : algebraMap T L h = 0 := by
      change algebraMap B L (Ideal.Quotient.mk (Ideal.span {h}) h) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h)), map_zero]
    change (tensorDerivation k A K T L dK).restrictScalars k h -
      d (algebraMap T L h) ≠ 0
    rw [hh, map_zero, sub_zero, Derivation.restrictScalars_apply]
    have He : tensorDerivation k A K T L dK h = e (g j) := by
      change tensorDerivation k A K T L dK (∑ i, t i ⊗ₜ[k] g i) = _
      rw [map_sum, Finset.sum_eq_single j]
      · rw [ht, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add,
          tensorDerivation_algebraMap]
        change algebraMap A T (g j) • d (algebraMap K L (algebraMap P K (MvPolynomial.X j))) = _
        rw [← IsScalarTower.algebraMap_apply P K L, hd, if_pos rfl]
        change algebraMap T L (algebraMap A T (g j)) * 1 = _
        rw [mul_one, he]
      · intro i _ hi
        rw [ht, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add,
          tensorDerivation_algebraMap]
        change algebraMap A T (g i) • d (algebraMap K L (algebraMap P K (MvPolynomial.X i))) = 0
        rw [← IsScalarTower.algebraMap_apply P K L, hd, if_neg hi, smul_zero]
      · simp
    rwa [He]

set_option maxHeartbeats 1200000 in
private theorem smooth_specialization
    (k A ι : Type) [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [Fintype ι] (g : ι → A)
    (gen : let P := MvPolynomial ι k
      let K := FractionRing P
      let h : K ⊗[k] A := ∑ j, (algebraMap P K (MvPolynomial.X j)) ⊗ₜ[k] g j
      Algebra.FormallySmooth K ((K ⊗[k] A) ⧸ Ideal.span {h})) :
    ∃ d : MvPolynomial ι k, d ≠ 0 ∧ ∀ c : ι → k,
      MvPolynomial.eval c d ≠ 0 →
      Algebra.Smooth k (A ⧸ Ideal.span {∑ j, c j • g j}) := by
  classical
  let P := MvPolynomial ι k
  let K := FractionRing (MvPolynomial ι k)
  letI : Field K := by dsimp [K]; infer_instance
  letI : Algebra P K := by dsimp [P, K]; infer_instance
  let u : P ⊗[k] A := ∑ j, MvPolynomial.X j ⊗ₜ[k] g j
  let B := (P ⊗[k] A) ⧸ Ideal.span {u}
  letI : CommRing B := Ideal.Quotient.commRing _
  letI : Algebra P B := Ideal.Quotient.algebra P
  haveI : Algebra.FinitePresentation (P ⊗[k] A) B :=
    Algebra.FinitePresentation.quotient ⟨{u}, by simp⟩
  haveI : Algebra.FinitePresentation P B := .trans P (P ⊗[k] A) B
  haveI : Algebra.FormallySmooth K (K ⊗[P] B) := by
    let E := Algebra.tensorQuotientTensorEquiv K u
    have h : Algebra.TensorProduct.rTensor A (Algebra.ofId P K) u =
        ∑ j, (algebraMap P K (MvPolynomial.X j)) ⊗ₜ[k] g j := by
      simp [u]
    haveI : Algebra.FormallySmooth K ((K ⊗[k] A) ⧸ Ideal.span
        {Algebra.TensorProduct.rTensor A (Algebra.ofId P K) u}) := by
      rw [h]
      exact gen
    exact .of_equiv E.symm
  obtain ⟨d, hd, hs⟩ := smooth_after_inverting_nonzero P B
  refine ⟨d, hd, fun c hc ↦ ?_⟩
  letI : Algebra P k := (MvPolynomial.eval c).toAlgebra
  haveI : IsScalarTower k P k := IsScalarTower.of_algebraMap_eq
    (R := k) (S := P) (A := k) fun z ↦ by
      change z = MvPolynomial.eval c (MvPolynomial.C z)
      simp
  let v := algebraMap P B d
  let C := k ⊗[P] B
  let E := IsLocalization.Away.tensorProductEquivTMulRight P k v (Localization.Away v)
  haveI : Algebra.Smooth k (k ⊗[P] Localization.Away v) := inferInstance
  haveI : Algebra.Smooth k (Localization.Away ((1 : k) ⊗ₜ[P] v)) := .of_equiv E
  have he : IsUnit ((1 : k) ⊗ₜ[P] v : C) := by
    have heq : (1 : k) ⊗ₜ[P] v = MvPolynomial.eval c d ⊗ₜ[P] (1 : B) := by
      let inc : B →ₐ[P] C := Algebra.TensorProduct.includeRight
      exact inc.commutes (show P from d)
    rw [heq]
    exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap k C)
  have H : Submonoid.powers ((1 : k) ⊗ₜ[P] v : C) ≤ IsUnit.submonoid C := by
    rintro z ⟨n, rfl⟩
    exact he.pow n
  let E' := (IsLocalization.atUnits C (Submonoid.powers ((1 : k) ⊗ₜ[P] v : C))
    (S := Localization.Away ((1 : k) ⊗ₜ[P] v : C)) H).restrictScalars k
  haveI : Algebra.Smooth k C := .of_equiv E'.symm
  let E'' := (Algebra.tensorQuotientTensorEquiv k u).trans
    (Ideal.quotientEquivAlg _ _ (Algebra.TensorProduct.lid k A) rfl)
  have hs' : Algebra.Smooth k (A ⧸ Ideal.map (Algebra.TensorProduct.lid k A).toRingHom
      (Ideal.span {Algebra.TensorProduct.rTensor A (Algebra.ofId P k) u})) := .of_equiv E''
  have hideal : Ideal.map (Algebra.TensorProduct.lid k A).toRingHom
      (Ideal.span {Algebra.TensorProduct.rTensor A (Algebra.ofId P k) u}) =
      Ideal.span {∑ j, c j • g j} := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    change (Algebra.TensorProduct.lid k A) ((Algebra.TensorProduct.rTensor A (Algebra.ofId P k)) u) = _
    dsimp only [u]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change MvPolynomial.eval c (MvPolynomial.X j) • g j = c j • g j
    rw [MvPolynomial.eval_X]
  rw [← hideal]
  exact hs'

section SmoothComponents

open Polynomial

private theorem smooth_generic_idempotent_descends
    (R S : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S]
    [Algebra R S] [Algebra.Smooth R S] (v : S ⊗[R] FractionRing R)
    (hv : IsIdempotentElem v) :
    ∃ e : S, algebraMap S (S ⊗[R] FractionRing R) e = v := by
  let K := FractionRing R
  let T := S ⊗[R] K
  have hint : IsIntegral S v := by
    refine ⟨X ^ 2 - X, monic_X_pow_sub (lt_of_le_of_lt degree_X_le (by decide)), ?_⟩
    simpa [pow_two] using sub_eq_zero.mpr hv.eq
  let z : integralClosure S T := ⟨v, hint⟩
  obtain ⟨u, hu⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := R) (S := S) (B := K)).2 z
  rw [← show ((TensorProduct.toIntegralClosure R S K u : integralClosure S T) : T) = v from
    congrArg Subtype.val hu]
  change ∃ e : S, algebraMap S T e =
    Algebra.TensorProduct.map (AlgHom.id R S) (integralClosure R K).val u
  clear hu
  induction u with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add u w ihu ihw =>
    obtain ⟨x, hx⟩ := ihu
    obtain ⟨y, hy⟩ := ihw
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
  | tmul x y =>
    obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := K)).mp y.property
    refine ⟨r • x, ?_⟩
    change (r • x) ⊗ₜ[R] (1 : K) = x ⊗ₜ[R] (y : K)
    rw [← hr, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']


private theorem etale_zero_divisor_idempotent
    (R S : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (a b : S) (hab : a * b = 0) :
    ∃ e : S, IsIdempotentElem e ∧ e * a = a ∧ e * b = 0 := by
  classical
  let K := FractionRing R
  let T := S ⊗[R] K
  letI : Algebra K T := Algebra.TensorProduct.rightAlgebra
  haveI : Algebra.Etale K T := .of_equiv (Algebra.TensorProduct.commRight R K S)
  haveI : IsReduced T := Algebra.FormallyUnramified.isReduced_of_field K T
  haveI : Module.Finite K T := Algebra.FormallyUnramified.finite_of_free K T
  haveI : IsArtinianRing T := IsArtinianRing.of_finite K T
  let E := IsArtinianRing.equivPi T
  let i := algebraMap S T
  let v : ∀ m : MaximalSpectrum T, T ⧸ m.asIdeal :=
    fun m ↦ if E (i a) m = 0 then 0 else 1
  let w := E.symm v
  have hw : IsIdempotentElem w := by
    change w * w = w
    apply E.injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    funext m
    change v m * v m = v m
    dsimp only [v]
    split <;> simp
  obtain ⟨e, he⟩ := smooth_generic_idempotent_descends R S w hw
  have hi : Function.Injective i :=
    Algebra.TensorProduct.includeLeft_injective (S := R) (IsFractionRing.injective R K)
  refine ⟨e, ?_, ?_, ?_⟩
  · change e * e = e
    apply hi
    rw [map_mul, he]
    exact hw.eq
  · apply hi
    apply E.injective
    rw [map_mul, he, map_mul, AlgEquiv.apply_symm_apply]
    funext m
    change v m * E (i a) m = E (i a) m
    dsimp only [v]
    split <;> simp_all
  · apply hi
    apply E.injective
    rw [map_mul, he, map_mul, map_zero, map_zero, AlgEquiv.apply_symm_apply]
    funext m
    change v m * E (i b) m = 0
    haveI := m.isMaximal
    have H : E (i a) m * E (i b) m = 0 := by
      have H := congrFun (congrArg E (congrArg i hab)) m
      simpa only [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply] using H
    dsimp only [v]
    split_ifs with h
    · simp
    · rw [one_mul]
      exact (mul_eq_zero.mp H).resolve_left h

private theorem atPrime_domain_of_idempotents (S : Type) [CommRing S]
    (q : Ideal S) [q.IsPrime]
    (H : ∀ a b : S, a * b = 0 → ∃ e : S, IsIdempotentElem e ∧ e * a = a ∧ e * b = 0) :
    IsDomain (Localization.AtPrime q) := by
  let L := Localization.AtPrime q
  let φ := algebraMap S L
  haveI : NoZeroDivisors L := ⟨fun {x y} hxy ↦ by
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl x
    obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl y
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hxy
    obtain ⟨u, hu⟩ := hxy
    obtain ⟨e, he, ha, hb⟩ := H (u * a) b (by simpa only [mul_assoc] using hu)
    have hb' : φ e * φ b = 0 := by rw [← map_mul, hb, map_zero]
    have ha' : (1 - φ e) * φ (u * a) = 0 := by
      rw [sub_mul, one_mul, ← map_mul, ha, sub_self]
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (φ e) with h | h
    · right
      have hb'' : φ b = 0 := (h.smul_eq_zero (x := φ b)).mp hb'
      rw [IsLocalization.mk'_eq_iff_eq_mul, show algebraMap S L b = 0 from hb'', zero_mul]
    · left
      have ha'' : φ (u * a) = 0 := (h.smul_eq_zero (x := φ (u * a))).mp ha'
      rw [IsLocalization.mk'_eq_zero_iff]
      obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists q.primeCompl L).mp
        (ha''.trans (map_zero φ).symm)
      exact ⟨v * u, by simpa only [Submonoid.coe_mul, mul_assoc, mul_zero] using hv⟩⟩
  exact NoZeroDivisors.to_isDomain L

private theorem smooth_atPrime_domain (k A : Type) [Field k] [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] (p : Ideal A) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) := by
  obtain ⟨f, hf, n, alg, htower, hE⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  let S := Localization.Away f
  letI : Algebra (MvPolynomial (Fin n) k) S := alg
  letI : Algebra.IsStandardEtale (MvPolynomial (Fin n) k) S := hE
  let q := p.map (algebraMap A S)
  have hd : Disjoint (Submonoid.powers f : Set A) (p : Set A) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hf
  haveI : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) _ _ ‹_› hd
  have hq : q.comap (algebraMap A S) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers f) S ‹p.IsPrime› hd
  let L := Localization.AtPrime q
  haveI : IsDomain L := atPrime_domain_of_idempotents S q
    (etale_zero_divisor_idempotent (MvPolynomial (Fin n) k) S)
  haveI hloc : IsLocalization.AtPrime L (q.comap (algebraMap A S)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (.powers f) _ q
  have hcompl : (q.comap (algebraMap A S)).primeCompl = p.primeCompl := by
    ext x
    change (x ∉ q.comap (algebraMap A S)) ↔ x ∉ p
    rw [hq]
  haveI : IsLocalization p.primeCompl L := hcompl ▸ hloc
  let e := IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) L
  exact e.toRingEquiv.toMulEquiv.isDomain _

private theorem smooth_reduced (k A : Type) [Field k] [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] : IsReduced A := by
  apply isReduced_ofLocalizationMaximal
  intro p hp
  haveI := hp.isPrime
  haveI := smooth_atPrime_domain k A p
  infer_instance

end SmoothComponents

open AlgebraicGeometry CategoryTheory
open HomogeneousLocalization
open OMA.S_mo_224760

private theorem projective_comp_closed {X Y : Scheme}
    (f : X ⟶ complexBase) (i : Y ⟶ X) [IsClosedImmersion i]
    (hf : IsProjectiveOverComplex f) : IsProjectiveOverComplex (i ≫ f) := by
  obtain ⟨n, j, hj, he⟩ := hf
  letI := hj
  exact ⟨n, i ≫ j, inferInstance, by rw [Category.assoc, he]⟩

private theorem compactSpace_of_projective {X : Scheme} (f : X ⟶ complexBase)
    (hf : IsProjectiveOverComplex f) : CompactSpace X := by
  obtain ⟨n, j, hj, _⟩ := hf
  letI := hj
  let A := MvPolynomial (Fin (n + 1)) ℂ
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  letI : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  haveI : IsScalarTower ℂ (𝒜 0) A := IsScalarTower.of_algebraMap_eq (R := ℂ) (S := ↥(𝒜 0)) (A := A) fun _ ↦ rfl
  haveI : Algebra.FiniteType (𝒜 0) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ (𝒜 0) A
  haveI : CompactSpace (projectiveSpace n) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero 𝒜)
  exact QuasiCompact.compactSpace_of_compactSpace j

private abbrev projectiveGrading (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

noncomputable local instance (n : ℕ) : GradedAlgebra (projectiveGrading n) :=
  MvPolynomial.gradedAlgebra

set_option maxHeartbeats 500000 in
private theorem variables_generate_over_degree_zero (n : ℕ) :
    Algebra.adjoin (projectiveGrading n 0)
      (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)) = ⊤ := by
  let R := MvPolynomial (Fin (n + 1)) ℂ
  let G := projectiveGrading n
  haveI : IsScalarTower ℂ (G 0) R := IsScalarTower.of_algebraMap_eq
    (R := ℂ) (S := ↥(G 0)) (A := R) fun _ ↦ rfl
  change Algebra.adjoin (G 0) _ = ⊤
  apply top_le_iff.mp
  change (⊤ : Subalgebra ℂ R) ≤ (Algebra.adjoin (G 0)
    (Set.range (MvPolynomial.X : Fin (n + 1) → R))).restrictScalars ℂ
  rw [← MvPolynomial.adjoin_range_X]
  exact Algebra.adjoin_le fun _ hx ↦ Algebra.subset_adjoin hx

set_option maxHeartbeats 500000 in
private theorem projective_variable_opens_cover (n : ℕ) :
    ⨆ i : Fin (n + 1), Proj.basicOpen (projectiveGrading n) (MvPolynomial.X i) = ⊤ := by
  exact Proj.iSup_basicOpen_eq_top' (projectiveGrading n) MvPolynomial.X
    (fun i ↦ ⟨1, MvPolynomial.isHomogeneous_X ℂ i⟩) (variables_generate_over_degree_zero n)

private abbrev chartRing (n : ℕ) (i : Fin (n + 1)) :=
  HomogeneousLocalization.Away (projectiveGrading n) (MvPolynomial.X i)

private noncomputable def coordinateRatio (n : ℕ) (i j : Fin (n + 1)) : chartRing n i :=
  HomogeneousLocalization.Away.mk (projectiveGrading n) (MvPolynomial.isHomogeneous_X ℂ i)
    1 (MvPolynomial.X j) (by simpa using MvPolynomial.isHomogeneous_X ℂ j)

private theorem coordinateRatio_self (n : ℕ) (i : Fin (n + 1)) :
    coordinateRatio n i i = 1 := by
  apply HomogeneousLocalization.val_injective
  let x : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X i
  let d : Submonoid.powers x := ⟨x ^ 1, 1, rfl⟩
  simp only [coordinateRatio, Away.val_mk, HomogeneousLocalization.val_one]
  change (Localization.mk x d : Localization.Away x) = 1
  rw [Localization.mk_eq_mk']
  have hd : (d : MvPolynomial (Fin (n + 1)) ℂ) = x := pow_one _
  exact (congrArg (fun r ↦ IsLocalization.mk' (Localization.Away x) r d) hd).symm ▸
    IsLocalization.mk'_self' (Localization.Away x) (x := d)

set_option maxHeartbeats 500000 in
private theorem coordinateRatios_generate (n : ℕ) (i : Fin (n + 1)) :
    Algebra.adjoin (projectiveGrading n 0) (Set.range (coordinateRatio n i)) = ⊤ := by
  classical
  let G := projectiveGrading n
  letI : GradedAlgebra G := MvPolynomial.gradedAlgebra
  let x : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hf : x i ∈ G 1 := MvPolynomial.isHomogeneous_X ℂ i
  let hx (j : Fin (n + 1)) : x j ∈ G 1 := MvPolynomial.isHomogeneous_X ℂ j
  apply top_le_iff.mp
  rw [← Away.adjoin_mk_prod_pow_eq_top hf _ x (variables_generate_over_degree_zero n) (fun _ ↦ 1) hx]
  apply Algebra.adjoin_le
  rintro _ ⟨a, m, hm, -, rfl⟩
  have hs : ∑ j, m j = a := by simpa using hm
  have heq : Away.mk G hf a (∏ j, x j ^ m j)
      (hm ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ ↦ hx j) =
      ∏ j, coordinateRatio n i j ^ m j := by
    apply (show Function.Injective (algebraMap (chartRing n i) (Localization.Away (x i)))
      from val_injective _)
    have hv (j : Fin (n + 1)) :
        (coordinateRatio n i j).val = Localization.mk (x j)
          (⟨x i ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (x i)) := rfl
    have hw : (Away.mk G hf a (∏ j, x j ^ m j)
        (hm ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ ↦ hx j)).val =
        Localization.mk (∏ j, x j ^ m j)
          (⟨x i ^ a, ⟨a, rfl⟩⟩ : Submonoid.powers (x i)) := rfl
    rw [map_prod]
    simp only [map_pow]
    change (Away.mk G hf a (∏ j, x j ^ m j)
      (hm ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ ↦ hx j)).val =
        ∏ j, (coordinateRatio n i j).val ^ m j
    simp only [hw, hv, Localization.mk_pow, Localization.mk_prod]
    apply congrArg (fun d : Submonoid.powers (x i) ↦ Localization.mk (∏ j, x j ^ m j) d)
    apply Subtype.ext
    simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, ← pow_mul, one_mul,
      Finset.prod_pow_eq_pow_sum, hs]
  rw [heq]
  apply prod_mem
  intro j hj
  exact pow_mem (Algebra.subset_adjoin (Set.mem_range_self j)) (m j)

private theorem degreeZero_surjective (n : ℕ) :
    Function.Surjective (algebraMap ℂ (projectiveGrading n 0)) := by
  intro z
  have hz := z.property
  change (z : MvPolynomial (Fin (n + 1)) ℂ) ∈
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0 at hz
  rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hz
  obtain ⟨c, hc⟩ := hz
  exact ⟨c, Subtype.ext hc⟩

noncomputable local instance chartAlgebra (n : ℕ) (i : Fin (n + 1)) :
    Algebra ℂ (chartRing n i) :=
  ((algebraMap (projectiveGrading n 0) (chartRing n i)).comp
    (algebraMap ℂ (projectiveGrading n 0))).toAlgebra

private theorem coordinateRatios_generate_complex (n : ℕ) (i : Fin (n + 1)) :
    Algebra.adjoin ℂ (Set.range (coordinateRatio n i)) = ⊤ := by
  let G := projectiveGrading n
  let A := chartRing n i
  let S : Subalgebra ℂ A := Algebra.adjoin ℂ (Set.range (coordinateRatio n i))
  have hs : ∀ x : A, x ∈ Algebra.adjoin (G 0) (Set.range (coordinateRatio n i)) := by
    intro x
    change x ∈ Algebra.adjoin (projectiveGrading n 0) _
    rw [coordinateRatios_generate]
    trivial
  apply eq_top_iff.mpr
  intro x _
  refine Algebra.adjoin_induction (fun y hy ↦ Algebra.subset_adjoin hy)
    (fun y ↦ ?_) (fun x y _ _ ↦ S.add_mem) (fun x y _ _ ↦ S.mul_mem) (hs x)
  obtain ⟨c, rfl⟩ := degreeZero_surjective n y
  exact S.algebraMap_mem c

private noncomputable def projectiveChartMap (n : ℕ) (i : Fin (n + 1)) :
    Spec (.of (chartRing n i)) ⟶ projectiveSpace n :=
  Proj.awayι (projectiveGrading n) _ (MvPolynomial.isHomogeneous_X ℂ i) Nat.one_pos

private theorem projectiveChartMap_toBase (n : ℕ) (i : Fin (n + 1)) :
    projectiveChartMap n i ≫ projectiveSpaceToBase n =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing n i))) := by
  have H : projectiveChartMap n i ≫ Proj.toSpecZero (projectiveGrading n) = _ :=
    Proj.awayι_toSpecZero (projectiveGrading n) _ (MvPolynomial.isHomogeneous_X ℂ i) Nat.one_pos
  change projectiveChartMap n i ≫ (Proj.toSpecZero (projectiveGrading n) ≫ _) = _
  rw [← Category.assoc, H, ← Spec.map_comp]
  rfl

private noncomputable def chartOpen {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n) (i : Fin (n + 1)) :
    X.Opens := j ⁻¹ᵁ Proj.basicOpen (projectiveGrading n) (MvPolynomial.X i)

private theorem chartOpen_affine {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n)
    [IsClosedImmersion j] (i : Fin (n + 1)) : IsAffineOpen (chartOpen n j i) :=
  (Proj.isAffineOpen_basicOpen (projectiveGrading n) _ (MvPolynomial.isHomogeneous_X ℂ i)
    Nat.one_pos).preimage j

private noncomputable def chartRingMap {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n)
    (i : Fin (n + 1)) : CommRingCat.of (chartRing n i) ⟶ Γ(X, chartOpen n j i) :=
  Proj.awayToSection (projectiveGrading n) (MvPolynomial.X i) ≫ j.app _

private theorem chartRingMap_surjective {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n)
    [IsClosedImmersion j] (i : Fin (n + 1)) : Function.Surjective (chartRingMap n j i) := by
  have h₁ := j.app_surjective _ (Proj.isAffineOpen_basicOpen (projectiveGrading n) _
    (MvPolynomial.isHomogeneous_X ℂ i) Nat.one_pos)
  have h₂ := (ConcreteCategory.bijective_of_isIso
    (Proj.basicOpenIsoAway (projectiveGrading n) _ (MvPolynomial.isHomogeneous_X ℂ i)
      Nat.one_pos).hom).surjective
  exact h₁.comp h₂

set_option maxHeartbeats 800000 in
private theorem chartRingMap_square {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n)
    [IsClosedImmersion j] (i : Fin (n + 1)) :
    Spec.map (chartRingMap n j i) ≫ projectiveChartMap n i =
      (chartOpen_affine n j i).fromSpec ≫ j := by
  let V := Proj.basicOpen (projectiveGrading n) (MvPolynomial.X i)
  let U := chartOpen n j i
  let φ : CommRingCat.of (chartRing n i) ⟶ Γ(projectiveSpace n, V) :=
    Proj.awayToSection (projectiveGrading n) (MvPolynomial.X i)
  let ψ : Γ(projectiveSpace n, V) ⟶ Γ(X, U) := j.app V
  let e := Proj.basicOpenIsoSpec (projectiveGrading n) _ (MvPolynomial.isHomogeneous_X ℂ i)
    Nat.one_pos
  have H : U.toSpecΓ ≫ Spec.map (φ ≫ ψ) = (j ∣_ V) ≫ e.hom := by
    rw [Spec.map_comp]
    refine (Category.assoc U.toSpecΓ (Spec.map ψ) (Spec.map φ)).symm.trans ?_
    refine Eq.trans ?_ (Category.assoc (j ∣_ V) V.toSpecΓ (Spec.map φ))
    exact congrArg (fun m : U.toScheme ⟶ Spec Γ(projectiveSpace n, V) ↦ m ≫ Spec.map φ)
      (Scheme.Opens.toSpecΓ_naturality j V)
  refine (cancel_epi (chartOpen_affine n j i).isoSpec.hom).mp ?_
  change U.toSpecΓ ≫ Spec.map (φ ≫ ψ) ≫ e.inv ≫ V.ι = _
  rw [IsAffineOpen.isoSpec_hom_fromSpec_assoc]
  refine (Category.assoc U.toSpecΓ (Spec.map (φ ≫ ψ)) (e.inv ≫ V.ι)).symm.trans ?_
  refine (congrArg (fun m : U.toScheme ⟶ Spec (.of (chartRing n i)) ↦ m ≫ e.inv ≫ V.ι) H).trans ?_
  refine (Category.assoc (j ∣_ V) e.hom (e.inv ≫ V.ι)).trans ?_
  refine (congrArg (fun m : V.toScheme ⟶ projectiveSpace n ↦ (j ∣_ V) ≫ m)
    (e.hom_inv_id_assoc V.ι)).trans ?_
  exact morphismRestrict_ι j V

noncomputable local instance subchartAlgebra {X : Scheme} (n : ℕ)
    (j : X ⟶ projectiveSpace n) (i : Fin (n + 1)) : Algebra ℂ Γ(X, chartOpen n j i) :=
  ((chartRingMap n j i).hom.comp (algebraMap ℂ (chartRing n i))).toAlgebra

private theorem subchart_toBase {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n)
    [IsClosedImmersion j] (i : Fin (n + 1)) :
    (chartOpen_affine n j i).fromSpec ≫ j ≫ projectiveSpaceToBase n =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ Γ(X, chartOpen n j i))) := by
  rw [← Category.assoc, ← chartRingMap_square n j i, Category.assoc,
    projectiveChartMap_toBase, ← Spec.map_comp]
  rfl

private noncomputable def subchartRingAlgHom {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n)
    (i : Fin (n + 1)) : chartRing n i →ₐ[ℂ] Γ(X, chartOpen n j i) :=
  { (chartRingMap n j i).hom with commutes' := fun _ ↦ rfl }

private theorem subchart_smooth {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n)
    [IsClosedImmersion j] [Smooth (j ≫ projectiveSpaceToBase n)] (i : Fin (n + 1)) :
    Algebra.Smooth ℂ Γ(X, chartOpen n j i) := by
  have H : Smooth ((chartOpen_affine n j i).fromSpec ≫ j ≫ projectiveSpaceToBase n) :=
    inferInstance
  rw [subchart_toBase, HasRingHomProperty.Spec_iff (P := @Smooth)] at H
  exact RingHom.smooth_algebraMap.mp H

private noncomputable def subchartCoordinate {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n)
    (i l : Fin (n + 1)) : Γ(X, chartOpen n j i) :=
  subchartRingAlgHom n j i (coordinateRatio n i l)

private theorem subchartCoordinates_generate {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n)
    [IsClosedImmersion j] (i : Fin (n + 1)) :
    Algebra.adjoin ℂ (Set.range (subchartCoordinate n j i)) = ⊤ := by
  rw [show Set.range (subchartCoordinate n j i) =
      subchartRingAlgHom n j i '' Set.range (coordinateRatio n i) by
        exact Set.range_comp (subchartRingAlgHom n j i) (coordinateRatio n i),
    Algebra.adjoin_image, coordinateRatios_generate_complex, Algebra.map_top]
  exact (AlgHom.range_eq_top _).mpr (chartRingMap_surjective n j i)

private noncomputable def hyperplaneOpen (n : ℕ) (ℓ : MvPolynomial (Fin (n + 1)) ℂ) :
    (projectiveSpace n).Opens :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ℓ

set_option maxHeartbeats 800000 in
private theorem mvPolynomial_maximal_height (k : Type) [Field k] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsMaximal] : P.height = n := by
  induction n with
  | zero =>
    let e : MvPolynomial (Fin 0) k ≃+* k := MvPolynomial.isEmptyRingEquiv k (Fin 0)
    rw [← e.height_map P]
    let Q : Ideal k := P.map e
    change Q.height = 0
    have hQ : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e (p := P)
    rw [(Ideal.eq_bot_or_top Q).resolve_right hQ.ne_top, Ideal.height_bot]
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let Q : Ideal (Polynomial (MvPolynomial (Fin n) k)) := P.map e
    haveI : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e (p := P)
    let q := Q.comap Polynomial.C
    haveI : q.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    haveI : Q.LiesOver q := ⟨rfl⟩
    rw [← e.height_map P]
    change Q.height = _
    rw [Polynomial.height_eq_height_add_one q Q, ih q, Nat.cast_succ]

private theorem finiteType_maximal_height (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (p : Ideal A) [p.IsMaximal] :
    (p.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  letI : Algebra R A := g.toRingHom.toAlgebra
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hinj
  haveI : Algebra.IsIntegral R A := ⟨hint⟩
  let F := PrimeSpectrum.comap (algebraMap R A)
  have h (q : Ideal A) [q.IsMaximal] : q.height = n := by
    let a : PrimeSpectrum A := ⟨q, Ideal.IsMaximal.isPrime inferInstance⟩
    have hm : StrictMono F := fun u v huv ↦ Ideal.IsIntegral.comap_lt_comap huv
    have hd (u : PrimeSpectrum A) (v : PrimeSpectrum R) (huv : v < F u) :
        ∃ w, w < u ∧ F w = v := by
      letI : u.asIdeal.LiesOver (F u).asIdeal := ⟨rfl⟩
      obtain ⟨w, hw, hwp, hwo⟩ := u.asIdeal.exists_ideal_lt_liesOver_of_lt
        (p := v.asIdeal) (q := (F u).asIdeal) huv
      exact ⟨⟨w, hwp⟩, hw, PrimeSpectrum.ext hwo.over.symm⟩
    have H := Order.height_eq_of_strictMono F hm hd a
    rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at H
    letI : (F a).asIdeal.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
    exact H.trans (mvPolynomial_maximal_height k n _)
  apply le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsMaximal.ne_top ‹_›))
  rw [ringKrullDim_le_iff_isMaximal_height_le]
  intro q hq
  rw [h p, h q]

private theorem finiteType_affine_closedPoint_dimension (k A : Type) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (x : Spec (.of A))
    (hx : IsClosed ({x} : Set (Spec (.of A)))) :
    (Order.coheight x : WithBot ℕ∞) = ringKrullDim A := by
  haveI : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  rw [← idealHeight_eq_coheight]
  exact finiteType_maximal_height k A x.asIdeal

private theorem affine_chart_closed_coheight {X : Scheme} [IsIntegral X]
    (f : X ⟶ complexBase) [LocallyOfFiniteType f] {R : CommRingCat}
    (u : Spec R ⟶ X) [IsOpenImmersion u] (x : Spec R)
    (hx : IsClosed ({u x} : Set X)) :
    (Order.coheight (u x) : WithBot ℕ∞) = ringKrullDim R := by
  haveI : Nonempty (Spec R) := ⟨x⟩
  haveI : IsDomain R := (affine_isIntegral_iff R).mp (isIntegral_of_isOpenImmersion u)
  let φ := (Spec.preimage (u ≫ f)).hom
  letI : Algebra ℂ R := φ.toAlgebra
  have H : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φ)) := by
    change LocallyOfFiniteType (Spec.map (Spec.preimage (u ≫ f)))
    rw [Spec.map_preimage]
    infer_instance
  haveI : Algebra.FiniteType ℂ R := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp H
  rw [coheight_eq_of_isOpenImmersion u]
  apply finiteType_affine_closedPoint_dimension ℂ R x
  have he : u ⁻¹' ({u x} : Set X) = {x} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact u.isOpenEmbedding.injective.eq_iff
  rw [← he]
  exact hx.preimage u.continuous

private theorem scheme_closed_coheight_eq_of_finiteType {X : Scheme} [IsIntegral X]
    (f : X ⟶ complexBase) [LocallyOfFiniteType f] (x y : X)
    (hx : IsClosed ({x} : Set X)) (hy : IsClosed ({y} : Set X)) :
    (Order.coheight x : WithBot ℕ∞) = Order.coheight y := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨R, u, hu, ⟨hxu, _⟩⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨S, v, hv, ⟨hyv, _⟩⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show y ∈ (⊤ : X.Opens) from trivial)
  have ho : IsOpen (Set.range u ∩ Set.range v) :=
    u.isOpenEmbedding.isOpen_range.inter v.isOpenEmbedding.isOpen_range
  obtain ⟨z, ⟨hzu, hzv⟩, hz⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter u.isOpenEmbedding.isOpen_range v.isOpenEmbedding.isOpen_range
      ⟨x, hxu⟩ ⟨y, hyv⟩) ho.isLocallyClosed
  obtain ⟨x', rfl⟩ := hxu
  obtain ⟨y', rfl⟩ := hyv
  obtain ⟨z', rfl⟩ := hzu
  obtain ⟨w, hw⟩ := hzv
  calc
    _ = ringKrullDim R := affine_chart_closed_coheight f u x' hx
    _ = (Order.coheight (u z') : WithBot ℕ∞) := (affine_chart_closed_coheight f u z' hz).symm
    _ = ringKrullDim S := by
      rw [← hw]
      exact affine_chart_closed_coheight f v w (hw ▸ hz)
    _ = _ := (affine_chart_closed_coheight f v y' hy).symm

private theorem scheme_closed_coheight_eq_dimension {X : Scheme} [IsIntegral X]
    (f : X ⟶ complexBase) [LocallyOfFiniteType f] (x : X) (hx : IsClosed ({x} : Set X)) :
    (Order.coheight x : WithBot ℕ∞) = topologicalKrullDim X := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso
    (irreducibleSetEquivPoints (α := X)), Order.krullDim_eq_iSup_coheight]
  apply le_antisymm (le_iSup (fun y : X ↦ (Order.coheight y : WithBot ℕ∞)) x)
  apply iSup_le
  intro y
  obtain ⟨z, hz, hclosed⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty y).closure isClosed_closure.isLocallyClosed
  have hzy : z ≤ y := specializes_iff_mem_closure.mpr hz
  rw [scheme_closed_coheight_eq_of_finiteType f x z hx hclosed]
  exact WithBot.coe_le_coe.mpr (Order.coheight_anti hzy)

private theorem eq_irreducibleComponents_at_local_domain {R : Type} [CommRing R]
    (x : PrimeSpectrum R) [IsDomain (Localization.AtPrime x.asIdeal)]
    {C D : Set (PrimeSpectrum R)} (hC : C ∈ irreducibleComponents (PrimeSpectrum R))
    (hD : D ∈ irreducibleComponents (PrimeSpectrum R)) (hxC : x ∈ C) (hxD : x ∈ D) :
    C = D := by
  let F := IsLocalization.AtPrime.primeSpectrumOrderIso (Localization.AtPrime x.asIdeal) x.asIdeal
  let a := F ⊥
  have H (T : Set (PrimeSpectrum R)) (hT : T ∈ irreducibleComponents (PrimeSpectrum R))
      (hxT : x ∈ T) : T = PrimeSpectrum.zeroLocus (a.1.asIdeal : Set R) := by
    let q := PrimeSpectrum.vanishingIdeal T
    have hq : q ∈ minimalPrimes R := by
      rw [PrimeSpectrum.vanishingIdeal_mem_minimalPrimes,
        (isClosed_of_mem_irreducibleComponents T hT).closure_eq]
      exact hT
    let b : Set.Iic x := ⟨⟨q, hq.isPrime⟩, fun r hr ↦ ((PrimeSpectrum.mem_vanishingIdeal T r).mp hr) x hxT⟩
    have hab : a ≤ b := by
      apply F.symm.le_iff_le.mp
      change F.symm (F ⊥) ≤ F.symm b
      rw [OrderIso.symm_apply_apply]
      exact bot_le
    have hq' : a.1.asIdeal = q :=
      ((IsMinimalPrime.iff_minimal q).mp hq).eq_of_le a.1.isPrime hab
    rw [hq', PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      (isClosed_of_mem_irreducibleComponents T hT).closure_eq]
  exact (H C hC hxC).trans (H D hD hxD).symm

private theorem smooth_scheme_component_unique {Y : Scheme} (f : Y ⟶ complexBase)
    [Smooth f] {C D : Set Y} (hC : C ∈ irreducibleComponents Y)
    (hD : D ∈ irreducibleComponents Y) (y : Y) (hyC : y ∈ C) (hyD : y ∈ D) :
    C = D := by
  obtain ⟨R, u, hu, ⟨h, _⟩⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show y ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨x, rfl⟩ := h
  let φ := (Spec.preimage (u ≫ f)).hom
  letI : Algebra ℂ R := φ.toAlgebra
  have H : Smooth (Spec.map (CommRingCat.ofHom φ)) := by
    change Smooth (Spec.map (Spec.preimage (u ≫ f)))
    rw [Spec.map_preimage]
    infer_instance
  haveI : Algebra.Smooth ℂ R := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp H
  haveI : x.asIdeal.IsPrime := x.isPrime
  haveI : IsDomain (Localization.AtPrime x.asIdeal) := smooth_atPrime_domain ℂ R x.asIdeal
  have hC' := preimage_mem_irreducibleComponents hC u.isOpenEmbedding ⟨_, hyC, x, rfl⟩
  have hD' := preimage_mem_irreducibleComponents hD u.isOpenEmbedding ⟨_, hyD, x, rfl⟩
  have eq := eq_irreducibleComponents_at_local_domain x hC' hD' hyC hyD
  have H (T : Set Y) (hT : T ∈ irreducibleComponents Y) (hxT : u x ∈ T) :
      closure (u '' (u ⁻¹' T)) = T :=
    closure_image_preimage_of_isPreirreducible u u.isOpenEmbedding.isOpenMap T
      ⟨x, hxT⟩ hT.1.2 (isClosed_of_mem_irreducibleComponents T hT)
  rw [← H C hC hyC, ← H D hD hyD, eq]

private theorem smooth_scheme_reduced {Y : Scheme} (f : Y ⟶ complexBase) [Smooth f] :
    IsReduced Y := by
  let C := Y.openCoverOfIsOpenCover (fun U : Y.affineOpens ↦ U.1)
    (iSup_affineOpens_eq_top Y)
  apply (IsReduced.iff_of_openCover Y C).mpr
  intro i
  haveI : IsAffine (C.X i) := i.2
  let R := Γ(C.X i, ⊤)
  let u : Spec R ⟶ Y := (C.X i).isoSpec.inv ≫ C.f i
  haveI : IsOpenImmersion u := by dsimp [u]; infer_instance
  have hIso : IsReduced (Spec R) → IsReduced (C.X i) := fun h ↦
    isReduced_of_isOpenImmersion (C.X i).isoSpec.hom
  apply hIso
  let φ := (Spec.preimage (u ≫ f)).hom
  letI : Algebra ℂ R := φ.toAlgebra
  have H : Smooth (Spec.map (CommRingCat.ofHom φ)) := by
    change Smooth (Spec.map (Spec.preimage (u ≫ f)))
    rw [Spec.map_preimage]
    infer_instance
  haveI : Algebra.Smooth ℂ R := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp H
  exact (affine_isReduced_iff R).mpr (smooth_reduced ℂ R)

private theorem smooth_component_through_point {Y : Scheme} [CompactSpace Y]
    (f : Y ⟶ complexBase) [Smooth f] (p : complexBase ⟶ Y) :
    ∃ (Z : Scheme) (s : Z ⟶ Y) (r : complexBase ⟶ Z),
      IsIntegral Z ∧ IsOpenImmersion s ∧ IsClosedImmersion s ∧ Smooth (s ≫ f) ∧ r ≫ s = p := by
  let a : complexBase := ⟨⊥, Ideal.bot_prime⟩
  let C := irreducibleComponent (p a)
  have hC : C ∈ irreducibleComponents Y := irreducibleComponent_mem_irreducibleComponents _
  letI : IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  have heq : C = (⋃₀ (irreducibleComponents Y \ {C}))ᶜ := by
    ext x
    constructor
    · intro hx hx'
      obtain ⟨D, hD, hxD⟩ := Set.mem_sUnion.mp hx'
      exact hD.2 (Set.mem_singleton_iff.mpr
        (smooth_scheme_component_unique f hD.1 hC x hxD hx))
    · intro hx
      by_contra hx'
      exact hx (Set.mem_sUnion_of_mem mem_irreducibleComponent
        ⟨irreducibleComponent_mem_irreducibleComponents x, fun h ↦
          hx' ((Set.mem_singleton_iff.mp h) ▸ mem_irreducibleComponent)⟩)
  have ho : IsOpen C := by
    rw [heq, Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun D hD ↦ isClosed_of_mem_irreducibleComponents D hD.1
  let U : Y.Opens := ⟨C, ho⟩
  have hsub : Set.range p ⊆ Set.range U.ι := by
    rintro _ ⟨b, rfl⟩
    rw [Subsingleton.elim b a, U.range_ι]
    exact mem_irreducibleComponent
  haveI : IsReduced Y := smooth_scheme_reduced f
  haveI : IrreducibleSpace U := isIrreducible_iff_irreducibleSpace.mp hC.1
  exact ⟨U, U.ι, IsOpenImmersion.lift U.ι p hsub,
    isIntegral_of_irreducibleSpace_of_isReduced _, inferInstance,
    IsClosedImmersion.of_isPreimmersion U.ι (by rw [U.range_ι]; exact isClosed_of_mem_irreducibleComponents C hC),
    inferInstance, IsOpenImmersion.lift_fac U.ι p hsub⟩

open TopologicalSpace


private noncomputable def chartForm (n : ℕ) (i : Fin (n + 1)) :
    (projectiveGrading n 1) →ₗ[ℂ] chartRing n i where
  toFun l := Away.mk (projectiveGrading n) (MvPolynomial.isHomogeneous_X ℂ i) 1 l
    (by simpa using l.property)
  map_add' u v := by
    apply HomogeneousLocalization.val_injective
    erw [HomogeneousLocalization.val_add]
    let d : Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) :=
      ⟨MvPolynomial.X i ^ 1, 1, rfl⟩
    change Localization.mk ((u : MvPolynomial (Fin (n + 1)) ℂ) + v) d =
      Localization.mk (u : MvPolynomial (Fin (n + 1)) ℂ) d + Localization.mk (v : MvPolynomial (Fin (n + 1)) ℂ) d
    exact (Localization.add_mk_self _ _ _).symm
  map_smul' c u := by
    apply HomogeneousLocalization.val_injective
    simp only [RingHom.id_apply]
    have hval (x : chartRing n i) :
        (@SMul.smul ℂ (chartRing n i) (chartAlgebra n i).toSMul c x).val =
          (algebraMap ℂ (chartRing n i) c).val * x.val := by
      exact (congrArg (fun y : chartRing n i ↦ y.val) (Algebra.smul_def c x)).trans
        (HomogeneousLocalization.val_mul _ _)
    refine Eq.trans ?_ (hval _).symm
    let d : Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) :=
      ⟨MvPolynomial.X i ^ 1, 1, rfl⟩
    change Localization.mk (c • (u : MvPolynomial (Fin (n + 1)) ℂ)) d =
      Localization.mk (MvPolynomial.C c) 1 * Localization.mk _ d
    rw [Localization.mk_mul, one_mul, MvPolynomial.smul_eq_C_mul]

private noncomputable def throughPointForm (n : ℕ) (k : Fin (n + 1))
    (a c : Fin (n + 1) → ℂ) : projectiveGrading n 1 :=
  ∑ t, c t • ((⟨MvPolynomial.X t, MvPolynomial.isHomogeneous_X ℂ t⟩ :
    projectiveGrading n 1) - a t • ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X ℂ k⟩)

private theorem throughPointForm_chart {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n)
    (i k : Fin (n + 1)) (a c : Fin (n + 1) → ℂ) :
    subchartRingAlgHom n j i (chartForm n i (throughPointForm n k a c)) =
      ∑ t, c t • (subchartCoordinate n j i t - a t • subchartCoordinate n j i k) := by
  simp only [throughPointForm, map_sum, LinearMap.map_smul, AlgHom.map_smul_of_tower, map_sub]
  rfl

private theorem projectiveChartMap_form_open (n : ℕ) (i : Fin (n + 1))
    (l : projectiveGrading n 1) :
    projectiveChartMap n i ⁻¹ᵁ Proj.basicOpen (projectiveGrading n) l.1 =
      PrimeSpectrum.basicOpen (chartForm n i l) := by
  have H := Proj.awayι_preimage_basicOpen (projectiveGrading n)
    (MvPolynomial.isHomogeneous_X ℂ i) Nat.one_pos l.property Nat.one_pos
  refine H.trans (congrArg (fun t : chartRing n i ↦ PrimeSpectrum.basicOpen t) ?_)
  apply HomogeneousLocalization.val_injective
  let d : Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) :=
    ⟨MvPolynomial.X i ^ 1, 1, rfl⟩
  change Localization.mk ((l : MvPolynomial (Fin (n + 1)) ℂ) ^ 1) d =
    Localization.mk (l : MvPolynomial (Fin (n + 1)) ℂ) d
  rw [pow_one]

private theorem subchart_form_open {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n)
    [IsClosedImmersion j] (i : Fin (n + 1)) (l : projectiveGrading n 1) :
    ((chartOpen_affine n j i).fromSpec ≫ j) ⁻¹ᵁ Proj.basicOpen (projectiveGrading n) l.1 =
      PrimeSpectrum.basicOpen (subchartRingAlgHom n j i (chartForm n i l)) := by
  rw [← chartRingMap_square, Scheme.Hom.comp_preimage, projectiveChartMap_form_open]
  exact PrimeSpectrum.comap_basicOpen (chartRingMap n j i).hom (chartForm n i l)

private theorem subchart_cover {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n) :
    (⨆ i, chartOpen n j i) = ⊤ := by
  simp only [chartOpen]
  rw [← Scheme.Hom.preimage_iSup, projective_variable_opens_cover, Scheme.Hom.preimage_top]

private theorem exists_subchart_point {X : Scheme} (n : ℕ) (j : X ⟶ projectiveSpace n)
    [IsClosedImmersion j] (p : complexBase ⟶ X)
    (hp : p ≫ j ≫ projectiveSpaceToBase n = 𝟙 _) :
    ∃ (k : Fin (n + 1)) (e : Γ(X, chartOpen n j k) →ₐ[ℂ] ℂ),
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (chartOpen_affine n j k).fromSpec = p := by
  let x : complexBase := ⟨⊥, Ideal.bot_prime⟩
  obtain ⟨k, hk⟩ : ∃ k, p x ∈ chartOpen n j k := by
    have H : p x ∈ (⨆ k, chartOpen n j k) := by rw [subchart_cover]; trivial
    simpa only [TopologicalSpace.Opens.mem_iSup] using H
  let b := (chartOpen_affine n j k).fromSpec
  have hb : Set.range p ⊆ Set.range b := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y x, IsAffineOpen.range_fromSpec]
    exact hk
  let g := IsOpenImmersion.lift b p hb
  have hg : g ≫ b = p := IsOpenImmersion.lift_fac b p hb
  have h : Spec.preimage g ∘ algebraMap ℂ Γ(X, chartOpen n j k) = id := by
    have H : CommRingCat.ofHom (algebraMap ℂ Γ(X, chartOpen n j k)) ≫
        Spec.preimage g = 𝟙 (CommRingCat.of ℂ) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, ← subchart_toBase, ← Category.assoc,
        ← Category.assoc, hg, Category.assoc, hp, Spec.map_id]
    funext t
    exact congrArg (fun m : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ ↦ m t) H
  let e : Γ(X, chartOpen n j k) →ₐ[ℂ] ℂ :=
    { (Spec.preimage g).hom with commutes' := congrFun h }
  refine ⟨k, e, ?_⟩
  change Spec.map (Spec.preimage g) ≫ b = p
  rw [Spec.map_preimage, hg]


private theorem exists_vanishing_rational_evaluation (k A L ι : Type)
    [Field k] [CommRing A] [Field L] [Algebra k A] [Algebra k L]
    (g : ι → A) (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (e : A →ₐ[k] L) (he : ∀ j, e (g j) = 0) :
    ∃ p : A →ₐ[k] k, ∀ j, p (g j) = 0 := by
  let E := AlgEquiv.ofInjectiveField (Algebra.ofId k L)
  have H : ∀ a, e a ∈ (Algebra.ofId k L).range := by
    have HH : Algebra.adjoin k (Set.range g) ≤ (Algebra.ofId k L).range.comap e := by
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      change e (g i) ∈ (Algebra.ofId k L).range
      rw [he i]
      exact Subalgebra.zero_mem _
    intro a
    rw [hg] at HH
    exact HH (by simp)
  refine ⟨E.symm.toAlgHom.comp (e.codRestrict _ H), ?_⟩
  intro j
  apply E.injective
  apply Subtype.ext
  change ((E (E.symm ⟨e (g j), H _⟩) : (Algebra.ofId k L).range) : L) = _
  rw [AlgEquiv.apply_symm_apply, map_zero]
  exact he j

private theorem adjoin_coordinate_differences (k A ι : Type) [Field k] [CommRing A]
    [Algebra k A] (u : ι → A) (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (i j : ι) (hui : u i = 1) (a : ι → k) (hai : a i ≠ 0) :
    Algebra.adjoin k (Set.range fun t ↦ u t - a t • u j) = ⊤ := by
  let g t := u t - a t • u j
  let S := Algebra.adjoin k (Set.range g)
  have hg (t : ι) : g t ∈ S := Algebra.subset_adjoin (Set.mem_range_self t)
  have hj : u j ∈ S := by
    have H := S.smul_mem (S.sub_mem S.one_mem (hg i)) (a i)⁻¹
    change (a i)⁻¹ • (1 - (u i - a i • u j)) ∈ S at H
    rwa [hui, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hai, one_smul] at H
  change S = ⊤
  apply top_unique
  rw [← hu]
  apply Algebra.adjoin_le
  rintro _ ⟨t, rfl⟩
  have H := S.add_mem (hg t) (S.smul_mem hj (a t))
  rwa [show g t + a t • u j = u t from sub_add_cancel _ _] at H

set_option maxHeartbeats 1200000 in
private theorem smooth_coordinate_difference_specializations
    (k A ι : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [Fintype ι]
    (u : ι → A) (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (i j : ι) (hui : u i = 1) (a : ι → k)
    (domain : Nontrivial A → IsDomain A) :
    ∃ d : MvPolynomial ι k, d ≠ 0 ∧ ∀ c : ι → k,
      MvPolynomial.eval c d ≠ 0 →
      Algebra.Smooth k (A ⧸ Ideal.span {∑ t, c t • (u t - a t • u j)}) := by
  classical
  let g (t : ι) := u t - a t • u j
  by_cases hn : ∃ t, g t ≠ 0
  · haveI : Nontrivial A := let ⟨t, ht⟩ := hn; ⟨⟨g t, 0, ht⟩⟩
    haveI : IsDomain A := domain inferInstance
    apply smooth_specialization k A ι g
    apply generic_principal_smooth k A ι g
    intro L hL hL' e he
    have hai : a i ≠ 0 := by
      intro h
      have hh := he i
      simp [g, hui, h] at hh
    have hg := adjoin_coordinate_differences k A ι u hu i j hui a hai
    obtain ⟨p, hp⟩ := exists_vanishing_rational_evaluation k A L ι g hg e he
    exact transverse_vanishing_generators k A ι g hg p hp hn L e he
  · push_neg at hn
    refine ⟨1, one_ne_zero, fun c _ ↦ ?_⟩
    have H : (∑ t, c t • (u t - a t • u j)) = 0 := by
      change (∑ t, c t • g t) = 0
      simp [hn]
    rw [H, Ideal.span_singleton_zero]
    exact Algebra.Smooth.of_equiv (AlgEquiv.quotientBot k A).symm

private theorem exists_eval_ne_zero_all_with_sum
    (k A ι J : Type) [Field k] [Infinite k] [AddCommGroup A] [Module k A]
    [Fintype ι] [Fintype J]
    (g : ι → A) (hg : ∃ t, g t ≠ 0)
    (d : J → MvPolynomial ι k) (hd : ∀ j, d j ≠ 0) :
    ∃ c : ι → k, (∀ j, MvPolynomial.eval c (d j) ≠ 0) ∧ (∑ t, c t • g t) ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := hg
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero k ht
  let D : MvPolynomial ι k := ∑ j, MvPolynomial.C (l (g j)) * MvPolynomial.X j
  have H (c : ι → k) : MvPolynomial.eval c D = l (∑ j, c j • g j) := by
    simp [D, mul_comm]
  have hD : D ≠ 0 := by
    intro h
    have HH := H (fun j ↦ if j = t then 1 else 0)
    rw [h, map_zero, Finset.sum_eq_single t] at HH
    · exact hl (by simpa using HH.symm)
    · intro b _ hb
      simp [hb]
    · simp
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_all k ι (Option J) (fun j ↦ j.elim D d) (by
    intro j
    cases j
    · exact hD
    · exact hd _)
  refine ⟨c, fun j ↦ hc (some j), fun h ↦ hc none ?_⟩
  change MvPolynomial.eval c D = 0
  rw [H, h, map_zero]

private theorem closedSection_ideal_eq {X : Scheme} (T : Closeds X)
    (U : X.affineOpens) (h : Γ(X, U)) (hr : IsReduced (Γ(X, U) ⧸ Ideal.span {h}))
    (hT : (show Set (PrimeSpectrum Γ(X, U)) from U.2.fromSpec ⁻¹' (T : Set X)) = ((PrimeSpectrum.basicOpen h : Opens (PrimeSpectrum Γ(X, U))) : Set (PrimeSpectrum Γ(X, U)))ᶜ) :
    (Scheme.IdealSheafData.vanishingIdeal T).ideal U = Ideal.span {h} := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  change U.2.fromSpec ⁻¹' (T : Set X) = _ at hT
  change PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (T : Set X)) = _
  erw [hT, PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl,
    ← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  exact ((Ideal.isRadical_iff_quotient_reduced _).mpr hr).radical

private theorem closedSection_smooth {X : Scheme} (f : X ⟶ complexBase)
    (I : X.IdealSheafData) {J : Type} (U : J → X.affineOpens)
    (hU : (⨆ i, (U i).1) = ⊤)
    (A : ∀ i, Algebra ℂ Γ(X, U i))
    (hA : ∀ i, Spec.map (CommRingCat.ofHom (@algebraMap ℂ Γ(X, U i) _ _ (A i))) =
      (U i).2.fromSpec ≫ f)
    (hs : ∀ i, letI := A i; Algebra.Smooth ℂ (Γ(X, U i) ⧸ I.ideal (U i))) :
    Smooth (I.subschemeι ≫ f) := by
  let C : I.subscheme.OpenCover :=
    { I₀ := J
      X := fun i ↦ Spec (.of (Γ(X, U i) ⧸ I.ideal (U i)))
      f := fun i ↦ I.subschemeCover.f (U i)
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨?_, fun i ↦ I.subschemeCover.openCover.map_prop (U i)⟩
        intro x
        have hx : x ∈ (⨆ i, I.subschemeι ⁻¹ᵁ (U i).1) := by
          rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
          trivial
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
        exact ⟨i, (I.opensRange_subschemeCover_map (U i)).ge hi⟩ }
  haveI (i : C.I₀) : IsAffine (C.X i) := by dsimp [C]; infer_instance
  apply HasRingHomProperty.of_source_openCover (P := @Smooth) C
  intro i
  apply (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp
  letI := A i
  haveI := hs i
  change Smooth (I.subschemeCover.f (U i) ≫ I.subschemeι ≫ f)
  erw [← Category.assoc, I.subschemeCover_map_subschemeι, I.glueDataObjι_ι,
    Category.assoc, ← hA i, ← Spec.map_comp]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (hs i)

private theorem quotient_coheight_pos {A : Type} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) [I.IsPrincipal] (x : PrimeSpectrum (A ⧸ I))
    (hx : 1 < (x.asIdeal.comap (Ideal.Quotient.mk I)).height) :
    0 < Order.coheight (show Spec (.of (A ⧸ I)) from x) := by
  let p := x.asIdeal.comap (Ideal.Quotient.mk I)
  haveI : p.IsPrime := x.isPrime.comap _
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (show I ≤ p by
    rw [← (Ideal.mk_ker (I := I))]; exact Ideal.comap_mono bot_le)
  haveI := hq.isPrime
  have hq' : q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I q hq
  have hlt : q < p := lt_of_le_of_ne hqp (fun h ↦ (not_lt_of_ge hq') (h ▸ hx))
  let m := Ideal.Quotient.mk I
  have hm := Ideal.Quotient.mk_surjective (I := I)
  have hIq : RingHom.ker m ≤ q := (Ideal.mk_ker (I := I)).symm ▸ hq.1.2
  have heq : (q.map m).comap m = q := by
    rw [Ideal.comap_map_of_surjective _ hm]; exact sup_eq_left.mpr hIq
  haveI : (q.map m).IsPrime := Ideal.map_isPrime_of_surjective hm hIq
  let y : PrimeSpectrum (A ⧸ I) := ⟨q.map m, inferInstance⟩
  have hxy : (show Spec (.of (A ⧸ I)) from x) < (show Spec (.of (A ⧸ I)) from y) := by
    have h' : y < x := lt_of_le_of_ne (Ideal.map_le_iff_le_comap.mpr hqp)
      (fun h ↦ hlt.ne (heq.symm.trans (congrArg (Ideal.comap m)
        (congrArg PrimeSpectrum.asIdeal h))))
    rw [lt_iff_le_not_ge] at h' ⊢
    exact ⟨(PrimeSpectrum.le_iff_specializes _ _).mp h'.1,
      fun hn ↦ h'.2 ((PrimeSpectrum.le_iff_specializes _ _).mpr hn)⟩
  exact Order.coheight_pos.mpr fun h ↦ hxy.not_ge (h hxy.le)

set_option maxHeartbeats 1800000 in
private theorem hyperplane_component
    (X : Scheme) (f : X ⟶ complexBase)
    [IsIntegral X] [Smooth f] (hproj : IsProjectiveOverComplex f)
    (hdim : 1 < topologicalKrullDim X)
    (p : complexBase ⟶ X) (hp : p ≫ f = 𝟙 complexBase) :
    ∃ (n : ℕ) (j : X ⟶ projectiveSpace n)
      (ℓ : MvPolynomial (Fin (n + 1)) ℂ)
      (Z : Scheme) (s : Z ⟶ X) (r : complexBase ⟶ Z),
      IsClosedImmersion j ∧ j ≫ projectiveSpaceToBase n = f ∧
      ℓ.IsHomogeneous 1 ∧
      IsIntegral Z ∧ IsClosedImmersion s ∧ Smooth (s ≫ f) ∧
      0 < topologicalKrullDim Z ∧ r ≫ s = p ∧
      Set.range s ≠ Set.univ ∧
      Set.range s ⊆ j ⁻¹' ((hyperplaneOpen n ℓ : Set (projectiveSpace n))ᶜ) := by
  classical
  obtain ⟨n, j, hj, rfl⟩ := hproj
  letI := hj
  let f := j ≫ projectiveSpaceToBase n
  let U (i : Fin (n + 1)) : X.affineOpens :=
    ⟨chartOpen n j i, chartOpen_affine n j i⟩
  let b (i : Fin (n + 1)) : Spec Γ(X, U i) ⟶ X := (U i).2.fromSpec
  haveI (i : Fin (n + 1)) : IsOpenImmersion (b i) := (U i).2.isOpenImmersion_fromSpec
  let u (i : Fin (n + 1)) := subchartCoordinate n j i
  have hu (i) : Algebra.adjoin ℂ (Set.range (u i)) = ⊤ :=
    subchartCoordinates_generate n j i
  have huu (i) : u i i = 1 := by
    change subchartRingAlgHom n j i (coordinateRatio n i i) = 1
    rw [coordinateRatio_self, map_one]
  have hdom (i) (hn : Nontrivial Γ(X, U i)) : IsDomain Γ(X, U i) := by
    haveI : Nonempty (Spec Γ(X, U i)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr hn
    exact (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion (b i))
  obtain ⟨k, e, he⟩ := exists_subchart_point n j p hp
  let a (t : Fin (n + 1)) : ℂ := e (u k t)
  have ha : a k = 1 := by
    change e (u k k) = 1
    rw [huu, map_one]
  let g (i t : Fin (n + 1)) : Γ(X, U i) := u i t - a t • u i k
  have hge (t) : e (g k t) = 0 := by
    change e (u k t - a t • u k k) = 0
    rw [huu, map_sub, AlgHom.map_smul_of_tower, map_one]
    simp [a]
  let x₀ : complexBase := ⟨⊥, Ideal.bot_prime⟩
  let x : Spec Γ(X, U k) := Spec.map (CommRingCat.ofHom e.toRingHom) x₀
  haveI : Nontrivial Γ(X, U k) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨x⟩
  have hbx : b k x = p x₀ := by
    change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b k) x₀ = _
    exact congrArg (fun m : complexBase ⟶ X ↦ m x₀) he
  haveI : IsSeparated (projectiveSpaceToBase n) := by
    unfold projectiveSpaceToBase
    infer_instance
  haveI : IsClosedImmersion (p ≫ f) := by
    change IsClosedImmersion (p ≫ j ≫ projectiveSpaceToBase n)
    rw [hp]
    infer_instance
  haveI : IsClosedImmersion p := IsClosedImmersion.of_comp p f
  have hpclosed : IsClosed ({p x₀} : Set X) := by
    have H : Set.range p = {p x₀} := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        rw [Subsingleton.elim y x₀]
        exact Set.mem_singleton _
      · intro hz
        rw [Set.mem_singleton_iff.mp hz]
        exact Set.mem_range_self x₀
    rw [← H]
    exact p.isClosedEmbedding.isClosed_range
  have hheight : 1 < x.asIdeal.height := by
    rw [idealHeight_eq_coheight, ← coheight_eq_of_isOpenImmersion (b k), hbx]
    apply WithBot.coe_lt_coe.mp
    change (1 : WithBot ℕ∞) < (Order.coheight (p x₀) : WithBot ℕ∞)
    rw [scheme_closed_coheight_eq_dimension f _ hpclosed]
    exact hdim
  have hg : ∃ t, g k t ≠ 0 := by
    by_contra! hz
    have hadj := adjoin_coordinate_differences ℂ _ (Fin (n + 1)) (u k)
      (hu k) k k (huu k) a (by rw [ha]; exact one_ne_zero)
    change Algebra.adjoin ℂ (Set.range (g k)) = ⊤ at hadj
    have hle : Algebra.adjoin ℂ (Set.range (g k)) ≤ ⊥ := by
      apply Algebra.adjoin_le
      rintro _ ⟨t, rfl⟩
      rw [hz]
      exact Subalgebra.zero_mem _
    rw [hadj] at hle
    have hex : x.asIdeal = ⊥ := by
      apply eq_bot_iff.mpr
      intro v hv
      obtain ⟨z, rfl⟩ := Algebra.mem_bot.mp (hle (show v ∈ (⊤ : Subalgebra ℂ Γ(X, U k)) from trivial))
      change e (algebraMap ℂ Γ(X, U k) z) ∈ (⊥ : Ideal ℂ) at hv
      have hz₀ : z = 0 := (e.commutes z).symm.trans (Ideal.mem_bot.mp hv)
      subst z
      exact Ideal.mem_bot.mpr (map_zero (algebraMap ℂ Γ(X, U k)))
    rw [hex, Ideal.height_bot] at hheight
    exact (not_lt_of_ge zero_le_one) hheight
  have hpoly (i : Fin (n + 1)) :
      ∃ d : MvPolynomial (Fin (n + 1)) ℂ, d ≠ 0 ∧
        ∀ c : Fin (n + 1) → ℂ, MvPolynomial.eval c d ≠ 0 →
          Algebra.Smooth ℂ (Γ(X, U i) ⧸ Ideal.span {∑ t, c t • g i t}) := by
    letI := subchart_smooth n j i
    exact smooth_coordinate_difference_specializations ℂ _ _ (u i) (hu i) i k
      (huu i) a (hdom i)
  choose d hd hs using hpoly
  obtain ⟨c, hc, hnonzero⟩ :=
    exists_eval_ne_zero_all_with_sum ℂ _ _ _ (g k) hg d hd
  let l := throughPointForm n k a c
  let h (i : Fin (n + 1)) : Γ(X, U i) := ∑ t, c t • g i t
  have hh (i) : subchartRingAlgHom n j i (chartForm n i l) = h i :=
    throughPointForm_chart n j i k a c
  let T : Closeds X :=
    ⟨j ⁻¹' ((hyperplaneOpen n l.1 : Set (projectiveSpace n))ᶜ),
      (hyperplaneOpen n l.1).2.isClosed_compl.preimage j.continuous⟩
  have hT (i) : (show Set (PrimeSpectrum Γ(X, U i)) from b i ⁻¹' (T : Set X)) =
      ((PrimeSpectrum.basicOpen (h i) : Opens (PrimeSpectrum Γ(X, U i))) :
        Set (PrimeSpectrum Γ(X, U i)))ᶜ := by
    have H := subchart_form_open n j i l
    erw [hh i] at H
    exact congrArg (fun O : (Spec Γ(X, U i)).Opens ↦ (O : Set (Spec Γ(X, U i)))ᶜ) H
  let I := Scheme.IdealSheafData.vanishingIdeal T
  have hI (i) : I.ideal (U i) = Ideal.span {h i} :=
    closedSection_ideal_eq T (U i) (h i) (by
      letI := hs i c (hc i)
      exact smooth_reduced ℂ _) (hT i)
  haveI : Smooth (I.subschemeι ≫ f) := by
    apply closedSection_smooth f I U (subchart_cover n j) (subchartAlgebra n j)
    · exact fun i ↦ (subchart_toBase n j i).symm
    · intro i
      change Algebra.Smooth ℂ (Γ(X, U i) ⧸ I.ideal (U i))
      rw [hI i]
      exact hs i c (hc i)
  let m := Ideal.Quotient.mk (I.ideal (U k))
  let ε : Γ(X, U k) ⧸ I.ideal (U k) →+* ℂ :=
    Ideal.Quotient.lift _ e.toRingHom (by
      suffices I.ideal (U k) ≤ RingHom.ker e.toRingHom from fun v hv ↦ this hv
      rw [hI, Ideal.span_le, Set.singleton_subset_iff]
      change e (∑ t, c t • g k t) = 0
      simp [map_sum, AlgHom.map_smul_of_tower, hge])
  let w : complexBase ⟶ Spec (.of (Γ(X, U k) ⧸ I.ideal (U k))) :=
    Spec.map (CommRingCat.ofHom ε)
  let v : Spec (.of (Γ(X, U k) ⧸ I.ideal (U k))) ⟶ I.subscheme :=
    I.subschemeCover.f (U k)
  let p' := w ≫ v
  have hw : w ≫ Spec.map (CommRingCat.ofHom m) = Spec.map (CommRingCat.ofHom e.toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hp' : p' ≫ I.subschemeι = p := by
    change (w ≫ v) ≫ I.subschemeι = p
    erw [Category.assoc, I.subschemeCover_map_subschemeι, I.glueDataObjι_ι,
      ← Category.assoc, hw]
    exact he
  haveI : CompactSpace X := compactSpace_of_projective f ⟨n, j, hj, rfl⟩
  haveI : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  obtain ⟨Z, t, r, hZ, htopen, htclosed, htf, hr⟩ :=
    smooth_component_through_point (I.subschemeι ≫ f) p'
  letI := htopen
  letI := htclosed
  let s := t ≫ I.subschemeι
  have hrange : Set.range s ⊆ (T : Set X) := by
    rintro _ ⟨z, rfl⟩
    have H : Set.range I.subschemeι = (T : Set X) := by
      rw [I.range_subschemeι]
      exact Scheme.IdealSheafData.coe_support_vanishingIdeal T
    rw [← H]
    exact Set.mem_range_self (t z)
  have hproper : Set.range s ≠ Set.univ := by
    letI := hdom k ‹Nontrivial Γ(X, U k)›
    let y : Spec Γ(X, U k) := ⟨⊥, Ideal.bot_prime⟩
    have hy : b k y ∉ (T : Set X) := by
      intro hy
      have H := (Set.ext_iff.mp (hT k) y).mp hy
      exact H (show h k ∉ y.asIdeal from fun hy' ↦ hnonzero (Ideal.mem_bot.mp hy'))
    intro heq
    exact hy (hrange (heq.symm ▸ Set.mem_univ _))
  haveI : IsNoetherianRing Γ(X, U k) := by
    letI := subchart_smooth n j k
    exact Algebra.FiniteType.isNoetherianRing ℂ _
  haveI : (I.ideal (U k)).IsPrincipal := by rw [hI]; infer_instance
  have hx : (w x₀).asIdeal.comap m = x.asIdeal := by
    exact congrArg (fun h : complexBase ⟶ Spec Γ(X, U k) ↦ (h x₀).asIdeal) hw
  have hpos := quotient_coheight_pos (I.ideal (U k)) (w x₀) (by
    change 1 < ((w x₀).asIdeal.comap m).height
    rwa [hx])
  have hz : Order.coheight (r x₀) = Order.coheight (w x₀) := by
    have H : t (r x₀) = v (w x₀) :=
      congrArg (fun m : complexBase ⟶ I.subscheme ↦ m x₀) hr
    have hv : IsOpenImmersion v := I.subschemeCover.openCover.map_prop (U k)
    have hvw : Order.coheight (v (w x₀)) = Order.coheight (w x₀) :=
      @coheight_eq_of_isOpenImmersion _ _ (w x₀) v hv
    exact (coheight_eq_of_isOpenImmersion (x := r x₀) t).symm.trans
      ((congrArg Order.coheight H).trans hvw)
  have hZdim : 0 < topologicalKrullDim Z := by
    rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := Z))]
    refine lt_of_lt_of_le ?_ (Order.coheight_le_krullDim (r x₀))
    exact WithBot.coe_lt_coe.mpr (hz.symm ▸ hpos)
  have hrf : r ≫ s = p := by
    rw [← Category.assoc, hr, hp']
  exact ⟨n, j, l.1, Z, s, r, hj, rfl, l.property, hZ, inferInstance,
    by simpa only [s, Category.assoc] using htf, hZdim, hrf, hproper, hrange⟩

theorem OMA.solution : type_of% @OMA.S_mo_224760.main := by
  intro X f hX hproj hf hd p hp
  letI := hX
  letI := hf
  haveI : CompactSpace X := compactSpace_of_projective f hproj
  haveI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  let closedRange {W : Scheme} (s : W ⟶ X) [IsClosedImmersion s] :
      TopologicalSpace.Closeds X := ⟨Set.range s, s.isClosedEmbedding.isClosed_range⟩
  let Goal (T : TopologicalSpace.Closeds X) : Prop :=
    ∀ (W : Scheme) (s : W ⟶ X) [hs : IsClosedImmersion s],
      closedRange s = T → IsIntegral W → Smooth (s ≫ f) →
      0 < topologicalKrullDim W →
      ∀ (r : complexBase ⟶ W), r ≫ s = p →
        ∃ (Y : Scheme) (i : Y ⟶ W) (q : complexBase ⟶ Y),
          IsIntegral Y ∧ topologicalKrullDim Y = 1 ∧ Smooth (i ≫ (s ≫ f)) ∧
            IsClosedImmersion i ∧ q ≫ i = r
  have prove : ∀ T, Goal T := by
    intro T
    refine wellFounded_lt.induction T ?_
    intro T ih
    intro W s hs hT hW hsf hWdim r hr
    letI := hW
    letI := hsf
    by_cases hone : topologicalKrullDim W = 1
    · exact ⟨W, 𝟙 W, r, hW, hone, by simpa using hsf, inferInstance, by simp⟩
    have hlt : 1 < topologicalKrullDim W := by
      have aux : topologicalKrullDim W < 1 ↔ topologicalKrullDim W ≤ 0 := by
        simpa using (ENat.WithBot.lt_add_one_iff (n := topologicalKrullDim W) (m := 0))
      exact lt_of_le_of_ne (le_of_not_gt (fun h ↦ hWdim.not_ge (aux.mp h))) (Ne.symm hone)
    have hrf : r ≫ (s ≫ f) = 𝟙 complexBase := by rw [← Category.assoc, hr, hp]
    obtain ⟨_, _, _, Z, t, u, _, _, _, hZ, ht, htf, hZdim, hu, hproper, _⟩ :=
      hyperplane_component W (s ≫ f) (projective_comp_closed f s hproj) hlt r hrf
    letI := ht
    have hdec : closedRange (t ≫ s) < T := by
      rw [← hT]
      change Set.range (t ≫ s) ⊂ Set.range s
      rw [Set.ssubset_iff_of_subset]
      · obtain ⟨w, hw⟩ : ∃ w, w ∉ Set.range t := by
          simpa [Set.eq_univ_iff_forall] using hproper
        refine ⟨s w, Set.mem_range_self w, ?_⟩
        rintro ⟨z, hz⟩
        exact hw ⟨z, s.isClosedEmbedding.injective hz⟩
      · rintro _ ⟨z, rfl⟩
        exact ⟨t z, rfl⟩
    obtain ⟨Y, i, q, hY, hdim, hsmooth, hi, hqi⟩ :=
      ih _ hdec Z (t ≫ s) rfl hZ (by simpa only [Category.assoc] using htf) hZdim u
        (by rw [← Category.assoc, hu, hr])
    letI := hi
    exact ⟨Y, i ≫ t, q, hY, hdim, by simpa only [Category.assoc] using hsmooth,
      inferInstance, by rw [← Category.assoc, hqi, hu]⟩
  obtain ⟨Y, i, q, hY, hdim, hsmooth, hi, hqi⟩ :=
    prove (closedRange (𝟙 X)) X (𝟙 X) rfl hX (by simpa using hf) hd p (by simp)
  exact ⟨Y, i, q, hY, hdim, by simpa using hsmooth, hi, hqi⟩
