import OMAStatements.S_mo_130339

/-
Crux. For every commutative integral domain R of characteristic zero, every
smooth commutative R-algebra A, and every x in A integral over R, the universal
R-derivation D from A to the module of Kähler differentials of A over R satisfies
D(x) = 0.
-/

open scoped TensorProduct
open Polynomial
open CategoryTheory AlgebraicGeometry OMA.S_mo_130339

universe u

private theorem etale_isReduced (R A : Type u) [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] [Algebra.Etale R A] : IsReduced A := by
  let K := FractionRing R
  let B := K ⊗[R] A
  let g : A →ₐ[R] B := Algebra.TensorProduct.includeRight
  haveI : Algebra.Etale K B := inferInstance
  haveI : IsReduced B := Algebra.FormallyUnramified.isReduced_of_field K B
  exact isReduced_of_injective g (Algebra.TensorProduct.includeRight_injective
    (IsFractionRing.injective R K))

private theorem smooth_isReduced (R A : Type u) [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A] : IsReduced A := by
  constructor
  intro x hx
  apply eq_zero_of_localization
  intro J hJ
  obtain ⟨s, hsJ, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R J
  let B := Localization.Away s
  have hstd' : (algebraMap R B).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr hstd
  obtain ⟨n, g, -, hg⟩ := hstd'.exists_etale_mvPolynomial
  letI := g.toAlgebra
  letI := hg.toAlgebra
  haveI : IsReduced B := etale_isReduced (MvPolynomial (Fin n) R) B
  have hzero : algebraMap A B x = 0 := (hx.map (algebraMap A B)).eq_zero
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s) B x).mp hzero
  refine (IsLocalization.map_eq_zero_iff J.primeCompl (Localization.AtPrime J) x).mpr ?_
  exact ⟨⟨s ^ k, J.primeCompl.pow_mem hsJ k⟩, hk⟩

private theorem differential_eq_zero_of_integral_over_field (K B : Type u) [Field K] [CharZero K]
    [CommRing B] [Algebra K B] [IsReduced B] (x : B) (hx : IsIntegral K x) :
    KaehlerDifferential.D K B x = 0 := by
  obtain ⟨p, hp, hp0⟩ := hx
  change aeval x p = 0 at hp0
  -- Reducedness lets us replace the integral equation by a squarefree one.
  obtain ⟨q, n, hq, -, hpq⟩ := exists_squarefree_dvd_pow_of_ne_zero hp.ne_zero
  obtain ⟨r, hr⟩ := hpq
  have hq0 : aeval x q = 0 := by
    apply IsNilpotent.eq_zero
    refine ⟨n, ?_⟩
    rw [← map_pow, hr, map_mul, hp0, zero_mul]
  have hsep : q.Separable := PerfectField.separable_iff_squarefree.mpr hq
  obtain ⟨v, w, hbez⟩ := hsep
  have hw : aeval x w * aeval x q.derivative = 1 := by
    have h := congrArg (aeval x) hbez
    simpa only [map_add, map_mul, hq0, mul_zero, zero_add, map_one] using h
  have hz : aeval x q.derivative • KaehlerDifferential.D K B x = 0 := by
    rw [← Derivation.map_aeval, hq0, map_zero]
  calc
    KaehlerDifferential.D K B x = (1 : B) • KaehlerDifferential.D K B x := by simp
    _ = aeval x w • (aeval x q.derivative • KaehlerDifferential.D K B x) := by
      rw [smul_smul, hw]
    _ = 0 := by rw [hz, smul_zero]

private theorem differential_eq_zero_of_integral (R A : Type u) [CommRing R] [IsDomain R] [CharZero R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A] (x : A) (hx : IsIntegral R x) :
    KaehlerDifferential.D R A x = 0 := by
  let K := FractionRing R
  let B := K ⊗[R] A
  letI : Algebra A B := Algebra.TensorProduct.rightAlgebra
  letI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  haveI : Algebra.Smooth K B := inferInstance
  haveI : IsReduced B := smooth_isReduced K B
  have hInt : IsIntegral K (algebraMap A B x) := hx.algebraMap.tower_top
  have hzero := differential_eq_zero_of_integral_over_field K B (algebraMap A B x) hInt
  let d := KaehlerDifferential.map R K A B
  -- The differential module is flat over R, so fraction-field base change is injective.
  haveI : Module.Flat R (Ω[A⁄R]) := Module.Flat.trans R A _
  have hInj : Function.Injective d := by
    let e := KaehlerDifferential.tensorKaehlerEquivBase R K A B
    have hTensor := Module.Flat.tensorProduct_mk_injective R (Ω[A⁄R]) K
    intro y z hyz
    apply hTensor
    apply e.injective
    change e (1 ⊗ₜ[R] y) = e (1 ⊗ₜ[R] z)
    simpa only [e, KaehlerDifferential.tensorKaehlerEquivBase_tmul, one_smul] using hyz
  apply hInj
  simpa only [d, KaehlerDifferential.map_D, map_zero] using hzero

private theorem differential_eq_zero_on_affine_open (R : Type u) [CommRing R] [IsDomain R] [CharZero R]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [UniversallyClosed f]
    (a : Γ(X, ⊤)) (U : X.Opens) (hU : IsAffineOpen U) :
    letI := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
    KaehlerDifferential.D R Γ(X, U) ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) a) = 0 := by
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  letI := (e.inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
  let r := (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  have hIso : e.inv.hom.Smooth := RingHom.Smooth.of_bijective
    e.symm.commRingCatIsoToRingEquiv.bijective
  have hSmooth : ((e.inv ≫ f.appLE ⊤ U (by simp)).hom).Smooth := by
    rw [CommRingCat.hom_comp]
    exact hIso.comp (f.smooth_appLE (isAffineOpen_top _) hU (by simp))
  letI : Algebra.Smooth R Γ(X, U) := hSmooth.toAlgebra
  -- Universal closedness supplies the integral equation before restriction.
  have hTop : (e.inv ≫ f.appTop).hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := e.symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  have hr : r.comp (e.inv ≫ f.appTop).hom = algebraMap R Γ(X, U) := rfl
  have ha : IsIntegral R (r a) := by
    change (algebraMap R Γ(X, U)).IsIntegralElem (r a)
    rw [← hr]
    exact (hTop a).map r
  exact differential_eq_zero_of_integral R Γ(X, U) (r a) ha

theorem OMA.solution : type_of% @OMA.S_mo_130339.main := by
  intro p hp X f hs hproper a U hU
  refine @differential_eq_zero_on_affine_open _ _ ?_ ?_ X f hs inferInstance a U hU
  · exact ULift.ringEquiv.toMulEquiv.isDomain ℤ_[p]
  · refine ⟨fun m n h ↦ CharZero.cast_injective (R := ℤ_[p]) ?_⟩
    exact congrArg ULift.down h
