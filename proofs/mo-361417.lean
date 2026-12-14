import OMAStatements.S_mo_361417

namespace SquareZeroSectionProof

open OMA.S_mo_361417
open TrivSqZeroExt

private abbrev Poly := Polynomial ℂ

private noncomputable def evalZero : Poly →+* ℂ := Polynomial.evalRingHom 0

private noncomputable abbrev pointIdeal : Ideal Poly := RingHom.ker evalZero

private abbrev Fiber := Poly ⧸ pointIdeal

noncomputable local instance : Module Polyᵐᵒᵖ Fiber :=
  Submodule.Quotient.module' (S := Polyᵐᵒᵖ) pointIdeal

local instance : IsCentralScalar Poly Fiber :=
  Submodule.Quotient.isCentralScalar (S := Poly) pointIdeal

local instance : SMulCommClass Poly Polyᵐᵒᵖ Fiber :=
  Submodule.Quotient.smulCommClass (S := Poly) pointIdeal Polyᵐᵒᵖ

private abbrev ExampleRing := TrivSqZeroExt Poly Fiber

private noncomputable def projection : ExampleRing →ₐ[ℂ] Poly := fstHom ℂ Poly Fiber

private noncomputable def xElement : ExampleRing := inl Polynomial.X

private noncomputable def yElement : ExampleRing := inr (1 : Fiber)

private theorem x_mem_pointIdeal : (Polynomial.X : Poly) ∈ pointIdeal := by
  apply RingHom.mem_ker.mpr
  change (Polynomial.X : Poly).eval 0 = 0
  rw [Polynomial.eval_X]

private theorem smul_one_eq_mk (p : Poly) : p • (1 : Fiber) = Ideal.Quotient.mk pointIdeal p := by
  rw [← Algebra.algebraMap_eq_smul_one, Ideal.Quotient.algebraMap_eq]

private theorem ring_finiteType : Algebra.FiniteType ℂ ExampleRing := by
  let evaluate : Polynomial Poly →ₐ[Poly] ExampleRing := Polynomial.aeval yElement
  refine Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ Poly)
    (Algebra.FiniteType.of_surjective evaluate ?_)
  intro z
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := pointIdeal) z.snd
  refine ⟨Polynomial.C z.fst + Polynomial.C p * Polynomial.X, ?_⟩
  simp only [evaluate, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  change (inl z.fst : ExampleRing) + inl p * inr (1 : Fiber) = z
  rw [inl_mul_inr, smul_one_eq_mk, hp, inl_fst_add_inr_snd_eq]

private theorem mem_nil_iff {z : ExampleRing} : z ∈ nilradical ExampleRing ↔ z.fst = 0 := by
  rw [mem_nilradical, isNilpotent_iff_isNilpotent_fst, isNilpotent_iff_eq_zero]

private theorem nil_eq_kernel : nilradical ExampleRing = RingHom.ker projection := by
  apply Ideal.ext
  intro z
  rw [RingHom.mem_ker]
  exact mem_nil_iff

private theorem nil_isPrime : (nilradical ExampleRing).IsPrime := by
  rw [nil_eq_kernel]
  exact RingHom.ker_isPrime projection

private theorem nil_squared : nilradical ExampleRing ^ 2 = ⊥ := by
  have h : nilradical ExampleRing = kerIdeal Poly Fiber := by
    apply Ideal.ext
    intro z
    unfold kerIdeal
    rw [RingHom.mem_ker]
    exact mem_nil_iff
  rw [h, kerIdeal_sq]

private theorem x_not_mem_nil : xElement ∉ nilradical ExampleRing := by
  intro h
  exact (Polynomial.X_ne_zero : (Polynomial.X : Poly) ≠ 0) (mem_nil_iff.mp h)

private theorem x_mul_of_fst_zero (z : ExampleRing) (hz : z.fst = 0) : xElement * z = 0 := by
  have hz' : z = inr z.snd := TrivSqZeroExt.ext hz rfl
  have hx : algebraMap Poly Fiber (Polynomial.X : Poly) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr x_mem_pointIdeal
  rw [hz']
  change (inl (Polynomial.X : Poly) : ExampleRing) * inr z.snd = 0
  rw [inl_mul_inr, Algebra.smul_def, hx, zero_mul, inr_zero]

private theorem localization_reduced [(nilradical ExampleRing).IsPrime] :
    IsReduced (Localization.AtPrime (nilradical ExampleRing)) := by
  let S := Localization.AtPrime (nilradical ExampleRing)
  let T := (nilradical ExampleRing).primeCompl
  change IsReduced S
  refine ⟨?_⟩
  intro z hz
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (S := S) T z
  obtain ⟨n, hn⟩ := hz
  have hn' : IsLocalization.mk' (M := T) S (a ^ n) (b ^ n) = 0 :=
    (IsLocalization.mk'_pow (M := T) (S := S) a b n).trans hn
  obtain ⟨t, ht⟩ :=
    (IsLocalization.mk'_eq_zero_iff (M := T) (S := S) (a ^ n) (b ^ n)).mp hn'
  have ht_not_mem : (t : ExampleRing) ∉ nilradical ExampleRing := t.property
  have ht_ne : (t : ExampleRing).fst ≠ 0 := fun h => ht_not_mem (mem_nil_iff.mpr h)
  have hprod : (t : ExampleRing).fst * a.fst ^ n = 0 := by
    simpa only [fst_mul, fst_pow, fst_zero] using congrArg (fun v : ExampleRing => v.fst) ht
  have ha : a.fst = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hprod).resolve_left ht_ne)
  exact (IsLocalization.mk'_eq_zero_iff (M := T) (S := S) a b).mpr
    ⟨⟨xElement, x_not_mem_nil⟩, x_mul_of_fst_zero a ha⟩

private theorem mul_y (z : ExampleRing) : z * yElement = inr (Ideal.Quotient.mk pointIdeal z.fst) := by
  calc
    z * yElement = (inl z.fst + inr z.snd) * yElement :=
      congrArg (fun v : ExampleRing => v * yElement) (inl_fst_add_inr_snd_eq z).symm
    _ = _ := by
      unfold yElement
      rw [add_mul, inl_mul_inr, inr_mul_inr Poly, add_zero, smul_one_eq_mk]

private theorem associated_point :
    ∃ p ∈ associatedPrimes ExampleRing ExampleRing, p ≠ nilradical ExampleRing := by
  let f : ExampleRing →+* ℂ := evalZero.comp projection.toRingHom
  let q := RingHom.ker f
  have hprime : q.IsPrime := RingHom.ker_isPrime f
  have hmem (z : ExampleRing) : z ∈ q ↔ z.fst ∈ pointIdeal := by
    change z ∈ RingHom.ker f ↔ z.fst ∈ RingHom.ker evalZero
    simp only [RingHom.mem_ker] <;> rfl
  have heq : q = (⊥ : Submodule ExampleRing ExampleRing).colon {yElement} := by
    apply Ideal.ext
    intro z
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change z ∈ q ↔ z * yElement = 0
    rw [hmem z, mul_y]
    constructor
    · intro hz
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, inr_zero]
    · intro hz
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun v : ExampleRing => v.snd) hz)
  refine ⟨q, AssociatedPrimes.mem_iff.mpr ?_, ?_⟩
  · refine ⟨hprime, ⟨yElement, ?_⟩⟩
    rw [← heq, hprime.radical]
  · intro h
    have hx : xElement ∈ q := (hmem xElement).mpr x_mem_pointIdeal
    rw [h] at hx
    exact x_not_mem_nil hx

private noncomputable def quotientEquiv : (ExampleRing ⧸ nilradical ExampleRing) ≃ₐ[ℂ] Poly :=
  (Ideal.quotientEquivAlgOfEq ℂ nil_eq_kernel).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := projection) fun p => ⟨inl p, rfl⟩)

private theorem quotientEquiv_mk (z : ExampleRing) :
    quotientEquiv (Ideal.Quotient.mk (nilradical ExampleRing) z) = z.fst := by
  simp only [quotientEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk] <;> rfl

private noncomputable def sectionMap : (ExampleRing ⧸ nilradical ExampleRing) →ₐ[ℂ] ExampleRing :=
  (inlAlgHom ℂ Poly Fiber).comp quotientEquiv.toAlgHom

private theorem section_apply (a : ExampleRing ⧸ nilradical ExampleRing) :
    sectionMap a = inl (quotientEquiv a) := rfl

private theorem section_right (a : ExampleRing ⧸ nilradical ExampleRing) :
    Ideal.Quotient.mk (nilradical ExampleRing) (sectionMap a) = a := by
  apply quotientEquiv.injective
  rw [quotientEquiv_mk, section_apply, fst_inl]

private theorem section_compl :
    IsCompl (LinearMap.range sectionMap.toLinearMap) ((nilradical ExampleRing).restrictScalars ℂ) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · intro z hz hn
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hz
    change sectionMap a = z at ha
    have hfst : z.fst = 0 := mem_nil_iff.mp hn
    have hsnd : z.snd = 0 := by rw [← ha, section_apply, snd_inl]
    exact TrivSqZeroExt.ext hfst hsnd
  · apply top_unique
    intro z _
    have hl : inl z.fst ∈ LinearMap.range sectionMap.toLinearMap := by
      refine LinearMap.mem_range.mpr ⟨quotientEquiv.symm z.fst, ?_⟩
      change sectionMap (quotientEquiv.symm z.fst) = inl z.fst
      rw [section_apply, AlgEquiv.apply_symm_apply]
    have hr : (inr z.snd : ExampleRing) ∈ (nilradical ExampleRing).restrictScalars ℂ :=
      mem_nil_iff.mpr (fst_inr Poly z.snd)
    rw [← inl_fst_add_inr_snd_eq z]
    exact Submodule.add_mem_sup hl hr

theorem main_proof : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R),
    Algebra.FiniteType ℂ R ∧ ∃ _ : (nilradical R).IsPrime,
    IsReduced (Localization.AtPrime (nilradical R)) ∧
    (∃ p ∈ associatedPrimes R R, p ≠ nilradical R) ∧
    Nonempty ((R ⧸ nilradical R) ≃ₐ[ℂ] Polynomial ℂ) ∧
    ∃ s : (R ⧸ nilradical R) →ₐ[ℂ] R,
      (∀ a, Ideal.Quotient.mk (nilradical R) (s a) = a) ∧
      IsCompl (LinearMap.range s.toLinearMap) ((nilradical R).restrictScalars ℂ) ∧
      nilradical R ^ 2 = ⊥ := by
  letI : (nilradical ExampleRing).IsPrime := nil_isPrime
  exact ⟨ExampleRing, inferInstance, inferInstance, ring_finiteType, nil_isPrime,
    localization_reduced, associated_point, ⟨quotientEquiv⟩,
    sectionMap, section_right, section_compl, nil_squared⟩

end SquareZeroSectionProof

theorem OMA.solution : type_of% @OMA.S_mo_361417.main := SquareZeroSectionProof.main_proof
