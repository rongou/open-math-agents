import OMAStatements.S_mo_330000
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing

/- Crux: For every scheme X, every morphism f : X ⟶ Spec ℂ with Smooth f,
and every point x : X, the stalk 𝒪_{X,x} is an integral domain and has unique factorization. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct
open Algebra.TensorProduct
open OMA.S_mo_330000 (LineBundle Picard lineBundleIso)

namespace OMA

private lemma artinian_domain_of_idempotents (T : Type*) [CommRing T] [Nontrivial T]
    [IsReduced T] [IsArtinianRing T]
    (h : ∀ a : T, IsIdempotentElem a → a = 0 ∨ a = 1) : IsDomain T := by
  classical
  let e := (IsArtinianRing.equivPi T).toRingEquiv
  have hs : Subsingleton (MaximalSpectrum T) := by
    constructor
    intro i j
    by_contra hij
    let v : ∀ k : MaximalSpectrum T, T ⧸ k.asIdeal := Pi.single i 1
    have hv : IsIdempotentElem v := by
      ext k
      by_cases hk : k = i
      · subst k
        simp [v]
      · simp [v, Pi.single_eq_of_ne hk]
    rcases h (e.symm v) (hv.map e.symm) with h0 | h1
    · have he := congrArg e h0
      simp only [RingEquiv.apply_symm_apply, map_zero] at he
      exact (one_ne_zero : (1 : T ⧸ i.asIdeal) ≠ 0) (by simpa [v] using congrFun he i)
    · have he := congrArg e h1
      simp only [RingEquiv.apply_symm_apply, map_one] at he
      exact (zero_ne_one : (0 : T ⧸ j.asIdeal) ≠ 1)
        (by simpa [v, Pi.single_eq_of_ne (Ne.symm hij)] using congrFun he j)
  letI : Unique (MaximalSpectrum T) := uniqueOfSubsingleton (Classical.choice inferInstance)
  letI := Ideal.Quotient.field (default : MaximalSpectrum T).asIdeal
  exact (e.trans (RingEquiv.piUnique _)).injective.isDomain _

private lemma etale_localization_domain (R A S : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    [CommRing S] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
    [IsLocalRing S] (M : Submonoid A) [IsLocalization M S] : IsDomain S := by
  let K := FractionRing R
  let T := S ⊗[R] K
  let T' := K ⊗[R] S
  have e : T ≃+* T' := (Algebra.TensorProduct.comm R S K).toRingEquiv
  letI : Algebra.FormallyEtale A S := Algebra.FormallyEtale.of_isLocalization M
  letI : Algebra.FormallyEtale R S := Algebra.FormallyEtale.comp R A S
  letI : Algebra.EssFiniteType A S := Algebra.EssFiniteType.of_isLocalization S M
  letI : Algebra.EssFiniteType R S := Algebra.EssFiniteType.comp R A S
  letI : Module.Flat A S := IsLocalization.flat S M
  letI : Module.Flat R S := Module.Flat.trans R A S
  have hi : Function.Injective (algebraMap S T) :=
    includeLeft_injective (S := S) (A := S) (IsFractionRing.injective R K)
  letI : Nontrivial T := hi.nontrivial
  letI : Nontrivial T' := e.injective.nontrivial
  letI : IsReduced T' := Algebra.FormallyUnramified.isReduced_of_field K T'
  letI : Module.Finite K T' := Algebra.FormallyUnramified.finite_of_free K T'
  letI : IsArtinianRing T' := .of_finite K T'
  have hsurj : Function.Surjective (TensorProduct.toIntegralClosure R S K) :=
    (TensorProduct.toIntegralClosure_bijective_of_tower
      (S := A) TensorProduct.toIntegralClosure_bijective_of_smooth
      (TensorProduct.toIntegralClosure_bijective_of_isLocalization M)).surjective
  have hclosure (z : T) (hz : IsIntegral S z) : ∃ a : S, algebraMap S T a = z := by
    obtain ⟨w, hw⟩ := hsurj ⟨z, hz⟩
    suffices ∃ a : S, algebraMap S T a = (TensorProduct.toIntegralClosure R S K w).val by
      rw [hw] at this
      exact this
    clear hw
    induction w with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a+b, by simp [ha, hb]⟩
    | tmul a b =>
      have hb : b.val ∈ (⊥ : Subalgebra R K) :=
        (congrArg (fun C : Subalgebra R K ↦ b.val ∈ C)
          (IsIntegrallyClosed.integralClosure_eq_bot R K)).mp b.property
      obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hb
      refine ⟨a * algebraMap R S r, ?_⟩
      change (a * algebraMap R S r) ⊗ₜ[R] (1 : K) = a ⊗ₜ[R] b.val
      rw [mul_comm a, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hr]
  letI : IsDomain T' := artinian_domain_of_idempotents T' fun b hb ↦ by
    let z : T := e.symm b
    have hz : IsIdempotentElem z := hb.map e.symm
    have hint : IsIntegral S z := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub ?_, ?_⟩
      · rw [Polynomial.degree_X]
        decide
      · simp [pow_two, hz.eq]
    obtain ⟨a, ha⟩ := hclosure z hint
    have haid : IsIdempotentElem a := hi (by rw [map_mul, ha]; exact hz.eq)
    have hl : a = 0 ∨ a = 1 := by
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with h | h
      · exact Or.inr (h.mul_left_cancel (haid.eq.trans (mul_one a).symm))
      · exact Or.inl (h.mul_right_cancel (haid.mul_one_sub_self.trans (zero_mul _).symm))
    simpa [ha, z] using hl.imp (congrArg (e ∘ algebraMap S T)) (congrArg (e ∘ algebraMap S T))
  exact (e.injective.comp hi).isDomain ((e : T →+* T').comp (algebraMap S T))

private lemma smooth_stalk_domain {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) [Smooth f] (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := Smooth.exists_isStandardSmooth f x
  have hY : IsField Γ(Spec (CommRingCat.of ℂ), U) := by
    have hUtop : U = ⊤ := eq_top_iff.mpr fun y _ ↦
      (Subsingleton.elim (f x) y) ▸ e hx
    subst U
    exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField _)
  letI := hY.toField
  obtain ⟨n, g, _, hg⟩ := hf.exists_etale_mvPolynomial
  let R := MvPolynomial (Fin n) Γ(Spec (CommRingCat.of ℂ), U)
  let A := Γ(X,V)
  let S := X.presheaf.stalk x
  let p := hV.primeIdealOf ⟨x,hx⟩
  letI : Algebra R A := g.toAlgebra
  letI : Algebra.Etale R A := hg
  letI : Algebra A S := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  letI : Algebra R S := ((algebraMap A S).comp g).toAlgebra
  letI : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsLocalization.AtPrime S p.asIdeal := hV.isLocalization_stalk ⟨x,hx⟩
  exact etale_localization_domain R A S p.asIdeal.primeCompl

section
open IsLocalRing

private lemma isAlgClosed_of_ringEquiv {K L : Type*} [Field K] [Field L]
    [IsAlgClosed K] (e : K ≃+* L) : IsAlgClosed L := by
  constructor
  intro P
  have h := (IsAlgClosed.splits (P.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using h

private lemma idealOfVars_eq_ker {k σ : Type*} [CommRing k] :
    MvPolynomial.idealOfVars σ k = RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ k →+* k) := by
  ext p
  rw [← pow_one (MvPolynomial.idealOfVars σ k), MvPolynomial.mem_pow_idealOfVars_iff']
  simp only [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff, RingHom.mem_ker,
    MvPolynomial.constantCoeff_eq]
  exact ⟨fun h ↦ h 0 rfl, fun h i hi ↦ hi.symm ▸ h⟩

private lemma constantCoeff_surjective {k σ : Type*} [CommRing k] :
    Function.Surjective (MvPolynomial.constantCoeff : MvPolynomial σ k →+* k) :=
  fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C _ _⟩

private lemma idealOfVars_isMaximal (k σ : Type*) [Field k] :
    (MvPolynomial.idealOfVars σ k).IsMaximal := by
  rw [idealOfVars_eq_ker]
  exact RingHom.ker_isMaximal_of_surjective _ constantCoeff_surjective

private noncomputable def polynomialTranslate {k σ : Type*} [CommRing k] (a : σ → k) :
    MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k := by
  let f := MvPolynomial.aeval (R := k) fun i : σ ↦ MvPolynomial.X i - MvPolynomial.C (a i)
  let g := MvPolynomial.aeval (R := k) fun i : σ ↦ MvPolynomial.X i + MvPolynomial.C (a i)
  have h₁ : g.comp f = AlgHom.id _ _ := by
    ext i
    simp [f, g]
  have h₂ : f.comp g = AlgHom.id _ _ := by
    ext i
    simp [f, g]
  exact AlgEquiv.ofAlgHom f g h₂ h₁

/-- Translate the affine coordinates by their values at the closed point. -/
private lemma exists_centered_etale_map
    (k A : Type*) [Field k] [IsAlgClosed k] [CommRing A] (n : ℕ)
    [Algebra (MvPolynomial (Fin n) k) A] [Algebra.Etale (MvPolynomial (Fin n) k) A]
    (m : Ideal A) [m.IsMaximal] :
    ∃ g : MvPolynomial (Fin n) k →+* Localization.AtPrime m,
      g.FormallyEtale ∧ g.EssFiniteType ∧
      (MvPolynomial.idealOfVars (Fin n) k).map g ≤ maximalIdeal (Localization.AtPrime m) := by
  let R := MvPolynomial (Fin n) k
  let T := Localization.AtPrime m
  let g₀ : R →+* T := algebraMap R T
  letI : Algebra k A := ((algebraMap R A).comp MvPolynomial.C).toAlgebra
  letI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.FiniteType k A := Algebra.FiniteType.trans (R := k) (S := R) (A := A) inferInstance inferInstance
  letI := Ideal.Quotient.field m
  letI : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  letI : Algebra k T := ((algebraMap A T).comp (algebraMap k A)).toAlgebra
  let e := IsLocalization.AtPrime.equivQuotMaximalIdeal m T
  have he (c : k) : e (algebraMap k (A ⧸ m) c) = residue T (algebraMap k T c) :=
    IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk m T _
  have hsurj : Function.Surjective ((residue T).comp (algebraMap k T)) := by
    intro b
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := k) (K := A ⧸ m)).surjective (e.symm b)
    exact ⟨c, (he c).symm.trans (by rw [hc]; exact e.apply_symm_apply b)⟩
  choose a ha using fun i : Fin n ↦ hsurj (residue T (g₀ (MvPolynomial.X i)))
  let τ := polynomialTranslate a
  let g := g₀.comp τ.toRingEquiv.toRingHom
  have hEq : g.comp τ.symm.toRingEquiv.toRingHom = g₀ := by
    apply RingHom.ext
    intro x
    change g₀ (τ (τ.symm x)) = g₀ x
    rw [τ.apply_symm_apply]
  have het : g₀.FormallyEtale := by
    change (algebraMap R T).FormallyEtale
    rw [RingHom.formallyEtale_algebraMap]
    haveI : Algebra.FormallyEtale A T := Algebra.FormallyEtale.of_isLocalization m.primeCompl
    exact Algebra.FormallyEtale.comp R A T
  have hft : g₀.EssFiniteType := by
    change (algebraMap R T).EssFiniteType
    rw [RingHom.essFiniteType_algebraMap]
    haveI : Algebra.EssFiniteType A T := Algebra.EssFiniteType.of_isLocalization T m.primeCompl
    exact Algebra.EssFiniteType.comp R A T
  refine ⟨g, RingHom.FormallyEtale.of_comp (.of_surjective τ.symm.surjective) (hEq.symm ▸ het),
    RingHom.EssFiniteType.of_comp _ (hEq.symm ▸ hft), ?_⟩
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨p, ⟨i, rfl⟩, rfl⟩
  apply (residue_eq_zero_iff _).1
  change residue T (g₀ (τ (MvPolynomial.X i))) = 0
  have hτ : τ (MvPolynomial.X i) = MvPolynomial.X i - MvPolynomial.C (a i) := by
    simp [τ, polynomialTranslate]
  rw [hτ, map_sub, map_sub, sub_eq_zero]
  exact (ha i).symm

private lemma centered_etale_residue
    (k T : Type*) [Field k] [IsAlgClosed k] [CommRing T] [IsLocalRing T] (n : ℕ)
    [Algebra (MvPolynomial (Fin n) k) T] [Algebra.FormallyEtale (MvPolynomial (Fin n) k) T]
    [Algebra.EssFiniteType (MvPolynomial (Fin n) k) T]
    (hle : (MvPolynomial.idealOfVars (Fin n) k).map
      (algebraMap (MvPolynomial (Fin n) k) T) ≤ maximalIdeal T) :
    let R := MvPolynomial (Fin n) k
    let I := MvPolynomial.idealOfVars (Fin n) k
    let J := I.map (algebraMap R T)
    J = maximalIdeal T ∧ Nonempty ((R ⧸ I) ≃ₐ[R] (T ⧸ J)) := by
  intro R I J
  letI : I.IsMaximal := idealOfVars_isMaximal k (Fin n)
  letI := Ideal.Quotient.field I
  let e : (R ⧸ I) ≃+* k :=
    (Ideal.quotEquivOfEq (show I = RingHom.ker MvPolynomial.constantCoeff from idealOfVars_eq_ker)).trans
      (RingHom.quotientKerEquivOfSurjective constantCoeff_surjective)
  letI : IsAlgClosed (R ⧸ I) := isAlgClosed_of_ringEquiv e.symm
  letI : Nontrivial (T ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top hle)
  letI : IsLocalRing (T ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  letI : Algebra (R ⧸ I) (T ⧸ J) := inferInstance
  letI : IsScalarTower R (R ⧸ I) (T ⧸ J) := inferInstance
  letI : Algebra.FormallyUnramified R (T ⧸ J) := .comp R T _
  letI : Algebra.EssFiniteType R (T ⧸ J) := .comp R T _
  letI : Algebra.FormallyUnramified (R ⧸ I) (T ⧸ J) := .of_restrictScalars R _ _
  letI : Algebra.EssFiniteType (R ⧸ I) (T ⧸ J) := .of_comp R _ _
  have hb := Algebra.FormallyUnramified.bijective_of_isAlgClosed_of_isLocalRing (R ⧸ I) (T ⧸ J)
  let q := Ideal.quotientMapₐ J (IsScalarTower.toAlgHom R R T)
    (show I ≤ J.comap (algebraMap R T) from Ideal.le_comap_map)
  have hq : (q : (R ⧸ I) → T ⧸ J) = algebraMap (R ⧸ I) (T ⧸ J) := by
    funext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (q.commutes r).trans ((IsScalarTower.toAlgHom R (R ⧸ I) (T ⧸ J)).commutes r).symm
  have hfield : IsField (T ⧸ J) :=
    (RingEquiv.ofBijective (algebraMap (R ⧸ I) (T ⧸ J)) hb).symm.toMulEquiv.isField (Field.toIsField _)
  exact ⟨eq_maximalIdeal ((Ideal.Quotient.maximal_ideal_iff_isField_quotient J).mpr hfield),
    ⟨AlgEquiv.ofBijective q (hq.symm ▸ hb)⟩⟩

end

section
open scoped MvPowerSeries.WithPiTopology
open MvPowerSeries Finsupp Filter

private lemma projection_apply {k : Type*} [Field k] {n : ℕ}
    (f : MvPowerSeries (Fin (n+1)) k) :
    (MvPowerSeries.finSuccEquiv k n f).map MvPowerSeries.constantCoeff =
      f.subst (Fin.cases (PowerSeries.X : PowerSeries k) fun _ ↦ 0) := by
  letI : UniformSpace k := ⊥
  let a : Fin (n+1) → PowerSeries k := Fin.cases PowerSeries.X (fun _ ↦ 0)
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [a, PowerSeries.X]
  let E := MvPowerSeries.finSuccEquiv k n
  let F : MvPowerSeries (Fin (n+1)) k →ₐ[k] PowerSeries k :=
    { (PowerSeries.map MvPowerSeries.constantCoeff).comp E.toRingHom with
      commutes' := fun r ↦ by
        change PowerSeries.map MvPowerSeries.constantCoeff (E (C r)) = PowerSeries.C r
        simp [E] }
  have hF : Continuous F := by
    apply continuous_pi
    intro d
    change Continuous (fun p : MvPowerSeries (Fin (n+1)) k ↦
      MvPowerSeries.coeff d (PowerSeries.map MvPowerSeries.constantCoeff (E p)))
    simp only [← PowerSeries.coeff_def (rfl : d () = d ()), PowerSeries.coeff_map,
      ← coeff_zero_eq_constantCoeff_apply, E, coeff_coeff_finSuccEquiv]
    exact WithPiTopology.continuous_coeff k _
  have hvar (i : Fin (n+1)) : F (X i) = a i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i <;>
      change PowerSeries.map MvPowerSeries.constantCoeff (E (X _)) = a _
    · simp [E, a]
    · simp [E, a]
  have hEq := (aeval_unique hF).symm
  change F f = subst a f
  rw [show F f = aeval (HasEval.X.map hF) f from DFunLike.congr_fun hEq f]
  rw [subst_eq_eval₂, coe_aeval]
  congr 2
  exact funext hvar

/-- The coefficient of degree m on a line is the value of the homogeneous component of degree m. -/
private lemma eval_homogeneous_eq_line {k : Type*} [Field k] {σ : Type*} [Finite σ]
    (f : MvPowerSeries σ k) (a : σ → k) (d : ℕ) :
    let P := (f.homogeneousComponent d).truncTotal (d+1)
    PowerSeries.coeff d (rename (fun _ : σ ↦ ()) (rescale a f)) = MvPolynomial.eval a P := by
  classical
  let P := (f.homogeneousComponent d).truncTotal (d+1)
  change MvPowerSeries.coeff (single () d) _ = MvPolynomial.eval a P
  let g : σ → Unit := fun _ ↦ ()
  let T := (TendstoCofinite.finite_preimage_singleton (mapDomain g) (single () d)).toFinset
  have hT (i : σ →₀ ℕ) : i ∈ T ↔ i.degree = d := by
    change i ∈ _ ↔ _
    simp only [T, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      simpa [degree_mapDomain] using congrArg degree h
    · intro h
      have hs : mapDomain g i = single () ((mapDomain g i) ()) := by ext ⟨⟩; simp
      rw [hs]
      have ht := congrArg degree hs
      simpa [degree_mapDomain, h] using ht.symm
  have hc (i : σ →₀ ℕ) : P.coeff i = if i.degree = d then f.coeff i else 0 := by
    simp only [P, coeff_truncTotal_eq_ite, coeff_homogeneousComponent]
    split_ifs with h h' h'
    · rfl
    · rfl
    · omega
    · rfl
  rw [coeff_rename, MvPolynomial.eval_eq]
  change (∑ i ∈ T, (rescale a f).coeff i) = _
  have hS : P.support ⊆ T := by
    intro i hi
    apply (hT i).2
    have hn := MvPolynomial.mem_support_iff.mp hi
    by_contra hh
    exact hn (by simp [hc, hh])
  calc
    _ = ∑ i ∈ P.support, (rescale a f).coeff i := by
      symm
      apply Finset.sum_subset hS
      intro i hi hp
      have hz : P.coeff i = 0 := by simpa [MvPolynomial.mem_support_iff] using hp
      rw [hc, if_pos ((hT i).mp hi)] at hz
      rw [coeff_rescale, hz, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [coeff_rescale, hc, if_pos ((hT i).mp (hS hi)), Finsupp.prod, mul_comm]

/-- Choose a line detecting a nonzero homogeneous component and make it a coordinate axis. -/
private lemma exists_regular_coordinates {k : Type*} [Field k] [Infinite k] {n : ℕ}
    {f : MvPowerSeries (Fin (n+1)) k} (hf : f ≠ 0) :
    ∃ e : MvPowerSeries (Fin (n+1)) k ≃ₐ[k] MvPowerSeries (Fin (n+1)) k,
      ((MvPowerSeries.finSuccEquiv k n (e f)).map MvPowerSeries.constantCoeff) ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, f.coeff d ≠ 0 := by
    by_contra! h
    apply hf
    ext i
    simpa using h i
  let P := (f.homogeneousComponent d.degree).truncTotal (d.degree+1)
  have hP : P ≠ 0 := by
    intro h
    have hz := congrArg (MvPolynomial.coeff d) h
    exact hd (by simpa [P, coeff_truncTotal_eq_ite, coeff_homogeneousComponent] using hz)
  obtain ⟨a, ha, hQa⟩ : ∃ a : Fin (n+1) → k, a 0 ≠ 0 ∧ MvPolynomial.eval a P ≠ 0 := by
    by_contra! H
    apply mul_ne_zero (MvPolynomial.X_ne_zero (R := k) (0 : Fin (n+1))) hP
    apply MvPolynomial.funext
    intro a
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases h : a 0 = 0
    · simp [h]
    · simp [H a h]
  let v : Fin (n+1) → MvPowerSeries (Fin (n+1)) k :=
    Fin.cases (C (a 0) * X 0) fun i ↦ X i.succ + C (a i.succ) * X 0
  let w : Fin (n+1) → MvPowerSeries (Fin (n+1)) k :=
    Fin.cases (C (a 0)⁻¹ * X 0) fun i ↦ X i.succ - C (a i.succ * (a 0)⁻¹) * X 0
  have hv : HasSubst v := hasSubst_of_constantCoeff_zero
    fun i ↦ Fin.cases (by simp [v]) (fun j ↦ by simp [v]) i
  have hw : HasSubst w := hasSubst_of_constantCoeff_zero
    fun i ↦ Fin.cases (by simp [w]) (fun j ↦ by simp [w]) i
  let V := substAlgHom (R := k) hv
  let W := substAlgHom (R := k) hw
  have hvw (i) : W (v i) = X i := by
    have hc (c : k) : W (C c) = C c := W.commutes c
    have hx (j) : W (X j) = w j := substAlgHom_X hw j
    have hm : C (a 0) * C (a 0)⁻¹ = (1 : MvPowerSeries (Fin (n+1)) k) := by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [v, w, hc, hx, ← mul_assoc, hm]
    · simp only [v, w, Fin.cases_succ, map_add, map_mul, hc, hx, Fin.cases_zero]
      ring
  have hwv (i) : V (w i) = X i := by
    have hc (c : k) : V (C c) = C c := V.commutes c
    have hx (j) : V (X j) = v j := substAlgHom_X hv j
    have hm : C (a 0)⁻¹ * C (a 0) = (1 : MvPowerSeries (Fin (n+1)) k) := by
      rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [v, w, hc, hx, ← mul_assoc, hm]
    · simp only [v, w, Fin.cases_succ, map_sub, map_mul, hc, hx, Fin.cases_zero]
      linear_combination -(C (a j.succ) * X 0) * hm
  have hl : Function.LeftInverse W V := fun x ↦ by
    simp only [V, W, coe_substAlgHom hv, coe_substAlgHom hw]
    rw [subst_comp_subst_apply hv hw, show (fun i ↦ subst w (v i)) = X from funext (fun i ↦ by simpa only [W, coe_substAlgHom hw] using hvw i)]
    exact congrFun subst_self x
  have hr : Function.RightInverse W V := fun x ↦ by
    simp only [V, W, coe_substAlgHom hv, coe_substAlgHom hw]
    rw [subst_comp_subst_apply hw hv, show (fun i ↦ subst v (w i)) = X from funext (fun i ↦ by simpa only [V, coe_substAlgHom hv] using hwv i)]
    exact congrFun subst_self x
  refine ⟨AlgEquiv.ofBijective V ⟨hl.injective, hr.surjective⟩, ?_⟩
  change (MvPowerSeries.finSuccEquiv k n (V f)).map MvPowerSeries.constantCoeff ≠ 0
  rw [projection_apply]
  let b : Fin (n+1) → PowerSeries k := Fin.cases PowerSeries.X (fun _ ↦ 0)
  have hb : HasSubst b := hasSubst_of_constantCoeff_zero fun i ↦
    Fin.cases (by simp [b, PowerSeries.X]) (fun j ↦ by simp [b]) i
  simp only [V, coe_substAlgHom hv]
  change subst b (subst v f) ≠ 0
  rw [subst_comp_subst_apply hv hb]
  have hline : (fun i ↦ subst b (v i)) = fun i ↦ PowerSeries.C (a i) * PowerSeries.X := by
    let B := substAlgHom (R := k) hb
    have hC (c : k) : B (C c) = PowerSeries.C c := B.commutes c
    have hX (i) : B (X i) = b i := substAlgHom_X hb i
    funext i
    rw [← coe_substAlgHom hb]
    change B (v i) = _
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [v, b, Fin.cases_zero, map_mul, hC, hX]
    · simp only [v, b, Fin.cases_succ, Fin.cases_zero, map_add, map_mul, hC, hX, zero_add]
  rw [hline]
  have hrn : rename (fun _ : Fin (n+1) ↦ ()) (rescale a f) =
      subst (fun i ↦ PowerSeries.C (a i) * PowerSeries.X) f := by
    let r : Fin (n+1) → MvPowerSeries Unit k := X ∘ (fun _ ↦ ())
    have hr : HasSubst r := HasSubst.X_comp _
    rw [rename_eq_subst, rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X a) hr]
    have hargs : (fun i ↦ subst r ((a • (X : Fin (n+1) → MvPowerSeries (Fin (n+1)) k)) i)) =
        (fun i ↦ PowerSeries.C (a i) * PowerSeries.X) := by
      funext i
      rw [← coe_substAlgHom hr]
      let B := substAlgHom (R := k) hr
      have hC (c : k) : B (C c) = PowerSeries.C c := B.commutes c
      have hX (j) : B (X j) = PowerSeries.X := substAlgHom_X hr j
      change B ((a • (X : Fin (n+1) → MvPowerSeries (Fin (n+1)) k)) i) = _
      rw [Pi.smul_apply', Algebra.smul_def, ← MvPowerSeries.c_eq_algebraMap, map_mul, hC, hX]
    exact congrArg (fun s ↦ subst s f) hargs
  rw [← hrn]
  intro hz
  apply hQa
  rw [← eval_homogeneous_eq_line f a d.degree, hz, map_zero]

end

section
open IsLocalRing

private lemma poly_unit_of_distinguished_factor
    {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    {P f g : Polynomial A} (hP : P.IsDistinguishedAt (maximalIdeal A))
    (he : P = f * g) (hf : IsUnit (f : PowerSeries A)) : IsUnit f := by
  have hu : IsUnit f.leadingCoeff := by
    apply IsUnit.of_mul_eq_one g.leadingCoeff
    rw [← Polynomial.leadingCoeff_mul, ← he, hP.monic.leadingCoeff]
  let f' := f.map (residue A)
  have hdf : f'.natDegree = f.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
      (hu.map (residue A)).ne_zero
  have hdiv : f' ∣ (Polynomial.X : Polynomial (ResidueField A)) ^ P.natDegree := by
    refine ⟨g.map (residue A), ?_⟩
    have hh := hP.map_eq_X_pow
    change P.map (residue A) = (Polynomial.X : Polynomial (ResidueField A)) ^ P.natDegree at hh
    rw [← hh, he, Polynomial.map_mul]
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow Polynomial.prime_X P.natDegree).mp hdiv
  have hi0 : i = 0 := by
    by_contra hin
    have hd : Polynomial.X ∣ f' :=
      (dvd_pow_self _ hin).trans hi.dvd'
    have hz := Polynomial.X_dvd_iff.mp hd
    have hc := (PowerSeries.isUnit_iff_constantCoeff.mp hf).map (residue A)
    exact hc.ne_zero (by simpa [f', PowerSeries.coeff_zero_eq_constantCoeff] using hz)
  have hfu : IsUnit f' := by
    subst i
    simpa using hi
  have hd0 : f.natDegree = 0 := hdf.symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hfu)
  have hC : f = Polynomial.C f.leadingCoeff := by
    simpa [Polynomial.leadingCoeff, hd0] using Polynomial.eq_C_of_natDegree_eq_zero hd0
  exact hC.symm ▸ hu.map Polynomial.C

/-- Weierstrass preparation reduces primality to the quotient by a distinguished polynomial. -/
private lemma prepared_prime {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] [UniqueFactorizationMonoid A]
    {f : PowerSeries A} (hf : Irreducible f) (hreg : f.map (residue A) ≠ 0) : Prime f := by
  obtain ⟨P, u, h⟩ := PowerSeries.exists_isWeierstrassFactorization hreg
  have hp0 : Irreducible (P : PowerSeries A) := by
    rw [h.eq_mul] at hf
    exact (associated_mul_unit_right (P : PowerSeries A) u h.isUnit).symm.irreducible hf
  have hp : Irreducible P := by
    refine ⟨fun hu ↦ hp0.not_isUnit (hu.map (Polynomial.coeToPowerSeries.ringHom)), ?_⟩
    intro a b hab
    have hab' : (P : PowerSeries A) = (a : PowerSeries A) * (b : PowerSeries A) := by
      rw [← Polynomial.coe_mul, ← hab]
    rcases hp0.isUnit_or_isUnit hab' with ha | hb
    · exact Or.inl (poly_unit_of_distinguished_factor h.isDistinguishedAt hab ha)
    · exact Or.inr (poly_unit_of_distinguished_factor h.isDistinguishedAt
        (hab.trans (mul_comm _ _)) hb)
  letI : (Ideal.span {P} : Ideal (Polynomial A)).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).2 hp.prime
  letI : IsDomain (Polynomial A ⧸ Ideal.span {P}) := inferInstance
  letI : IsDomain (PowerSeries A ⧸ Ideal.span {f}) :=
    h.algEquivQuotient.symm.toRingEquiv.injective.isDomain h.algEquivQuotient.symm
  exact (Ideal.span_singleton_prime hf.ne_zero).1 ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance)

end

section
private lemma quotient_power_kernel_nilpotent
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (K : Ideal A)
    (n : ℕ) (h : K ^ n ≤ K) :
    IsNilpotent (RingHom.ker
      (Ideal.quotientMapₐ K (AlgHom.id R A) h : (A ⧸ K ^ n) →+* (A ⧸ K))) := by
  have he : RingHom.ker
      (Ideal.quotientMapₐ K (AlgHom.id R A) h : (A ⧸ K ^ n) →+* (A ⧸ K)) =
      K.map (Ideal.Quotient.mk (K ^ n)) := by
    apply (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
    rw [RingHom.comap_ker, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change RingHom.ker (Ideal.Quotient.mk K) = K ⊔ RingHom.ker (Ideal.Quotient.mk (K ^ n))
    rw [Ideal.mk_ker, Ideal.mk_ker, sup_eq_left.mpr h]
  refine ⟨n, ?_⟩
  change _ ^ n = ⊥
  rw [he, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

set_option maxHeartbeats 800000 in
/-- Formal étaleness lifts the inverse on the closed fiber through every nilpotent thickening. -/
private lemma etale_quotient_power
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FormallyEtale R S] (I : Ideal R)
    (e : (R ⧸ I) ≃ₐ[R] (S ⧸ I.map (algebraMap R S))) (n : ℕ) (hn : 0 < n) :
    Function.Bijective
      (Ideal.quotientMapₐ (I.map (algebraMap R S) ^ n)
        (IsScalarTower.toAlgHom R R S)
        (by rw [← Ideal.map_le_iff_le_comap]; exact (Ideal.map_pow _ _ _).le) :
        (R ⧸ I ^ n) →ₐ[R] (S ⧸ I.map (algebraMap R S) ^ n)) := by
  let J := I.map (algebraMap R S)
  let qS := Ideal.Quotient.mkₐ R (J ^ n)
  let πR := Ideal.quotientMapₐ I (AlgHom.id R R)
    (show I ^ n ≤ I from Ideal.pow_le_self hn.ne')
  let πS := Ideal.quotientMapₐ J (AlgHom.id R S)
    (show J ^ n ≤ J from Ideal.pow_le_self hn.ne')
  let F : (R ⧸ I ^ n) →ₐ[R] (S ⧸ J ^ n) :=
    Ideal.quotientMapₐ (J ^ n) (IsScalarTower.toAlgHom R R S)
        (by rw [← Ideal.map_le_iff_le_comap]; exact (Ideal.map_pow _ _ _).le)
  have hπR : Function.Surjective πR := by
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  let g := Algebra.FormallySmooth.liftOfSurjective
    (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ R J)) πR hπR
    (quotient_power_kernel_nilpotent (R := R) I n (Ideal.pow_le_self hn.ne'))
  have hg : J ^ n ≤ RingHom.ker (g : S →+* (R ⧸ I ^ n)) := by
    unfold J
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro a ha
    change g (algebraMap R S a) = 0
    rw [AlgHom.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let G := Ideal.Quotient.liftₐ (J ^ n) g (fun _ ha ↦ hg ha)
  have hGF : Function.LeftInverse G F := by
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (G.comp F).commutes r
  have hFGpre : F.comp g = qS := by
    apply Algebra.FormallyUnramified.lift_unique' πS
      (quotient_power_kernel_nilpotent (R := R) J n (Ideal.pow_le_self hn.ne'))
    have hπ : πS.comp F = e.toAlgHom.comp πR := by
      ext x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ((πS.comp F).commutes r).trans ((e.toAlgHom.comp πR).commutes r).symm
    rw [← AlgHom.comp_assoc, hπ, AlgHom.comp_assoc,
      Algebra.FormallySmooth.comp_liftOfSurjective]
    ext x
    exact e.apply_symm_apply _
  have hFG : Function.RightInverse G F := by
    intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun hFGpre s
  exact ⟨hGF.injective, hFG.surjective⟩

end

section
private lemma completion_eval_factor {R : Type*} [CommRing R] (I : Ideal R)
    {m n : ℕ} (h : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have hn : (AdicCompletion.of I R r).val n = x.val n := hr
  have hm : (AdicCompletion.of I R r).val m = x.val m := by
    rw [← (AdicCompletion.of I R r).prop h, ← x.prop h, hn]
  have he (i : ℕ) (hi : (AdicCompletion.of I R r).val i = x.val i) :
      AdicCompletion.evalₐ I i x = Ideal.Quotient.mk (I ^ i) r := by
    rw [← AdicCompletion.evalₐ_of]
    rw [← AdicCompletion.factor_eval_eq_evalₐ I _ (Ideal.mul_top _).le,
      ← AdicCompletion.factor_eval_eq_evalₐ I _ (Ideal.mul_top _).le]
    exact congrArg _ hi.symm
  rw [he n hn, he m hm]
  rfl

/-- Pass from compatible isomorphisms on all thickenings to the inverse limits. -/
private noncomputable def completion_equiv_of_quotient_powers
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)
    (h : ∀ n : ℕ, Function.Bijective
      (Ideal.quotientMapₐ (I.map (algebraMap R S) ^ n)
        (IsScalarTower.toAlgHom R R S)
        (by rw [← Ideal.map_le_iff_le_comap]; exact (Ideal.map_pow _ _ _).le) :
        (R ⧸ I ^ n) →ₐ[R] (S ⧸ I.map (algebraMap R S) ^ n))) :
    AdicCompletion I R ≃+* AdicCompletion (I.map (algebraMap R S)) S := by
  let J := I.map (algebraMap R S)
  let e (n : ℕ) : (R ⧸ I ^ n) ≃+* (S ⧸ J ^ n) :=
    RingEquiv.ofBijective (Ideal.quotientMapₐ (J ^ n) (IsScalarTower.toAlgHom R R S)
      (by rw [← Ideal.map_le_iff_le_comap]; exact (Ideal.map_pow _ _ _).le)).toRingHom (h n)
  have hc {m n : ℕ} (hle : m ≤ n) (z : R ⧸ I ^ n) :
      Ideal.Quotient.factorPow J hle (e n z) =
        e m (Ideal.Quotient.factorPow I hle z) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  let F := AdicCompletion.liftRingHom J
    (fun n ↦ (e n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom)
    (fun hle ↦ RingHom.ext fun x ↦ by
      change Ideal.Quotient.factorPow J hle (e _ (AdicCompletion.evalₐ I _ x)) =
        e _ (AdicCompletion.evalₐ I _ x)
      rw [hc, completion_eval_factor])
  let G := AdicCompletion.liftRingHom I
    (fun n ↦ (e n).symm.toRingHom.comp (AdicCompletion.evalₐ J n).toRingHom)
    (fun hle ↦ RingHom.ext fun x ↦ by
      change Ideal.Quotient.factorPow I hle ((e _).symm (AdicCompletion.evalₐ J _ x)) =
        (e _).symm (AdicCompletion.evalₐ J _ x)
      apply (e _).injective
      rw [← hc, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, completion_eval_factor])
  have hF (n : ℕ) (x : AdicCompletion I R) :
      AdicCompletion.evalₐ J n (F x) = e n (AdicCompletion.evalₐ I n x) := by
    exact AdicCompletion.evalₐ_liftRingHom J _ _ n x
  have hG (n : ℕ) (x : AdicCompletion J S) :
      AdicCompletion.evalₐ I n (G x) = (e n).symm (AdicCompletion.evalₐ J n x) := by
    exact AdicCompletion.evalₐ_liftRingHom I _ _ n x
  have hGF : Function.LeftInverse G F := fun x ↦
    AdicCompletion.ext_evalₐ fun n ↦ by rw [hG, hF, RingEquiv.symm_apply_apply]
  have hFG : Function.RightInverse G F := fun x ↦
    AdicCompletion.ext_evalₐ fun n ↦ by rw [hF, hG, RingEquiv.apply_symm_apply]
  exact RingEquiv.ofBijective F ⟨hGF.injective, hFG.surjective⟩

end

section
open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

/-- A flat algebra preserves the kernel of the map to the product of the two ideal quotients. -/
private lemma map_inf_of_flat {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (I J : Ideal R) :
    (I ⊓ J).map (algebraMap R S) = I.map (algebraMap R S) ⊓ J.map (algebraMap R S) := by
  let f := Algebra.TensorProduct.includeRight (R := R) (A := S) (B := R)
  have hker (K : Ideal R) :
      LinearMap.ker (lTensor S S K.mkQ) = (K.map f).restrictScalars S := by
    rw [Module.Flat.ker_lTensor_eq, Submodule.ker_mkQ]
    exact range_lTensor_idealMap S S K
  let e := (Algebra.TensorProduct.rid R S S).toRingEquiv
  have he : e.toRingHom.comp f.toRingHom = algebraMap R S := by
    ext r
    change (_ : R) • (1 : S) = algebraMap R S r
    rw [Algebra.smul_def, mul_one]
  let p := TensorProduct.prodRight R S S (R ⧸ I) (R ⧸ J)
  have hP : p.toLinearMap.comp (lTensor S S (I.mkQ.prod J.mkQ)) =
      (lTensor S S I.mkQ).prod (lTensor S S J.mkQ) := by
    ext s r <;> simp [p]
  have h : (I ⊓ J).map f = I.map f ⊓ J.map f := by
    apply (Submodule.restrictScalars_injective S _ _)
    change ((I ⊓ J).map f).restrictScalars S =
      (I.map f).restrictScalars S ⊓ (J.map f).restrictScalars S
    rw [← hker, ← hker, ← hker, ← LinearMap.ker_prod, ← hP,
      LinearMap.ker_comp_of_ker_eq_bot _ p.ker]
    rw [Module.Flat.ker_lTensor_eq S S (I.mkQ.prod J.mkQ), LinearMap.ker_prod,
      Submodule.ker_mkQ, Submodule.ker_mkQ]
    exact Module.Flat.ker_lTensor_eq S S (I ⊓ J).mkQ |>.trans
      (congrArg (fun K : Submodule R R ↦ (lTensor S S K.subtype).range)
        (Submodule.ker_mkQ (I ⊓ J)))
  have he' (K : Ideal (S ⊗[R] R)) : K.map e.toRingHom = K.comap e.symm :=
    Ideal.map_comap_of_equiv e
  have h' := congrArg (Ideal.map e.toRingHom) h
  rw [he' (_ ⊓ _), Ideal.comap_inf, ← he', ← he'] at h'
  change Ideal.map e.toRingHom (Ideal.map f.toRingHom (I ⊓ J)) =
    Ideal.map e.toRingHom (Ideal.map f.toRingHom I) ⊓
      Ideal.map e.toRingHom (Ideal.map f.toRingHom J) at h'
  simp only [Ideal.map_map, he] at h'
  exact h'

open IsLocalRing

private lemma principal_of_map_principal
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [IsLocalRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (I : Ideal R)
    (h : (I.map (algebraMap R S)).IsPrincipal) : I.IsPrincipal := by
  let f := algebraMap R S
  obtain ⟨g, hg⟩ := h
  change I.map f = Ideal.span {g} at hg
  by_cases h0 : g = 0
  · have hh : I = ⊥ := Ideal.map_injective_of_faithfullyFlat (by simpa [h0] using hg)
    rw [hh]
    infer_instance
  have hgen : ∃ a ∈ I, ∃ c : S, IsUnit c ∧ f a = g * c := by
    by_contra! hn
    have hm : I.map f ≤ Ideal.span {g} * maximalIdeal S := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have hf : f a ∈ Ideal.span {g} := hg ▸ Ideal.mem_map_of_mem f ha
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hf
      exact Ideal.mem_span_singleton_mul.mpr ⟨c, (show ¬ IsUnit c from fun hu ↦ hn a ha c hu hc), hc.symm⟩
    have hh : g ∈ Ideal.span {g} * maximalIdeal S :=
      hm (hg.symm ▸ Ideal.mem_span_singleton_self _)
    obtain ⟨c, hc, hcg⟩ := Ideal.mem_span_singleton_mul.mp hh
    have he : c = 1 := mul_left_cancel₀ h0 (hcg.trans (mul_one g).symm)
    exact (maximalIdeal.isMaximal S).ne_top ((maximalIdeal S).eq_top_of_isUnit_mem hc (he.symm ▸ isUnit_one))
  obtain ⟨a, ha, c, hc, hca⟩ := hgen
  refine ⟨a, Ideal.map_injective_of_faithfullyFlat (B := S) ?_⟩
  change I.map f = (Ideal.span {a}).map f
  rw [hg, Ideal.map_span, Set.image_singleton, hca, Ideal.span_singleton_mul_right_unit hc]

/-- Descend principal intersections, then use well-founded divisibility to obtain unique factorization. -/
private lemma factorial_of_faithfullyFlat
    {R S : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [IsLocalRing S] [UniqueFactorizationMonoid S]
    [Algebra R S] [Module.FaithfullyFlat R S] : UniqueFactorizationMonoid R := by
  classical
  letI : GCDMonoid S := UniqueFactorizationMonoid.toGCDMonoid S
  have h (a b : R) : ((Ideal.span {a} : Ideal R) ⊓ Ideal.span {b}).IsPrincipal := by
    apply principal_of_map_principal (S := S)
    rw [map_inf_of_flat, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
    refine ⟨lcm (algebraMap R S a) (algebraMap R S b), ?_⟩
    ext x
    simp only [Ideal.mem_inf, Ideal.mem_span_singleton, lcm_dvd_iff]
  letI : GCDMonoid R := gcdMonoidOfExistsLCM fun a b ↦ by
    obtain ⟨c, hc⟩ := h a b
    refine ⟨c, fun d ↦ ?_⟩
    have he := Ideal.ext_iff.mp hc d
    simpa only [Ideal.mem_inf, Ideal.mem_span_singleton] using he
  exact inferInstance

private lemma factorial_of_completion
    (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [IsDomain (AdicCompletion (maximalIdeal R) R)]
    [UniqueFactorizationMonoid (AdicCompletion (maximalIdeal R) R)] :
    UniqueFactorizationMonoid R := by
  let S := AdicCompletion (maximalIdeal R) R
  letI : Module.Flat R S := AdicCompletion.flat_of_isNoetherian _
  letI : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact factorial_of_faithfullyFlat (S := S)

end

open IsLocalRing

private lemma powerSeries_adicComplete (k : Type*) [Field k] (n : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) k)) (MvPowerSeries (Fin n) k) := by
  let I := MvPolynomial.idealOfVars (Fin n) k
  let e := MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) k
  let L : Ideal (MvPowerSeries (Fin n) k) := Ideal.span (Set.range MvPowerSeries.X)
  have hL : L.map e.toRingEquiv = I.map (algebraMap _ _) := by
    simp_rw [L, I, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    ext1
    simp [e, AdicCompletion.algebraMap_apply, ← MvPolynomial.coe_X,
      MvPowerSeries.toAdicCompletion_coe]
  letI : I.IsMaximal := idealOfVars_isMaximal k (Fin n)
  have hmax := AdicCompletion.isMaximal_map_of_le I I (le_refl I)
    (MvPolynomial.idealOfVars_fg (Fin n) k)
  have hLm : L.IsMaximal :=
    (Ideal.isMaximal_map_iff_of_bijective e.toRingEquiv.toRingHom e.bijective).mp (hL.symm ▸ hmax)
  rw [← eq_maximalIdeal hLm]
  exact inferInstanceAs (IsAdicComplete (Ideal.span (Set.range MvPowerSeries.X)) _)

private lemma mvPowerSeries_factorial (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    UniqueFactorizationMonoid (MvPowerSeries (Fin n) k) := by
  induction n with
  | zero =>
    exact (MvPowerSeries.isEmptyEquiv (σ := Fin 0) (R := k)).symm.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid
      (inferInstance : UniqueFactorizationMonoid k)
  | succ n ih =>
    letI : IsDomain (MvPowerSeries (Fin n) k) := NoZeroDivisors.to_isDomain _
    letI : IsDomain (MvPowerSeries (Fin (n+1)) k) := NoZeroDivisors.to_isDomain _
    letI := ih
    letI := powerSeries_adicComplete k n
    refine { wf := wellFounded_dvdNotUnit, irreducible_iff_prime := ?_ }
    intro f
    refine ⟨fun hf ↦ ?_, Prime.irreducible⟩
    obtain ⟨e, he⟩ := exists_regular_coordinates hf.ne_zero
    let E := e.trans (MvPowerSeries.finSuccEquiv k n)
    apply (MulEquiv.prime_iff E.toRingEquiv.toMulEquiv).mp
    apply prepared_prime ((MulEquiv.irreducible_iff E.toRingEquiv.toMulEquiv).mpr hf)
    intro hz
    apply he
    apply PowerSeries.ext
    intro d
    simp only [PowerSeries.coeff_map, map_zero]
    have hc := congrArg (PowerSeries.coeff d) hz
    rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff] at hc
    simpa [E, mem_maximalIdeal, MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] using hc

/-- At a closed point the completion is a power series ring over the ground field. -/
private lemma etale_closed_factorial (k A : Type*) [Field k] [IsAlgClosed k] [Infinite k]
    [CommRing A] (n : ℕ) [Algebra (MvPolynomial (Fin n) k) A]
    [Algebra.Etale (MvPolynomial (Fin n) k) A] (m : Ideal A) [m.IsMaximal] :
    UniqueFactorizationMonoid (Localization.AtPrime m) := by
  let R := MvPolynomial (Fin n) k
  let T := Localization.AtPrime m
  let I := MvPolynomial.idealOfVars (Fin n) k
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  letI : IsNoetherianRing T := inferInstance
  letI : IsDomain T := etale_localization_domain R A T m.primeCompl
  obtain ⟨g, hg, hft, hle⟩ := exists_centered_etale_map k A n m
  letI : Algebra R T := g.toAlgebra
  letI : Algebra.FormallyEtale R T := hg
  letI : Algebra.EssFiniteType R T := hft
  obtain ⟨hj, ⟨e⟩⟩ := centered_etale_residue k T n hle
  have eqv : AdicCompletion I R ≃+* AdicCompletion (I.map (algebraMap R T)) T :=
    completion_equiv_of_quotient_powers I fun i ↦ by
      by_cases hi : 0 < i
      · exact etale_quotient_power I e i hi
      · have hi0 : i = 0 := by omega
        subst i
        haveI : Subsingleton (R ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
        haveI : Subsingleton (T ⧸ (I.map (algebraMap R T)) ^ 0) :=
          Ideal.Quotient.subsingleton_iff.mpr (by simp)
        exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun t ↦ ⟨0, Subsingleton.elim _ t⟩⟩
  let P := MvPowerSeries (Fin n) k
  letI : IsDomain P := NoZeroDivisors.to_isDomain _
  have eqv' : P ≃+* AdicCompletion (maximalIdeal T) T :=
    (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) k).toRingEquiv.trans
      (show AdicCompletion I R ≃+* AdicCompletion (maximalIdeal T) T from hj ▸ eqv)
  letI : IsDomain (AdicCompletion (maximalIdeal T) T) :=
    eqv'.symm.injective.isDomain eqv'.symm
  letI : UniqueFactorizationMonoid (AdicCompletion (maximalIdeal T) T) :=
    eqv'.toMulEquiv.uniqueFactorizationMonoid (mvPowerSeries_factorial k n)
  exact factorial_of_completion T

/-- Localize the factorial local ring of a closed specialization at the original prime. -/
private lemma etale_prime_factorial (k A S : Type*) [Field k] [IsAlgClosed k] [Infinite k]
    [CommRing A] (n : ℕ) [Algebra (MvPolynomial (Fin n) k) A]
    [Algebra.Etale (MvPolynomial (Fin n) k) A] (p : Ideal A) [p.IsPrime]
    [CommRing S] [Algebra A S] [IsLocalization.AtPrime S p] :
    UniqueFactorizationMonoid S := by
  obtain ⟨m, hm, hp⟩ := Ideal.exists_le_maximal p (Ideal.IsPrime.ne_top inferInstance)
  let T := Localization.AtPrime m
  letI : UniqueFactorizationMonoid T := etale_closed_factorial k A n m
  have hd : Disjoint (m.primeCompl : Set A) p :=
    Set.disjoint_left.mpr fun x hx hxp ↦ hx (hp hxp)
  let p' := p.map (algebraMap A T)
  letI : p'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl T p inferInstance hd
  let B := Localization.AtPrime p'
  letI : IsLocalization.AtPrime B p := by
    have hc : p'.comap (algebraMap A T) = p :=
      IsLocalization.under_map_of_isPrime_disjoint m.primeCompl T inferInstance hd
    let q := p'.comap (algebraMap A T)
    have hq : q.primeCompl = p.primeCompl := by
      ext z
      exact not_congr (show z ∈ q ↔ z ∈ p by rw [show q = p from hc])
    change IsLocalization p.primeCompl B
    rw [← hq]
    exact inferInstanceAs (IsLocalization.AtPrime B q)
  let e := IsLocalization.algEquiv p.primeCompl B S
  exact e.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid (inferInstance : UniqueFactorizationMonoid B)

private lemma smooth_stalk_factorial {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) [Smooth f] (x : X) :
    IsDomain (X.presheaf.stalk x) ∧ UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  refine ⟨smooth_stalk_domain f x, ?_⟩
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := Smooth.exists_isStandardSmooth f x
  have hUtop : U = ⊤ := eq_top_iff.mpr fun y _ ↦
    (Subsingleton.elim (f x) y) ▸ e hx
  subst U
  let K := Γ(Spec (CommRingCat.of ℂ), ⊤)
  let E : K ≃+* ℂ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv
  letI : Field K := (E.toMulEquiv.isField (Field.toIsField _)).toField
  letI : IsAlgClosed K := isAlgClosed_of_ringEquiv E.symm
  letI : Infinite K := Infinite.of_injective E.symm E.symm.injective
  obtain ⟨n, g, _, hg⟩ := hf.exists_etale_mvPolynomial
  let R := MvPolynomial (Fin n) K
  let A := Γ(X,V)
  let S := X.presheaf.stalk x
  let p := hV.primeIdealOf ⟨x,hx⟩
  letI : Algebra R A := g.toAlgebra
  letI : Algebra.Etale R A := hg
  letI : Algebra A S := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  letI : IsLocalization.AtPrime S p.asIdeal := hV.isLocalization_stalk ⟨x,hx⟩
  exact etale_prime_factorial K A S n p.asIdeal

private lemma integral_of_stalk_domains (X : Scheme) [ConnectedSpace X] [IsNoetherian X]
    (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) : IsIntegral X := by
  letI : ∀ x : X, IsDomain (X.presheaf.stalk x) := h
  letI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x ↦ inferInstance
  letI : AlgebraicGeometry.IsReduced X := isReduced_of_isReduced_stalk X
  have huniq (C D : Set X) (hC : C ∈ irreducibleComponents X)
      (hD : D ∈ irreducibleComponents X) (x : X) (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
    obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
    let R := Γ(X, U)
    let S := X.presheaf.stalk x
    let p := hU.primeIdealOf ⟨x, hxU⟩
    letI : Algebra R S := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
    letI : IsLocalization.AtPrime S p.asIdeal := hU.isLocalization_stalk ⟨x, hxU⟩
    let g := hU.fromSpec
    have hg : g p = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
    have heq (Z : Set X) (hZ : Z ∈ irreducibleComponents X) (hxZ : x ∈ Z) :
        PrimeSpectrum.vanishingIdeal (g ⁻¹' Z) = (⊥ : Ideal S).under R := by
      have hpZ : p ∈ g ⁻¹' Z := by
        change g p ∈ Z
        exact hg.symm ▸ hxZ
      have hZ' := preimage_mem_irreducibleComponents hZ g.isOpenEmbedding ⟨x, hxZ, p, hg⟩
      let I := PrimeSpectrum.vanishingIdeal (g ⁻¹' Z)
      have hI : I ∈ minimalPrimes R := PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr (by
        change closure (g ⁻¹' Z) ∈ irreducibleComponents (Spec R)
        rw [(isClosed_of_mem_irreducibleComponents _ hZ').closure_eq]
        exact hZ')
      have hIp : I ≤ p.asIdeal := fun a ha ↦ (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha p hpZ
      have hdis : Disjoint (p.asIdeal.primeCompl : Set R) (I : Set R) :=
        Set.disjoint_left.mpr fun a ha haI ↦ ha (hIp haI)
      have hunder := IsLocalization.under_map_of_isPrime_disjoint p.asIdeal.primeCompl S hI.isPrime hdis
      have hIm : I.map (algebraMap R S) ∈ minimalPrimes S := by
        change I.map (algebraMap R S) ∈ (⊥ : Ideal S).minimalPrimes
        rw [← (Ideal.map_bot (f := algebraMap R S)),
          IsLocalization.minimalPrimes_map p.asIdeal.primeCompl, Set.mem_preimage, hunder]
        exact hI
      rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hIm
      rw [hIm] at hunder
      exact hunder.symm
    have hpre : g ⁻¹' C = g ⁻¹' D := by
      have hV := (heq C hC hxC).trans (heq D hD hxD).symm
      have hh := congrArg (fun I : Ideal R ↦ PrimeSpectrum.zeroLocus (I : Set R)) hV
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
        PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure] at hh
      exact (IsClosed.closure_eq ((isClosed_of_mem_irreducibleComponents C hC).preimage
        g.continuous)).symm.trans (hh.trans (IsClosed.closure_eq
        ((isClosed_of_mem_irreducibleComponents D hD).preimage g.continuous)))
    have hc (Z : Set X) (hZ : Z ∈ irreducibleComponents X) (hxZ : x ∈ Z) :
        closure (g '' (g ⁻¹' Z)) = Z := by
      rw [Set.image_preimage_eq_inter_range]
      exact ((isClosed_of_mem_irreducibleComponents _ hZ).closure_subset_iff.mpr
        Set.inter_subset_left).antisymm
        (subset_closure_inter_of_isPreirreducible_of_isOpen hZ.1.2 g.isOpenEmbedding.isOpen_range
          ⟨x, hxZ, p, hg⟩)
    rw [← hc C hC hxC, ← hc D hD hxD, hpre]
  let x : X := Nonempty.some inferInstance
  let C := irreducibleComponent x
  have hC : C ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  have hcompl : Cᶜ = ⋃₀ (irreducibleComponents X \ {C}) := by
    ext y
    constructor
    · intro hy
      exact Set.mem_sUnion.mpr ⟨irreducibleComponent y,
        ⟨irreducibleComponent_mem_irreducibleComponents y,
          fun h ↦ hy ((Set.mem_singleton_iff.mp h) ▸ mem_irreducibleComponent)⟩,
        mem_irreducibleComponent⟩
    · intro hy hyC
      obtain ⟨D, ⟨hD, hDC⟩, hyD⟩ := Set.mem_sUnion.mp hy
      exact hDC (Set.mem_singleton_iff.mpr (huniq D C hD hC y hyD hyC))
  have hopen : IsOpen C := by
    rw [← isClosed_compl_iff, hcompl, Set.sUnion_eq_biUnion]
    exact (NoetherianSpace.finite_irreducibleComponents (α := X)).sdiff.isClosed_biUnion
      fun Z hZ ↦ isClosed_of_mem_irreducibleComponents _ hZ.1
  have huniv := (show IsClopen C from ⟨isClosed_of_mem_irreducibleComponents _ hC, hopen⟩).eq_univ
    hC.1.nonempty
  letI : IrreducibleSpace X := (irreducibleSpace_def X).mpr (by
    change IsIrreducible (Set.univ : Set X)
    rw [← huniv]
    exact hC.1)
  exact isIntegral_of_irreducibleSpace_of_isReduced X

private structure EffectiveDivisor (X : Scheme) where
  ideal : ∀ x : X, Ideal (X.presheaf.stalk x)
  local_generator : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (t : Γ(X, U)), t ≠ 0 ∧
    ∀ (y : X) (hy : y ∈ U), ideal y = Ideal.span {(X.presheaf.germ U y hy) t}
  nonempty_support : ∃ x : X, ideal x ≠ ⊤

private abbrev res {X : Scheme} {U V : X.Opens} (h : U ≤ V) : Γ(X, V) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom

private noncomputable abbrev germ {X : Scheme} {U : X.Opens} {x : X} (h : x ∈ U) :
    Γ(X, U) →+* X.presheaf.stalk x := (X.presheaf.germ U x h).hom

private lemma res_res {X : Scheme} {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W)
    (a : Γ(X, W)) : res hUV (res hVW a) = res (hUV.trans hVW) a := by
  exact (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE hVW).op
    (homOfLE hUV).op) a).symm

private lemma germ_res {X : Scheme} {U V : X.Opens} (hUV : U ≤ V) {x : X} (hx : x ∈ U)
    (a : Γ(X, V)) : germ hx (res hUV a) = germ (hUV hx) a :=
  X.presheaf.germ_res_apply (homOfLE hUV) x hx a

private lemma mul_right_cancel_section {X : Scheme} [IsIntegral X] {U : X.Opens}
    {t a b : Γ(X, U)} (ht : ∀ x : X, x ∈ U → t ≠ 0) (h : a * t = b * t) : a = b := by
  by_cases hU : Nonempty U
  · letI : Nonempty U := hU
    obtain ⟨x, hx⟩ := hU
    exact mul_right_cancel₀ (ht x hx) h
  · letI : IsEmpty U := not_nonempty_iff.mp hU
    exact (CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty
      (SetLike.coe_injective (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hU ⟨⟨x, hx⟩⟩)))).elim _ _

private noncomputable def sectionIdeal {X : Scheme} (D : EffectiveDivisor X) (n : ℕ) (U : X.Opens) :
    Ideal Γ(X, U) :=
  ⨅ x : U, ((D.ideal x.1)^n).comap (germ x.2)

private lemma mem_sectionIdeal {X : Scheme} {D : EffectiveDivisor X} {n : ℕ}
    {U : X.Opens} {s : Γ(X, U)} :
    s ∈ sectionIdeal D n U ↔ ∀ (x : X) (hx : x ∈ U), germ hx s ∈ (D.ideal x)^n := by
  simp [sectionIdeal, Subtype.forall]

private noncomputable def idealSubmodule {X : Scheme} (D : EffectiveDivisor X) (n : ℕ) :
    (SheafOfModules.unit X.ringCatSheaf).val.Submodule where
  obj U := sectionIdeal D n U.unop
  map {U V} f := by
    intro s hs
    change s ∈ sectionIdeal D n U.unop at hs
    change res (leOfHom f.unop) s ∈ sectionIdeal D n V.unop
    refine (mem_sectionIdeal (s := res (leOfHom f.unop) (s : Γ(X, U.unop)))).2 ?_
    intro x hx
    change germ hx (res (leOfHom f.unop) s) ∈ (D.ideal x)^n
    exact (germ_res (leOfHom f.unop) hx (s : Γ(X, U.unop))).symm ▸
      (mem_sectionIdeal (s := (s : Γ(X, U.unop)))).1 hs x (leOfHom f.unop hx)

private noncomputable def idealModule {X : Scheme} (D : EffectiveDivisor X) (n : ℕ) :
    X.Modules where
  val := (idealSubmodule D n).toPresheafOfModules
  isSheaf := by
    let F : TopCat.Presheaf Ab X := (idealSubmodule D n).toPresheafOfModules.presheaf
    change F.IsSheaf
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F).2
    intro ι U sf hsf
    let sf' (i : ι) : Γ(X, U i) := (sf i).val
    have hc : X.presheaf.IsCompatible U sf' := by
      intro i j
      exact congrArg Subtype.val (hsf i j)
    obtain ⟨s, hs, hu⟩ := X.sheaf.existsUnique_gluing U sf' hc
    change Γ(X, iSup U) at s
    have hsI : s ∈ sectionIdeal D n (iSup U) := by
      rw [mem_sectionIdeal]
      intro x hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      have hi' := (mem_sectionIdeal (D := D) (n := n)).1 (sf i).property x hi
      have hsi : res (le_iSup U i) s = sf' i := hs i
      rw [← germ_res (le_iSup U i) hi, hsi]
      exact hi'
    refine ⟨⟨s, hsI⟩, fun i ↦ Subtype.ext (hs i), ?_⟩
    intro t ht
    apply Subtype.ext
    exact hu t.val fun i ↦ congrArg Subtype.val (ht i)

private lemma res_pow_ne_zero {X : Scheme} [IsIntegral X] {U V : X.Opens}
    (hVU : V ≤ U) {t : Γ(X, U)} (ht : t ≠ 0) (n : ℕ) :
    ∀ x : X, x ∈ V → (res hVU t)^n ≠ 0 := by
  intro x hx
  letI : Nonempty V := ⟨⟨x, hx⟩⟩
  apply pow_ne_zero
  intro h
  exact ht (germ_injective_of_isIntegral X x (hVU hx)
    (by rw [← germ_res hVU hx, h, map_zero, map_zero]))

private lemma mem_sectionIdeal_iff_dvd {X : Scheme} [IsIntegral X]
    (D : EffectiveDivisor X) (n : ℕ) {U V : X.Opens} (hVU : V ≤ U)
    {t : Γ(X, U)} (ht : t ≠ 0)
    (hgen : ∀ (y : X) (hy : y ∈ U), D.ideal y = Ideal.span {germ hy t})
    (s : Γ(X, V)) :
    s ∈ sectionIdeal D n V ↔ (res hVU t)^n ∣ s := by
  rw [mem_sectionIdeal]
  constructor
  · intro hs
    have hex (x : V) : ∃ (W : X.Opens) (_ : x.1 ∈ W) (hWV : W ≤ V)
        (a : Γ(X, W)), res hWV s = a * res hWV ((res hVU t)^n) := by
      have hxs := hs x.1 x.2
      rw [hgen x.1 (hVU x.2), Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hxs
      obtain ⟨a, ha⟩ := hxs
      obtain ⟨W, hxW, b, hb⟩ := X.presheaf.exists_germ_eq a
      refine ⟨V ⊓ W, ⟨x.2, hxW⟩, inf_le_left, res inf_le_right b, ?_⟩
      apply germ_injective_of_isIntegral X x.1 (show x.1 ∈ V ⊓ W from ⟨x.2, hxW⟩)
      rw [map_mul, germ_res, germ_res, germ_res, map_pow, germ_res]
      change germ x.2 s = germ hxW b * germ (hVU x.2) t ^ n
      change germ hxW (b : Γ(X, W)) = a at hb
      rw [hb, ha, mul_comm]
    choose W hxW hWV a ha using hex
    have hw : V ≤ iSup W := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
    have hc : X.presheaf.IsCompatible W a := by
      intro i j
      change res inf_le_left (a i) = res inf_le_right (a j)
      apply mul_right_cancel_section
        (res_pow_ne_zero ((inf_le_left.trans (hWV i)).trans hVU) ht n)
      have hi := congrArg (res (X := X) (U := W i ⊓ W j) inf_le_left) (ha i)
      have hj := congrArg (res (X := X) (U := W i ⊓ W j) inf_le_right) (ha j)
      simp only [map_mul, res_res, map_pow] at hi hj
      exact hi.symm.trans hj
    obtain ⟨b, hb, _⟩ := X.sheaf.existsUnique_gluing' W V
      (fun i ↦ homOfLE (hWV i)) hw a hc
    change Γ(X, V) at b
    refine ⟨b, ?_⟩
    apply X.sheaf.eq_of_locally_eq' W V (fun i ↦ homOfLE (hWV i)) hw
    intro i
    change res (hWV i) s = res (hWV i) ((res hVU t)^n * b)
    rw [map_mul, mul_comm]
    have hbi : res (hWV i) b = a i := hb i
    exact (ha i).trans (by rw [hbi])
  · rintro ⟨a, rfl⟩ x hx
    rw [hgen x (hVU hx), Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      map_mul, map_pow, germ_res]
    exact dvd_mul_right _ _

private lemma trivialOn {X : Scheme} [IsIntegral X]
    (D : EffectiveDivisor X) (n : ℕ) {U : X.Opens}
    {t : Γ(X, U)} (ht : t ≠ 0)
    (hgen : ∀ (y : X) (hy : y ∈ U), D.ideal y = Ideal.span {germ hy t}) :
    Nonempty ((idealModule D n).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  let M := (idealModule D n).restrict U.ι
  let W (V : U.toScheme.Opens) := U.ι ''ᵁ V
  have hW (V : U.toScheme.Opens) : W V ≤ U := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  let g (V : U.toScheme.Opens) : Γ(X, W V) := (res (hW V) t)^n
  let c (V : U.toScheme.Opens) : M.val.obj (op V) :=
    ⟨g V, (mem_sectionIdeal_iff_dvd D n (hW V) ht hgen _).2 (dvd_refl _)⟩
  let s : M.val.sections := PresheafOfModules.sectionsMk (fun V ↦ c V.unop) (by
    intro V₁ V₂ f
    apply Subtype.ext
    change res (Scheme.Hom.image_mono _ (leOfHom f.unop)) (g V₁.unop) = g V₂.unop
    simp [g, res_res])
  let φ : (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules) ⟶ M :=
    M.unitHomEquiv.symm s
  have hφ (V : U.toScheme.Opens) (r : Γ(U.toScheme, V)) :
      (Scheme.Modules.Hom.app φ V r).val = (U.ι.appIso V).inv r * g V := rfl
  haveI : IsIso φ := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro V
    apply (ConcreteCategory.isIso_iff_bijective _).2
    constructor
    · intro a b hab
      apply (ConcreteCategory.bijective_of_isIso (U.ι.appIso V).inv).1
      apply mul_right_cancel_section (res_pow_ne_zero (hW V) ht n)
      exact (hφ V a).symm.trans ((congrArg Subtype.val hab).trans (hφ V b))
    · intro a
      obtain ⟨b, hb⟩ := (mem_sectionIdeal_iff_dvd D n (hW V) ht hgen a.val).1 a.property
      refine ⟨(U.ι.appIso V).hom b, Subtype.ext ?_⟩
      rw [hφ]
      have hIso : (U.ι.appIso V).inv ((U.ι.appIso V).hom b) = b :=
        ConcreteCategory.congr_hom (U.ι.appIso V).hom_inv_id b
      rw [hIso]
      exact (mul_comm _ _).trans hb.symm
  exact ⟨(asIso φ).symm⟩


private lemma exists_affine_height_one (X : Scheme) [IsIntegral X] [IsNoetherian X]
    (hd : 0 < topologicalKrullDim X) :
    ∃ (U : X.affineOpens) (p : PrimeSpectrum Γ(X, U)), p.asIdeal.height = 1 := by
  have he : ∃ (U : X.affineOpens) (p : PrimeSpectrum Γ(X, U)), p.asIdeal ≠ ⊥ := by
    by_contra! h
    haveI : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
      obtain ⟨V, hV, hxV, _⟩ :=
        exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
      let U : X.affineOpens := ⟨V, hV⟩
      haveI : Subsingleton (Spec Γ(X, U)) :=
        ⟨fun a b ↦ PrimeSpectrum.ext ((h U a).trans (h U b).symm)⟩
      have hr : hV.fromSpec (hV.primeIdealOf ⟨x, hxV⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
      have hrange : Set.range hV.fromSpec = {x} := by
        ext y
        constructor
        · rintro ⟨z, rfl⟩
          exact Set.mem_singleton_iff.mpr ((congrArg hV.fromSpec
            (Subsingleton.elim z (hV.primeIdealOf ⟨x, hxV⟩))).trans hr)
        · rintro rfl
          exact ⟨_, hr⟩
      exact hrange ▸ hV.fromSpec.isOpenEmbedding.isOpen_range
    exact hd.not_ge (topologicalKrullDim_zero_of_discreteTopology X)
  obtain ⟨U, p, hp⟩ := he
  letI : Nonempty U.1 := ⟨⟨U.2.fromSpec p, by
    have hu : IsAffineOpen U.1 := U.2
    exact (Set.ext_iff.mp hu.range_fromSpec _).mp ⟨p, rfl⟩⟩⟩
  letI : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ p.asIdeal, a ≠ 0 := by
    by_contra! e
    exact hp (le_bot_iff.mp fun a ha ↦ Ideal.mem_bot.mpr (e a ha))
  have hnU : ¬ IsUnit a := fun hu ↦ p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem ha hu)
  have h1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero ha0) hnU
  obtain ⟨q, hqp, _, hq⟩ := (Ideal.span {a}).exists_isPrime_height_eq (n := 1) h1
  exact ⟨U, ⟨q, hqp⟩, hq⟩

private lemma fromSpec_coheight {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) :
    @Order.coheight X (specializationOrder X).toPreorder (hU.fromSpec p) = p.asIdeal.height := by
  letI := @specializationOrder X inferInstance inferInstance
  letI := @specializationOrder (Spec Γ(X, U)) inferInstance inferInstance
  calc
    _ = Order.coheight (show Spec Γ(X, U) from p) :=
      Topology.IsOpenEmbedding.coheight_eq hU.fromSpec hU.fromSpec.isOpenEmbedding
    _ = Order.height p :=
      Order.height_orderIso (AlgebraicGeometry.primeSpectrumOrderIsoSpec Γ(X,U)) p
    _ = p.asIdeal.height := (PrimeSpectrum.height_eq_orderHeight p).symm

private noncomputable def sheafIdealAt {X : Scheme} (J : X.IdealSheafData) (x : X) :
    Ideal (X.presheaf.stalk x) :=
  let h := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  let V := h.choose
  let hV := h.choose_spec
  (J.ideal ⟨V, hV.1⟩).map (germ hV.2.1)

private lemma sheafIdealAt_eq {X : Scheme} (J : X.IdealSheafData) (x : X)
    (U : X.affineOpens) (hx : x ∈ U.1) :
    sheafIdealAt J x = (J.ideal U).map (germ hx) := by
  let h := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  let V : X.affineOpens := ⟨h.choose, h.choose_spec.1⟩
  have hxV : x ∈ V.1 := h.choose_spec.2.1
  change (J.ideal V).map (germ hxV) = _
  obtain ⟨W, hW, hxW, hWV⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ U.1 ⊓ V.1 from ⟨hx, hxV⟩)
  have h1 : (⟨W, hW⟩ : X.affineOpens) ≤ V := hWV.trans Set.inter_subset_right
  have h2 : (⟨W, hW⟩ : X.affineOpens) ≤ U := hWV.trans Set.inter_subset_left
  have hmap (A : X.affineOpens) (hWA : (⟨W, hW⟩ : X.affineOpens) ≤ A) :
      (J.ideal A).map (germ (hWA hxW)) = (J.ideal ⟨W, hW⟩).map (germ hxW) := by
    rw [← J.map_ideal hWA, Ideal.map_map]
    congr 1
    ext a
    exact (germ_res hWA hxW a).symm
  exact (hmap V h1).trans (hmap U h2).symm

private lemma spread_principal {X : Scheme} [IsIntegral X] [IsNoetherian X]
    (J : X.IdealSheafData) (x : X) (U : X.affineOpens) (hx : x ∈ U.1)
    (hP : (sheafIdealAt J x).IsPrincipal) (h0 : sheafIdealAt J x ≠ ⊥) :
    ∃ (V : X.Opens) (_ : x ∈ V) (t : Γ(X,V)), t ≠ 0 ∧
      ∀ (y : X) (hy : y ∈ V), sheafIdealAt J y = Ideal.span {germ hy t} := by
  let R := Γ(X,U)
  let S := X.presheaf.stalk x
  let p := U.2.primeIdealOf ⟨x,hx⟩
  letI : Algebra R S := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  letI : IsLocalization.AtPrime S p.asIdeal := U.2.isLocalization_stalk ⟨x,hx⟩
  let I := J.ideal U
  have hI : sheafIdealAt J x = I.map (algebraMap R S) := sheafIdealAt_eq J x U hx
  obtain ⟨g, hg⟩ := hP
  have hgm : g ∈ I.map (algebraMap R S) := by rw [← hI, hg]; exact Ideal.mem_span_singleton_self _
  obtain ⟨⟨a, sa⟩, hga⟩ := (IsLocalization.mem_map_algebraMap_iff p.asIdeal.primeCompl S).mp hgm
  have hspan : I.map (algebraMap R S) = Ideal.span {algebraMap R S a.1} := by
    rw [← hI, hg, ← hga]
    exact (Ideal.span_singleton_mul_right_unit (IsLocalization.map_units S sa) g).symm
  have ha0 : a.1 ≠ 0 := by
    intro h
    apply h0
    rw [hI, hspan, h, map_zero, Ideal.span_singleton_zero]
  letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  obtain ⟨F, hF⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian I)
  letI : Fintype F := hF.1.fintype
  have hFI : Ideal.span F = I := hF.2
  have hdiv (b : F) : ∃ s : p.asIdeal.primeCompl, s.1 * b.1 ∈ Ideal.span {a.1} := by
    have hb : b.1 ∈ I := hFI ▸ Ideal.subset_span b.2
    have hbm := Ideal.mem_map_of_mem (algebraMap R S) hb
    have heq : (Ideal.span {a.1}).map (algebraMap R S) =
        Ideal.span {algebraMap R S a.1} := by rw [Ideal.map_span, Set.image_singleton]
    rw [hspan, ← heq] at hbm
    obtain ⟨s, hs, e⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      p.asIdeal.primeCompl S _ _).mp hbm
    exact ⟨⟨s, hs⟩, e⟩
  choose s hs using hdiv
  classical
  let B (b : F) : X.Opens := X.basicOpen ((s b).1 : R)
  let V₀ : X.Opens := Finset.univ.inf B
  have hmeet (A : Finset F) : x ∈ A.inf B := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert b A hb ih =>
      rw [Finset.inf_insert]
      exact ⟨(X.mem_basicOpen _ x hx).mpr (IsLocalization.map_units S (s b)), ih⟩
  have hv₀ : x ∈ V₀ := hmeet Finset.univ
  obtain ⟨V, hV, hxV, hle⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U.1 ⊓ V₀ from ⟨hx, hv₀⟩)
  have hVU : (⟨V,hV⟩ : X.affineOpens) ≤ U := hle.trans Set.inter_subset_left
  let φ := res hVU
  have hVmap : J.ideal ⟨V,hV⟩ = Ideal.span {φ a.1} := by
    rw [← J.map_ideal hVU]
    change I.map φ = _
    apply le_antisymm
    · rw [congrArg (Ideal.map φ) hFI.symm, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨b, hb, rfl⟩
      let bF : F := ⟨b,hb⟩
      have hsu : IsUnit (φ (s bF).1) := by
        have hVB : V ≤ B bF :=
          (hle.trans Set.inter_subset_right).trans (show V₀ ≤ B bF from Finset.inf_le (f := B) (Finset.mem_univ bF))
        have hu := X.toRingedSpace.isUnit_res_basicOpen ((s bF).1 : R)
        exact (res_res hVB (X.basicOpen_le _) _).symm ▸ hu.map (res hVB)
      have hb' := Ideal.mem_map_of_mem φ (hs bF)
      rw [Ideal.map_span, Set.image_singleton, map_mul] at hb'
      exact (Ideal.unit_mul_mem_iff_mem _ hsu).mp hb'
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem φ a.2
  refine ⟨V, hxV, φ a.1, ?_, fun y hy ↦ ?_⟩
  · intro e
    apply ha0
    apply germ_injective_of_isIntegral X x hx
    change germ hx a.1 = germ hx 0
    rw [← germ_res hVU hxV, e, map_zero, map_zero]
  · rw [sheafIdealAt_eq J y ⟨V,hV⟩ hy, hVmap, Ideal.map_span, Set.image_singleton]

private lemma exists_effective_divisor (X : Scheme) [IsIntegral X] [IsNoetherian X]
    (h : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (hd : 0 < topologicalKrullDim X) : Nonempty (EffectiveDivisor X) := by
  obtain ⟨U, p, hp⟩ := exists_affine_height_one X hd
  have hU : IsAffineOpen U.1 := U.2
  let z : X := hU.fromSpec p
  let Z : Closeds X := ⟨closure {z}, isClosed_closure⟩
  let J := Scheme.IdealSheafData.vanishingIdeal Z
  have hzZ : z ∈ Z := subset_closure (Set.mem_singleton z)
  have hzheight : @Order.coheight X (specializationOrder X).toPreorder z = 1 :=
    (fromSpec_coheight hU p).trans hp
  have hprime (x : X) (hxZ : x ∈ Z) (V : X.affineOpens) (hx : x ∈ V.1) :
      (sheafIdealAt J x).IsPrime ∧ (sheafIdealAt J x).height = 1 := by
    have hV : IsAffineOpen V.1 := V.2
    have hzV : z ∈ V.1 :=
      (specializes_iff_mem_closure.mpr (show x ∈ closure {z} from hxZ)).mem_open V.1.isOpen hx
    let q := hV.primeIdealOf ⟨z,hzV⟩
    have hq : hV.fromSpec q = z := hV.fromSpec_primeIdealOf ⟨z,hzV⟩
    have hpre : hV.fromSpec ⁻¹' ({z} : Set X) = {q} := by
      ext a
      change hV.fromSpec a ∈ ({z} : Set X) ↔ a ∈ ({q} : Set (PrimeSpectrum Γ(X,V)))
      simp only [Set.mem_singleton_iff]
      rw [← hq]
      exact hV.fromSpec.isOpenEmbedding.injective.eq_iff
    have hpreZ : hV.fromSpec ⁻¹' (Z : Set X) = closure {q} := by
      change hV.fromSpec ⁻¹' closure {z} = closure {q}
      exact (hV.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
        hV.fromSpec.continuous {z}).trans (congrArg closure hpre)
    have hJ : J.ideal V = q.asIdeal := by
      change PrimeSpectrum.vanishingIdeal (hV.fromSpec ⁻¹' (Z : Set X)) = q.asIdeal
      exact (congrArg PrimeSpectrum.vanishingIdeal hpreZ).trans
        ((PrimeSpectrum.vanishingIdeal_closure _).trans (PrimeSpectrum.vanishingIdeal_singleton _))
    have hqheight : q.asIdeal.height = 1 := by
      rw [← fromSpec_coheight hV q, hq]
      exact hzheight
    let A := hV.primeIdealOf ⟨x,hx⟩
    have hA : hV.fromSpec A ∈ Z := (hV.fromSpec_primeIdealOf ⟨x,hx⟩).symm ▸ hxZ
    have hql : q.asIdeal ≤ A.asIdeal := by
      intro a ha
      rw [← hJ] at ha
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha A hA
    let S := X.presheaf.stalk x
    letI : Algebra Γ(X,V) S := X.presheaf.algebra_section_stalk ⟨x,hx⟩
    letI : IsLocalization.AtPrime S A.asIdeal := hV.isLocalization_stalk ⟨x,hx⟩
    letI : q.asIdeal.IsPrime := q.isPrime
    have hdis : Disjoint (A.asIdeal.primeCompl : Set Γ(X,V)) (q.asIdeal : Set Γ(X,V)) :=
      Set.disjoint_left.mpr fun a ha hqa ↦ ha (hql hqa)
    have hmap : sheafIdealAt J x = q.asIdeal.map (algebraMap Γ(X,V) S) := by
      rw [sheafIdealAt_eq J x V hx, hJ]
      rfl
    rw [hmap]
    exact ⟨IsLocalization.isPrime_of_isPrime_disjoint A.asIdeal.primeCompl S _ q.isPrime hdis,
      (IsLocalization.height_map_of_disjoint A.asIdeal.primeCompl q.asIdeal hdis).trans hqheight⟩
  refine ⟨⟨sheafIdealAt J, ?_, ?_⟩⟩
  · intro x
    by_cases hx : x ∈ Z
    · obtain ⟨V, hV, hxV, _⟩ :=
        exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
      let W : X.affineOpens := ⟨V,hV⟩
      obtain ⟨hp, h1⟩ := hprime x hx W hxV
      letI := hp
      letI := h x
      exact spread_principal J x W hxV
        (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h1)
        (Ideal.ne_bot_of_height_eq_one h1)
    · let W : X.Opens := ⟨(Z : Set X)ᶜ, Z.isClosed.isOpen_compl⟩
      obtain ⟨V, hV, hxV, hVW⟩ :=
        exists_isAffineOpen_mem_and_subset (show x ∈ W from hx)
      let A : X.affineOpens := ⟨V,hV⟩
      have hpre : hV.fromSpec ⁻¹' (Z : Set X) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hmem : hV.fromSpec y ∈ V :=
          (Set.ext_iff.mp hV.range_fromSpec _).mp ⟨y,rfl⟩
        exact hVW hmem hy
      have hJ : J.ideal A = ⊤ := by
        change PrimeSpectrum.vanishingIdeal (hV.fromSpec ⁻¹' (Z : Set X)) = ⊤
        exact (congrArg PrimeSpectrum.vanishingIdeal hpre).trans PrimeSpectrum.vanishingIdeal_empty
      have htop : sheafIdealAt J x = ⊤ := by rw [sheafIdealAt_eq J x A hxV, hJ, Ideal.map_top]
      exact spread_principal J x A hxV (htop.symm ▸ (inferInstance : (⊤ : Ideal (X.presheaf.stalk x)).IsPrincipal))
        (htop.symm ▸ top_ne_bot)
  · have hzU : z ∈ U.1 := (Set.ext_iff.mp hU.range_fromSpec _).mp ⟨p,rfl⟩
    exact ⟨z, (hprime z hzZ U hzU).1.ne_top⟩

private noncomputable def sectionValue {X : Scheme} {D : EffectiveDivisor X} {m : ℕ}
    {U : X.Opens} (s : Γ(idealModule D m, U)) : Γ(X, U) := s.val

private lemma ideal_app_naturality {X : Scheme} {D : EffectiveDivisor X} {m n : ℕ}
    (φ : idealModule D m ⟶ idealModule D n) {U V : X.Opens} (h : V ≤ U)
    (a : Γ(idealModule D m, U)) :
    (φ.app V ((idealModule D m).presheaf.map (homOfLE h).op a)).val =
      res h (φ.app U a).val := by
  exact congrArg Subtype.val (ConcreteCategory.congr_hom
    (φ.mapPresheaf.naturality (homOfLE h).op) a)

private lemma ideal_locally_scalar {X : Scheme} [IsIntegral X]
    {D : EffectiveDivisor X} {m n : ℕ} (hmn : m ≤ n)
    (φ : idealModule D m ⟶ idealModule D n) {U : X.Opens}
    {t : Γ(X, U)} (ht : t ≠ 0)
    (hgen : ∀ (x : X) (hx : x ∈ U), D.ideal x = Ideal.span {germ hx t}) :
    ∃ a : Γ(X, U), ∀ (V : X.Opens) (h : V ≤ U) (s : Γ(idealModule D m, V)),
      (φ.app V s).val = res h a * sectionValue s := by
  let c : Γ(idealModule D m, U) :=
    ⟨t^m, (mem_sectionIdeal_iff_dvd D m (le_refl U) ht hgen _).2 (by
      change (X.presheaf.map (𝟙 (op U)) t)^m ∣ t^m
      simp)⟩
  have hpow : (φ.app U c).val ∈ sectionIdeal D m U :=
    (mem_sectionIdeal (D := D)).2 fun x hx ↦
      Ideal.pow_le_pow_right hmn ((mem_sectionIdeal (D := D)).1 (φ.app U c).property x hx)
  have hdiv := (mem_sectionIdeal_iff_dvd D m (le_refl U) ht hgen _).1 hpow
  obtain ⟨a, ha⟩ : t^m ∣ (φ.app U c).val := by
    simpa [res] using hdiv
  refine ⟨a, fun V h s ↦ ?_⟩
  obtain ⟨b, hb⟩ := (mem_sectionIdeal_iff_dvd D m h ht hgen s.val).1 s.property
  let cV : Γ(idealModule D m, V) := (idealModule D m).presheaf.map (homOfLE h).op c
  have hcV : sectionValue cV = res h (t^m) := rfl
  have hs : s = b • cV := by
    apply Subtype.ext
    change s.val = b * sectionValue cV
    rw [hcV, map_pow, mul_comm]
    exact hb
  have hc := ideal_app_naturality φ h c
  have hcv : sectionValue (φ.app V cV) = res h (t^m * a) := hc.trans (congrArg (res h) ha)
  rw [hs, Scheme.Modules.Hom.app_smul]
  change b * sectionValue (φ.app V cV) = res h a * (b * sectionValue cV)
  rw [hcV, hcv, map_mul]
  ac_rfl

private lemma ideal_scalar {X : Scheme} [IsIntegral X] {D : EffectiveDivisor X}
    {m n : ℕ} (hmn : m ≤ n) (φ : idealModule D m ⟶ idealModule D n) :
    ∃ a : Γ(X, ⊤), ∀ (V : X.Opens) (s : Γ(idealModule D m, V)),
      (φ.app V s).val = res le_top a * sectionValue s := by
  choose U hx t ht hgen using D.local_generator
  choose a ha using fun x ↦ ideal_locally_scalar hmn φ (ht x) (hgen x)
  have hc : X.presheaf.IsCompatible U a := by
    intro x y
    change res inf_le_left (a x) = res inf_le_right (a y)
    let V := U x ⊓ U y
    let c : Γ(idealModule D m, V) :=
      ⟨(res inf_le_left (t x))^m,
        (mem_sectionIdeal_iff_dvd D m inf_le_left (ht x) (hgen x) _).2 (dvd_refl _)⟩
    exact mul_right_cancel_section (res_pow_ne_zero inf_le_left (ht x) m)
      ((ha x V inf_le_left c).symm.trans (ha y V inf_le_right c))
  obtain ⟨b, hb, _⟩ := X.sheaf.existsUnique_gluing' U ⊤
    (fun _ ↦ homOfLE le_top) (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩) a hc
  change Γ(X, ⊤) at b
  refine ⟨b, fun V s ↦ ?_⟩
  have hw : V ≤ ⨆ x : X, V ⊓ U x := fun x hxV ↦ Opens.mem_iSup.mpr ⟨x, hxV, hx x⟩
  apply X.sheaf.eq_of_locally_eq' (fun x ↦ V ⊓ U x) V (fun _ ↦ homOfLE inf_le_left) hw
  intro x
  have hbx : res le_top b = a x := hb x
  change res inf_le_left (φ.app V s).val = res inf_le_left (res le_top b * sectionValue s)
  rw [← ideal_app_naturality φ inf_le_left s, ha x _ inf_le_right,
    map_mul, res_res, ← hbx, res_res]
  rfl

private lemma ideal_not_iso {X : Scheme} [IsIntegral X] (hfield : IsField Γ(X, ⊤))
    (D : EffectiveDivisor X) {m n : ℕ} (hmn : m < n) :
    ¬ Nonempty (idealModule D m ≅ idealModule D n) := by
  rintro ⟨e⟩
  obtain ⟨a, ha⟩ := ideal_scalar hmn.le e.hom
  obtain ⟨x, hx⟩ := D.nonempty_support
  obtain ⟨U, hxU, t, ht, hgen⟩ := D.local_generator x
  letI : Nonempty U := ⟨⟨x, hxU⟩⟩
  let c : Γ(idealModule D m, U) :=
    ⟨t^m, (mem_sectionIdeal_iff_dvd D m (le_refl U) ht hgen _).2 (by
      change (X.presheaf.map (𝟙 (op U)) t)^m ∣ t^m
      simp)⟩
  have ha0 : a ≠ 0 := by
    intro hz
    have hzero : (e.hom.app U c).val = 0 := by
      rw [ha, hz, map_zero]
      exact zero_mul (sectionValue c)
    have hc0 : c = 0 := (ConcreteCategory.bijective_of_isIso (e.hom.app U)).1
      (Subtype.ext (hzero.trans (by rw [map_zero]; rfl)))
    exact pow_ne_zero m ht (congrArg Subtype.val hc0)
  letI := hfield.toField
  have hua : IsUnit (res (show U ≤ (⊤ : X.Opens) from le_top) a) :=
    (isUnit_iff_ne_zero.mpr ha0).map _
  have hmem : t^m ∈ sectionIdeal D n U := by
    have hs : res le_top a * t^m ∈ sectionIdeal D n U := by
      exact (congrArg (fun q : Γ(X,U) ↦ q ∈ sectionIdeal D n U) (ha U c)).mp
        (e.hom.app U c).property
    obtain ⟨u, hu⟩ := hua
    rw [← hu] at hs
    have h := (sectionIdeal D n U).mul_mem_left (↑u⁻¹ : Γ(X, U)) hs
    simpa [← mul_assoc] using h
  have htm : t^n ∣ t^m := by
    simpa [res] using (mem_sectionIdeal_iff_dvd D n (le_refl U) ht hgen _).1 hmem
  have htd : t ∣ t^(n-m) := dvd_pow_self _ (by omega)
  have htunit : IsUnit t := by
    have hmul := (pow_add t m (n-m))
    rw [show m + (n-m) = n by omega] at hmul
    rw [hmul, mul_comm] at htm
    exact isUnit_of_dvd_one (htd.trans ((mul_dvd_mul_iff_right (pow_ne_zero m ht)).mp
      (show t^(n-m) * t^m ∣ 1 * t^m by simpa using htm)))
  exact hx ((hgen x hxU).trans (Ideal.span_singleton_eq_top.mpr (htunit.map (germ hxU))))

private lemma infinite_picard_of_divisor {X : Scheme} [IsIntegral X]
    (hfield : IsField Γ(X, ⊤)) (D : EffectiveDivisor X) : Infinite (Picard X) := by
  let L (m : ℕ) : LineBundle X := ⟨idealModule D m, fun x ↦ by
    obtain ⟨U, hx, t, ht, hgen⟩ := D.local_generator x
    exact ⟨U, hx, trivialOn D m ht hgen⟩⟩
  apply Infinite.of_injective (fun m ↦ Quotient.mk (lineBundleIso X) (L m))
  intro m n he
  have he' : Nonempty (idealModule D m ≅ idealModule D n) := Quotient.exact he
  rcases lt_trichotomy m n with h | h | h
  · exact (ideal_not_iso hfield D h he').elim
  · exact h
  · obtain ⟨e⟩ := he'
    exact (ideal_not_iso hfield D h ⟨e.symm⟩).elim

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330000.main) := by
  rintro ⟨X, f, hconn, hsm, hpr, hdim, hfin, _⟩
  letI : ConnectedSpace X := hconn
  letI : Smooth f := hsm
  letI : IsProper f := hpr
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian X := ⟨⟩
  letI : IsIntegral X := OMA.integral_of_stalk_domains X fun x ↦ (OMA.smooth_stalk_factorial f x).1
  obtain ⟨D⟩ := OMA.exists_effective_divisor X (fun x ↦ (OMA.smooth_stalk_factorial f x).2) hdim
  letI : Infinite (Picard X) :=
    OMA.infinite_picard_of_divisor (isField_of_universallyClosed ℂ f) D
  exact not_finite (Picard X)
