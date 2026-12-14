import OMAStatements.S_mo_248598
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-
Crux. For every field k, every irreducible scheme Y with a smooth, quasi-compact,
separated morphism f to Spec k, every z in cycles f 1, and every point y of Y
whose stalk has Krull dimension one, the order in the stalk at y of the
endpoint ratio of the generic-fibre restriction of z equals the coefficient
of boundary f 0 z at the prime divisor of the zero-simplex above y.
The endpoint ratio multiplies P(1) / P(0), raised to the coefficient of
each generic-fibre prime with equation P. The boundary uses the order at
face 0 (t = 1) minus the order at face 1 (t = 0).
-/

universe u

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct
open OMA.S_mo_248598


private theorem etale_isReduced {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [Algebra.Etale R S] : IsReduced S := by
  haveI : IsReduced (FractionRing R ⊗[R] S) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing R) _
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : S →ₐ[R] FractionRing R ⊗[R] S)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R _))

private theorem smooth_isIntegral {k : Type u} [Field k] {Y : Scheme.{u}}
    [IrreducibleSpace Y] (f : Y ⟶ Spec (CommRingCat.of k)) [Smooth f] : IsIntegral Y := by
  haveI hstalk (x : Y) : IsReduced (Y.presheaf.stalk x) := by
    obtain ⟨U, hU, V, hV, hx, hUV, h⟩ := Smooth.exists_isStandardSmooth f x
    haveI : Nonempty U := ⟨⟨f x, hUV hx⟩⟩
    obtain ⟨n, g, _, hg⟩ := h.exists_etale_mvPolynomial
    letI := g.toAlgebra
    haveI := hg.toAlgebra
    haveI : IsReduced Γ(Y, V) := etale_isReduced (R := MvPolynomial (Fin n) Γ(Spec (CommRingCat.of k), U))
    letI := (Y.presheaf.germ V x hx).hom.toAlgebra
    haveI := hV.isLocalization_stalk ⟨x, hx⟩
    exact isReduced_localizationPreserves (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ inferInstance
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨inferInstance, isReduced_of_isReduced_stalk _⟩

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Polynomial
open OMA.S_mo_248598

variable {k : Type u} [Field k]

private noncomputable def faceMap (n : ℕ) (i : Fin (n + 2)) :
    MvPolynomial (Fin (n + 1)) k →+* MvPolynomial (Fin n) k :=
  MvPolynomial.eval₂Hom MvPolynomial.C (faceSubstitution n i)

private theorem faceMap_surjective (n : ℕ) (i : Fin (n + 2)) :
    Function.Surjective (faceMap (k := k) n i) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c, by simp [faceMap]⟩
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', map_add _ _ _⟩
  | mul_X p j hp =>
    obtain ⟨p', rfl⟩ := hp
    have hj : ∃ l : Fin (n + 1), faceSubstitution (k := k) n i l = MvPolynomial.X j := by
      by_cases h : j.val + 1 < i.val
      · refine ⟨j.castSucc, ?_⟩
        have hne : j.castSucc.succ ≠ i := fun e => h.ne (congrArg Fin.val e)
        simp [faceSubstitution, hne, h, coordinate]
      · refine ⟨j.succ, ?_⟩
        have hne : j.succ.succ ≠ i := by
          intro e
          have he := congrArg Fin.val e
          simp only [Fin.val_succ] at he
          omega
        have hnlt : ¬ j.val + 1 + 1 < i.val := by omega
        simp [faceSubstitution, hne, hnlt, coordinate]
    obtain ⟨l, hl⟩ := hj
    exact ⟨p' * MvPolynomial.X l, by simp [map_mul, faceMap, hl]⟩

private theorem face_isClosedImmersion {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) (n : ℕ) (i : Fin (n + 2)) :
    IsClosedImmersion (face f n i) := by
  let g := Spec.map (CommRingCat.ofHom (faceMap (k := k) n i))
  have hg : g ≫ simplexProjection k (n + 1) = simplexProjection k n := by
    have h : (faceMap (k := k) n i).comp MvPolynomial.C = MvPolynomial.C :=
      RingHom.ext fun c => MvPolynomial.eval₂Hom_C _ _ c
    simp only [g, simplexProjection, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  have hs : face f n i ≫ pullback.snd f (simplexProjection k (n + 1)) =
      pullback.snd f (simplexProjection k n) ≫ g := by
    simp only [face, pullback.map, pullback.lift_snd, g, faceMap]
  have ht : face f n i ≫ pullback.fst f (simplexProjection k (n + 1)) =
      pullback.fst f (simplexProjection k n) := by
    simp only [face, pullback.map, pullback.lift_fst, Category.comp_id]
  have pb : IsPullback (pullback.snd f (simplexProjection k n)) (face f n i)
      g (pullback.snd f (simplexProjection k (n + 1))) :=
    IsPullback.of_bot (by rw [ht, hg]; exact (IsPullback.of_hasPullback _ _).flip)
      hs.symm (IsPullback.of_hasPullback _ _).flip
  have hclosed : IsClosedImmersion g :=
    IsClosedImmersion.spec_of_surjective _ (faceMap_surjective n i)
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) pb hclosed

private noncomputable def edge (i : Fin 3) :
    MvPolynomial (Fin 2) k →+* k[X] :=
  (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingHom.comp (faceMap 1 i)

private theorem edge_C (i : Fin 3) (a : k) :
    edge i (MvPolynomial.C a) = Polynomial.C a := by
  simp [edge, faceMap, MvPolynomial.uniqueAlgEquiv_apply]

private theorem edge_X (i : Fin 3) (j : Fin 2) :
    edge (k := k) i (MvPolynomial.X j) =
      ![![1 - Polynomial.X, Polynomial.X], ![0, Polynomial.X], ![Polynomial.X, 0]] i j := by
  have hs : faceSubstitution (k := k) 1 i j =
      ![![1 - MvPolynomial.X 0, MvPolynomial.X 0], ![0, MvPolynomial.X 0],
        ![MvPolynomial.X 0, 0]] i j := by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | change coordinate 1 (0 : Fin 2) = 1 - MvPolynomial.X 0
        simp [coordinate]
  rw [edge, RingHom.comp_apply, faceMap, MvPolynomial.eval₂Hom_X', hs]
  fin_cases i <;> fin_cases j <;> simp [MvPolynomial.uniqueAlgEquiv_apply]

private theorem triangle_interpolation (P : k[X]) (hP : P.eval 0 = 1)
    (a : k) (ha : P.eval 1 = a) :
    ∃ H : MvPolynomial (Fin 2) k,
      edge 0 H = Polynomial.C a ∧
      edge 1 H = 1 + Polynomial.C (a - 1) * Polynomial.X ∧
      edge 2 H = P := by
  have hd : Polynomial.X - Polynomial.C (1 : k) ∣ P - Polynomial.C a :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot, ha])
  obtain ⟨Q, hQ⟩ := hd
  have hQa : Q.eval 0 = a - 1 := by
    have eq := congrArg (Polynomial.eval 0) hQ
    simp [hP] at eq
    linear_combination eq
  let H := MvPolynomial.C a +
    (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) - 1) *
      Polynomial.toMvPolynomial (0 : Fin 2) Q
  have hcomp (i : Fin 3) : (edge (k := k) i).comp (Polynomial.toMvPolynomial (0 : Fin 2)).toRingHom =
      (Polynomial.aeval (edge (k := k) i (MvPolynomial.X (0 : Fin 2)))).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [edge_C]
    · simp
  have hlin : edge (k := k) 1 (MvPolynomial.X (0 : Fin 2)) = 0 := by simp [edge_X]
  have hid : edge (k := k) 2 (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := by simp [edge_X]
  have happ (i : Fin 3) : edge i (Polynomial.toMvPolynomial (0 : Fin 2) Q) =
      Polynomial.aeval (edge i (MvPolynomial.X (0 : Fin 2))) Q :=
    DFunLike.congr_fun (hcomp i) Q
  refine ⟨H, ?_, ?_, ?_⟩
  · simp [H, edge_C, edge_X, sub_add_cancel]
  · simp [H, edge_C, edge_X, happ, hlin, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, ← Polynomial.coe_evalRingHom, hQa]
    ring
  · simp [H, edge_C, edge_X, happ]
    rw [map_one] at hQ
    linear_combination -hQ

private theorem triangle_endpoints (H : MvPolynomial (Fin 2) k) :
    (edge 0 H).eval 0 = (edge 2 H).eval 1 ∧
    (edge 0 H).eval 1 = (edge 1 H).eval 1 ∧
    (edge 1 H).eval 0 = (edge 2 H).eval 0 := by
  have h02 : (Polynomial.evalRingHom (0 : k)).comp (edge 0) =
      (Polynomial.evalRingHom 1).comp (edge 2) := by
    apply MvPolynomial.ringHom_ext
    · simp [edge_C]
    · intro i
      fin_cases i <;> simp [edge_X]
  have h01 : (Polynomial.evalRingHom (1 : k)).comp (edge 0) =
      (Polynomial.evalRingHom 1).comp (edge 1) := by
    apply MvPolynomial.ringHom_ext
    · simp [edge_C]
    · intro i
      fin_cases i <;> simp [edge_X]
  have h12 : (Polynomial.evalRingHom (0 : k)).comp (edge 1) =
      (Polynomial.evalRingHom 0).comp (edge 2) := by
    apply MvPolynomial.ringHom_ext
    · simp [edge_C]
    · intro i
      fin_cases i <;> simp [edge_X]
  exact ⟨DFunLike.congr_fun h02 H, DFunLike.congr_fun h01 H, DFunLike.congr_fun h12 H⟩

private theorem triangle_ratio (H : MvPolynomial (Fin 2) k)
    (h0 : (edge 2 H).eval 0 ≠ 0) (h1 : (edge 2 H).eval 1 ≠ 0)
    (h2 : (edge 1 H).eval 1 ≠ 0) :
    ((edge 0 H).eval 1 / (edge 0 H).eval 0) /
      ((edge 1 H).eval 1 / (edge 1 H).eval 0) *
        ((edge 2 H).eval 1 / (edge 2 H).eval 0) = 1 := by
  obtain ⟨h02, h01, h12⟩ := triangle_endpoints H
  rw [h02, h01, h12]
  field_simp

end

section
open scoped nonZeroDivisors Polynomial AlgebraicGeometry
open Function Polynomial
open AlgebraicGeometry OMA.S_mo_248598


private theorem quotient_length_map {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (hg : Surjective g) (I : Ideal R) :
    Module.length R (R ⧸ (I ⊔ RingHom.ker g)) = Module.length S (S ⧸ I.map g) := by
  let q := (Ideal.Quotient.mk (I.map g)).comp g
  have hq : Surjective q := Ideal.Quotient.mk_surjective.comp hg
  have hker : RingHom.ker q = I ⊔ RingHom.ker g := by
    change Ideal.comap g (RingHom.ker (Ideal.Quotient.mk (I.map g))) = _
    rw [Ideal.mk_ker, Ideal.comap_map_of_surjective _ hg, RingHom.ker_eq_comap_bot]
  let e := (Ideal.quotEquivOfEq hker.symm).trans (q.quotientKerEquivOfSurjective hq)
  calc
    _ = Module.length (R ⧸ (I ⊔ RingHom.ker g)) (R ⧸ (I ⊔ RingHom.ker g)) :=
      Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
    _ = Module.length (S ⧸ I.map g) (S ⧸ I.map g) := by
      apply WithBot.coe_injective
      rw [Module.coe_length, Module.coe_length]
      exact Order.krullDim_eq_of_orderIso e.idealComapOrderIso.symm
    _ = _ := (Module.length_eq_of_surjective Ideal.Quotient.mk_surjective).symm

private theorem quotient_length_principal {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (hg : Surjective g) (x : R) :
    Module.length R (R ⧸ (Ideal.span {x} ⊔ RingHom.ker g)) = Ring.ord S (g x) := by
  rw [quotient_length_map g hg, Ideal.map_span, Set.image_singleton, Ring.ord]

private theorem order_of_endpoint_ratio
    {S K : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    [Ring.KrullDimLE 1 S] [Field K] [Algebra S K] [IsFractionRing S K]
    (x0 x1 : S) (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) :
    Ring.ordFrac S (K := K) (algebraMap S K x1 / algebraMap S K x0) =
      ((Multiplicative.ofAdd
        ((Ring.ord S x1).toNat - (Ring.ord S x0).toNat : ℤ) : Multiplicative ℤ) :
        WithZero (Multiplicative ℤ)) := by
  rw [map_div₀]
  rw [Ring.ordFrac_eq_ord S h1, Ring.ordFrac_eq_ord S h0]
  have hc (y : S) (hy : y ≠ 0) :
      Ring.ordMonoidWithZeroHom S y =
        (Multiplicative.ofAdd ((Ring.ord S y).toNat : ℤ) : Multiplicative ℤ) :=
    Ring.ordMonoidWithZeroHom_eq_coe S (mem_nonZeroDivisors_of_ne_zero hy)
      (ENat.coe_toNat (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hy))).symm
  rw [hc _ h1, hc _ h0, ← WithZero.coe_div]
  rfl

private theorem intersectionMultiplicity_eq_order {X Z : Scheme.{u}} (ι : Z ⟶ X)
    [SurjectiveOnStalks ι] (x : X) (a : Z) (w : X.presheaf.stalk (ι a))
    (hprincipal : ∀ h : x ⤳ ι a,
      Ideal.comap (X.presheaf.stalkSpecializes h).hom
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) = Ideal.span {w})
    (hunit : ¬ x ⤳ ι a → IsUnit (ι.stalkMap a w)) :
    intersectionMultiplicity ι x a = (Ring.ord (Z.presheaf.stalk a) (ι.stalkMap a w)).toNat := by
  classical
  unfold intersectionMultiplicity
  split
  next h =>
    dsimp only
    rw [hprincipal h]
    exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ))
      (quotient_length_principal (ι.stalkMap a).hom (ι.stalkMap_surjective a) w)
  next h =>
    rw [Ring.ord_of_isUnit (hunit h)]
    rfl

end

section
open scoped nonZeroDivisors Polynomial
open Polynomial

private theorem primitive_equation {R K : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    (P : K[X]) (hP : P ≠ 0) :
    ∃ (Q : R[X]) (c : K), Q.IsPrimitive ∧ c ≠ 0 ∧
      Q.map (algebraMap R K) = C c * P := by
  let G : R[X] := IsLocalization.integerNormalization R⁰ P
  obtain ⟨d, hd, heq⟩ := IsLocalization.integerNormalization_spec R⁰ P
  change G.map (algebraMap R K) = _ at heq
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at heq
  have hdK : algebraMap R K d ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero hd ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  have hG : G ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at heq
    exact (mul_ne_zero (C_ne_zero.mpr hdK) hP) heq.symm
  have hcK : algebraMap R K G.content ≠ 0 := fun h =>
    hG (content_eq_zero_iff.mp ((IsFractionRing.injective R K) (h.trans (map_zero _).symm)))
  refine ⟨G.primPart, algebraMap R K d / algebraMap R K G.content,
    G.isPrimitive_primPart, div_ne_zero hdK hcK, ?_⟩
  have hsplit := congrArg (Polynomial.map (algebraMap R K)) G.eq_C_content_mul_primPart
  rw [heq, Polynomial.map_mul, Polynomial.map_C] at hsplit
  apply mul_left_cancel₀ (C_ne_zero.mpr hcK)
  rw [← hsplit, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hcK]

private theorem primitive_contraction {R K : Type*} [CommRing R] [IsDomain R]
    [IsGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    (Q : R[X]) (hQ : Q.IsPrimitive) (P : K[X])
    (c : K) (hc : c ≠ 0) (h : Q.map (algebraMap R K) = C c * P) :
    Ideal.comap (Polynomial.mapRingHom (algebraMap R K)) (Ideal.span {P}) = Ideal.span {Q} := by
  have hdiv : ∀ p : K[X], C c * P ∣ p ↔ P ∣ p := by
    intro p
    have hu : IsUnit (C c) := (isUnit_iff_ne_zero.mpr hc : IsUnit c).map C
    constructor
    · exact (dvd_mul_left P (C c)).trans
    · rintro ⟨g, rfl⟩
      refine ⟨C c⁻¹ * g, ?_⟩
      rw [mul_mul_mul_comm, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  ext p
  change p.map (algebraMap R K) ∈ Ideal.span {P} ↔ p ∈ Ideal.span {Q}
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    hQ.dvd_iff_fraction_map_dvd_fraction_map K, h, hdiv]

private theorem primitive_eval_ratio {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (Q : R[X]) (P : K[X]) (c : K) (hc : c ≠ 0)
    (h : Q.map (algebraMap R K) = C c * P) :
    algebraMap R K (Q.eval 1) / algebraMap R K (Q.eval 0) = P.eval 1 / P.eval 0 := by
  have heval (x : R) : algebraMap R K (Q.eval x) = c * P.eval (algebraMap R K x) := by
    have he := congrArg (Polynomial.eval (algebraMap R K x)) h
    simpa [Polynomial.eval_map, ← Polynomial.hom_eval₂] using he
  rw [heval, heval, map_one, map_zero, mul_div_mul_left _ _ hc]

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct Polynomial
open OMA.S_mo_248598

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

private noncomputable def simplexSpecIso (n : ℕ) :
    simplexOver (Spec.map (CommRingCat.ofHom (algebraMap k A))) n ≅
      Spec (CommRingCat.of (MvPolynomial (Fin n) A)) :=
  pullbackSpecIso k A (MvPolynomial (Fin n) k) ≪≫
    Scheme.Spec.mapIso
      (MvPolynomial.algebraTensorAlgEquiv k A).symm.toRingEquiv.toCommRingCatIso.op

private theorem simplexSpecIso_fst (n : ℕ) :
    (simplexSpecIso (k := k) (A := A) n).hom ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) (simplexProjection k n) := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k A
  change (pullbackSpecIso k A (MvPolynomial (Fin n) k)).hom ≫
    Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = _
  have h : e.symm.toRingHom.comp MvPolynomial.C =
      Algebra.TensorProduct.includeLeftRingHom := by
    ext x
    exact e.symm.commutes x
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h, pullbackSpecIso_hom_fst]
  rfl

private theorem simplexSpecIso_snd (n : ℕ) :
    (simplexSpecIso (k := k) (A := A) n).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k A))) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) (simplexProjection k n) := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k A
  change (pullbackSpecIso k A (MvPolynomial (Fin n) k)).hom ≫
    Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k A))) = _
  have h : e.symm.toRingHom.comp (MvPolynomial.map (algebraMap k A)) =
      (Algebra.TensorProduct.includeRight : MvPolynomial (Fin n) k →ₐ[k] _).toRingHom :=
    RingHom.ext fun p => MvPolynomial.algebraTensorAlgEquiv_symm_map k A p
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  exact pullbackSpecIso_hom_snd k A (MvPolynomial (Fin n) k)


private noncomputable def simplexBaseMap {Y Z : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) (e : Z ⟶ Y) (n : ℕ) :
    simplexOver (e ≫ f) n ⟶ simplexOver f n :=
  pullback.map (e ≫ f) (simplexProjection k n) f (simplexProjection k n)
    e (𝟙 _) (𝟙 _) (by simp) (by simp)

private theorem simplexBaseMap_isPullback {Y Z : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) (e : Z ⟶ Y) (n : ℕ) :
    IsPullback (pullback.fst (e ≫ f) (simplexProjection k n)) (simplexBaseMap f e n)
      e (pullback.fst f (simplexProjection k n)) := by
  have hfst : simplexBaseMap f e n ≫ pullback.fst f (simplexProjection k n) =
      pullback.fst (e ≫ f) (simplexProjection k n) ≫ e := by
    simp only [simplexBaseMap, pullback.map, pullback.lift_fst]
  have hsnd : simplexBaseMap f e n ≫ pullback.snd f (simplexProjection k n) =
      pullback.snd (e ≫ f) (simplexProjection k n) := by
    simp only [simplexBaseMap, pullback.map, pullback.lift_snd, Category.comp_id]
  refine IsPullback.of_bot ?_ hfst.symm (IsPullback.of_hasPullback _ _)
  rw [hsnd]
  exact IsPullback.of_hasPullback _ _

private theorem simplexBaseMap_isOpenImmersion {Y Z : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) (e : Z ⟶ Y) [IsOpenImmersion e] (n : ℕ) :
    IsOpenImmersion (simplexBaseMap f e n) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (simplexBaseMap_isPullback f e n) inferInstance


private theorem simplexBaseMap_isPreimmersion {Y Z : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) (e : Z ⟶ Y) [IsPreimmersion e] (n : ℕ) :
    IsPreimmersion (simplexBaseMap f e n) :=
  MorphismProperty.of_isPullback (P := @IsPreimmersion) (simplexBaseMap_isPullback f e n)
    inferInstance

private theorem simplexBaseMap_range {Y Z : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) (e : Z ⟶ Y) (n : ℕ) :
    Set.range (simplexBaseMap f e n) =
      (pullback.fst f (simplexProjection k n)) ⁻¹' Set.range e := by
  let p := (simplexBaseMap_isPullback f e n)
  rw [← p.isoPullback_hom_snd]
  change Set.range ((pullback.snd e (pullback.fst f (simplexProjection k n))) ∘ p.isoPullback.hom) = _
  have hs : Function.Surjective p.isoPullback.hom := by
    intro x
    exact ⟨p.isoPullback.inv x, congrArg (fun m : pullback e (pullback.fst f (simplexProjection k n)) ⟶
      pullback e (pullback.fst f (simplexProjection k n)) => m x) p.isoPullback.inv_hom_id⟩
  rw [Set.range_comp, hs.range_eq, Set.image_univ, Scheme.Pullback.range_snd]

private theorem face_baseMap {Y Z : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of k))
    (e : Z ⟶ Y) (n : ℕ) (i : Fin (n + 2)) :
    face (e ≫ f) n i ≫ simplexBaseMap f e (n + 1) =
      simplexBaseMap f e n ≫ face f n i := by
  apply pullback.hom_ext <;> simp only [face, simplexBaseMap, pullback.map, Category.assoc,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd,
    Category.comp_id, Category.id_comp]

private theorem vertex_baseMap {Y Z : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of k))
    (e : Z ⟶ Y) (n : ℕ) (i : Fin (n + 1)) :
    vertex (e ≫ f) n i ≫ simplexBaseMap f e n = e ≫ vertex f n i := by
  apply pullback.hom_ext <;> simp only [vertex, simplexBaseMap, pullback.map, Category.assoc,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_fst, pullback.lift_snd,
    Category.comp_id, Category.id_comp]

private theorem simplexSpecIso_inv_fst (n : ℕ) :
    (simplexSpecIso (k := k) (A := A) n).inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) (simplexProjection k n) =
      Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
  rw [← simplexSpecIso_fst, Iso.inv_hom_id_assoc]

private theorem simplexSpecIso_inv_snd (n : ℕ) :
    (simplexSpecIso (k := k) (A := A) n).inv ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) (simplexProjection k n) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k A))) := by
  rw [← simplexSpecIso_snd, Iso.inv_hom_id_assoc]

private noncomputable def affineCoordinate (A : Type u) [CommRing A]
    (n : ℕ) (i : Fin (n + 1)) : MvPolynomial (Fin n) A :=
  Fin.cases (1 - ∑ j : Fin n, MvPolynomial.X j) MvPolynomial.X i

private noncomputable def affineFaceSubstitution (A : Type u) [CommRing A]
    (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) : MvPolynomial (Fin n) A :=
  if j.succ = i then 0
  else if h : j.succ.val < i.val then
    affineCoordinate A n ⟨j.succ.val, by have := i.isLt; omega⟩
  else affineCoordinate A n j

private noncomputable def affineFaceCoefficient (A : Type u) [CommRing A]
    (n : ℕ) (i : Fin (n + 2)) : MvPolynomial (Fin (n + 1)) A →+* MvPolynomial (Fin n) A :=
  MvPolynomial.eval₂Hom MvPolynomial.C (affineFaceSubstitution A n i)

private theorem map_affineCoordinate {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (j : Fin (n + 1)) :
    MvPolynomial.map φ (affineCoordinate R n j) = affineCoordinate S n j := by
  cases j using Fin.cases <;> simp [affineCoordinate]

private theorem map_faceSubstitution (φ : k →+* A) (n : ℕ)
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    MvPolynomial.map φ (faceSubstitution (k := k) n i j) = affineFaceSubstitution A n i j := by
  change MvPolynomial.map φ (affineFaceSubstitution k n i j) = _
  unfold affineFaceSubstitution
  split <;> try simp only [map_zero]
  split <;> apply map_affineCoordinate

private theorem simplexSpecIso_face (n : ℕ) (i : Fin (n + 2)) :
    face (Spec.map (CommRingCat.ofHom (algebraMap k A))) n i ≫
        (simplexSpecIso (k := k) (A := A) (n + 1)).hom =
      (simplexSpecIso (k := k) (A := A) n).hom ≫
        Spec.map (CommRingCat.ofHom (affineFaceCoefficient A n i)) := by
  apply (cancel_mono (simplexSpecIso (k := k) (A := A) (n + 1)).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · simp only [Category.assoc, simplexSpecIso_inv_fst, face, pullback.map, pullback.lift_fst,
      Category.id_comp, Category.comp_id, ← Spec.map_comp_assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    have h : (affineFaceCoefficient A n i).comp MvPolynomial.C = MvPolynomial.C := by
      ext a
      simp [affineFaceCoefficient]
    rw [h, simplexSpecIso_fst]
  · simp only [Category.assoc, simplexSpecIso_inv_snd, face, pullback.map, pullback.lift_snd,
      Category.id_comp, Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [← simplexSpecIso_snd, Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    apply MvPolynomial.ringHom_ext
    · simp [affineFaceCoefficient]
    · intro j
      simp [affineFaceCoefficient, map_faceSubstitution]

private theorem simplexProjection_zero_isIso : IsIso (simplexProjection k 0) := by
  rw [simplexProjection, ← MvPolynomial.isEmptyRingEquiv_symm_toRingHom]
  exact (Scheme.Spec.mapIso
    (MvPolynomial.isEmptyRingEquiv k (Fin 0)).symm.toCommRingCatIso.op).isIso_hom

private theorem simplexZeroFst_isIso {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of k)) :
    IsIso (pullback.fst f (simplexProjection k 0)) := by
  haveI := simplexProjection_zero_isIso (k := k)
  infer_instance

private theorem simplexZeroFst_eq {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of k)) :
    vertex f 0 0 ≫ pullback.fst f (simplexProjection k 0) = 𝟙 Y := by
  exact pullback.lift_fst _ _ _

private noncomputable def simplexOneSpecIso :
    simplexOver (Spec.map (CommRingCat.ofHom (algebraMap k A))) 1 ≅
      Spec (CommRingCat.of A[X]) :=
  simplexSpecIso 1 ≪≫ Scheme.Spec.mapIso
    (MvPolynomial.uniqueAlgEquiv A (Fin 1)).symm.toRingEquiv.toCommRingCatIso.op

private theorem affineFaceCoefficient_zero (i : Fin 2) :
    (MvPolynomial.isEmptyRingEquiv A (Fin 0)).toRingHom.comp
      ((affineFaceCoefficient A 0 i).comp
        (MvPolynomial.uniqueAlgEquiv A (Fin 1)).symm.toRingHom) =
      Polynomial.evalRingHom (if i = 0 then (1 : A) else 0) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [affineFaceCoefficient, MvPolynomial.coeff_C]
    exact MvPolynomial.coeff_zero_C a
  · fin_cases i <;> simp [affineFaceCoefficient, affineFaceSubstitution, affineCoordinate]

private theorem simplexSpecIso_zero_fst :
    (simplexSpecIso (k := k) (A := A) 0).hom ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm.toRingHom) =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        (simplexProjection k 0) := by
  rw [MvPolynomial.isEmptyRingEquiv_symm_toRingHom, simplexSpecIso_fst]

private theorem simplexOneSpecIso_face (i : Fin 2) :
    face (Spec.map (CommRingCat.ofHom (algebraMap k A))) 0 i ≫
        (simplexOneSpecIso (k := k) (A := A)).hom =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) (simplexProjection k 0) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (if i = 0 then (1 : A) else 0))) := by
  change (face _ 0 i ≫ (simplexSpecIso 1).hom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv A (Fin 1)).symm.toRingHom) = _
  rw [simplexSpecIso_face, ← simplexSpecIso_zero_fst, Category.assoc, Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (affineFaceCoefficient A 0 i).comp
      (MvPolynomial.uniqueAlgEquiv A (Fin 1)).symm.toRingHom =
      (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm.toRingHom.comp
        (Polynomial.evalRingHom (if i = 0 then (1 : A) else 0)) := by
    rw [← affineFaceCoefficient_zero]
    apply RingHom.ext
    intro q
    change _ = (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm
      ((MvPolynomial.isEmptyRingEquiv A (Fin 0)) _)
    rw [RingEquiv.symm_apply_apply]
  rw [h]

end

section
open scoped nonZeroDivisors

private theorem divisibility_obstruction {R : Type*} [CommRing R] [IsNoetherianRing R]
    (a b : R) (h : ¬ b ∣ a) :
    ∃ P : Ideal R, IsAssociatedPrime P (R ⧸ Ideal.span {b}) ∧
      ∀ s : R, b ∣ s * a → s ∈ P := by
  let I : Ideal R := Ideal.span {b}
  have ha : Ideal.Quotient.mk I a ≠ 0 := by
    simpa [I, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] using h
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ ha
  refine ⟨P, hP, fun s hs => hle ?_⟩
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change Ideal.Quotient.mk I s * Ideal.Quotient.mk I a = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hs

private theorem associated_prime_excludes_regular_pair {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {b : R} (hb : b ≠ 0) {P : Ideal R}
    (hP : IsAssociatedPrime P (R ⧸ Ideal.span {b})) {r s : R}
    (hr : r ∈ P) (hs : s ∈ P) (hr0 : r ≠ 0)
    (hreg : ∀ v : R, r ∣ s * v → r ∣ v) : False := by
  let I : Ideal R := Ideal.span {b}
  obtain ⟨hprime, z, heq⟩ := isAssociatedPrime_iff.mp hP
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hx : ¬ b ∣ x := by
    intro hx
    apply hprime.ne_top
    rw [heq]
    have hz : Ideal.Quotient.mk I x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx)
    change (⊥ : Submodule R (R ⧸ I)).colon {Ideal.Quotient.mk I x} = ⊤
    simp [hz]
  have hm (y : R) (hy : y ∈ P) : b ∣ y * x := by
    rw [heq, Submodule.mem_colon_singleton, Submodule.mem_bot] at hy
    change Ideal.Quotient.mk I y * Ideal.Quotient.mk I x = 0 at hy
    rwa [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
  obtain ⟨c, hc⟩ := hm r hr
  obtain ⟨d, hd⟩ := hm s hs
  have hcd : s * c = r * d := by
    apply mul_left_cancel₀ hb
    rw [mul_left_comm b s, ← hc, mul_left_comm b r, ← hd]
    ring
  obtain ⟨v, hv⟩ := hreg c ⟨d, hcd⟩
  apply hx
  refine ⟨v, mul_left_cancel₀ hr0 ?_⟩
  rw [hc, hv, mul_left_comm]

end

section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry


private theorem etale_at_height_one {R S : Type*} [CommRing R] [CommRing S] [IsDomain R]
    [IsDomain S] [UniqueFactorizationMonoid R] [IsNoetherianRing R] [IsNoetherianRing S] [Algebra R S]
    [Algebra.Etale R S] (P : Ideal S) [P.IsPrime] (hP : P.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  let p := P.under R
  haveI : p.IsPrime := ‹P.IsPrime›.under R
  haveI : P.LiesOver p := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p P
  have hmap := ((Algebra.isUnramifiedAt_iff_map_eq R p P).mp inferInstance).2
  have hfield : ¬ IsField (Localization.AtPrime P) :=
    IsLocalization.AtPrime.not_isField S (P.ne_bot_of_height_eq_one hP) _
  have hne : p ≠ ⊥ := by
    intro hp
    apply hfield
    exact IsLocalRing.isField_iff_maximalIdeal_eq.mpr (by simpa [hp] using hmap.symm)
  have hle : p.height ≤ 1 := by
    rw [← hP, Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P]
    exact self_le_add_right _ _
  have hp : p.height = 1 := le_antisymm hle
    (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hne))
  haveI := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hp
  have hmax : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).IsPrincipal :=
    hmap ▸ inferInstanceAs (p.map (algebraMap R (Localization.AtPrime P))).IsPrincipal
  exact ((IsDiscreteValuationRing.TFAE _ hfield).out 4 0).mp hmax

private theorem smooth_stalk_DVR {k : Type u} [Field k] {Y : Scheme.{u}}
    [IsIntegral Y] (f : Y ⟶ Spec (CommRingCat.of k)) [Smooth f] (x : Y)
    (hx : ringKrullDim (Y.presheaf.stalk x) = 1) :
    IsDiscreteValuationRing (Y.presheaf.stalk x) := by
  obtain ⟨U, hU, V, hV, hxV, hUV, h⟩ := Smooth.exists_isStandardSmooth f x
  have htop : U = ⊤ := by
    apply top_unique
    intro y _
    rw [Subsingleton.elim y (f x)]
    exact hUV hxV
  subst U
  haveI : Nonempty (⊤ : (Spec (CommRingCat.of k)).Opens) := ⟨⟨f x, hUV hxV⟩⟩
  haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
  haveI := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  haveI : IsNoetherianRing Γ(Spec (CommRingCat.of k), ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, hU⟩
  haveI : UniqueFactorizationMonoid Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv
      |>.symm.uniqueFactorizationMonoid inferInstance
  obtain ⟨n, g, _, hg⟩ := h.exists_etale_mvPolynomial
  letI := g.toAlgebra
  haveI := hg.toAlgebra
  let q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  letI := (Y.presheaf.germ V x hxV).hom.toAlgebra
  haveI : IsLocalization.AtPrime (Y.presheaf.stalk x) q := hV.isLocalization_stalk ⟨x, hxV⟩
  have hq : q.height = 1 := by
    have eq := IsLocalization.AtPrime.ringKrullDim_eq_height q (Y.presheaf.stalk x)
    rw [hx] at eq
    exact WithBot.coe_inj.mp eq.symm
  haveI := etale_at_height_one (R := MvPolynomial (Fin n) Γ(Spec (CommRingCat.of k), ⊤)) q hq
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (IsLocalization.algEquiv q.primeCompl
    (Localization.AtPrime q) (Y.presheaf.stalk x)).toRingEquiv

end

section
open scoped Polynomial

private theorem vertical_prime_polynomial {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (P : Ideal R[X]) [P.IsPrime] (hP : P.height = 1)
    (hvertical : P.comap Polynomial.C ≠ ⊥) :
    (P.comap Polynomial.C).height = 1 ∧ P = (P.comap Polynomial.C).map Polynomial.C := by
  let p := P.under R
  change p ≠ ⊥ at hvertical
  haveI : p.IsPrime := ‹P.IsPrime›.under R
  haveI : P.LiesOver p := ⟨rfl⟩
  let I := p.map (algebraMap R R[X])
  let J := P.map (Ideal.Quotient.mk I)
  have heq : P.height = p.height + J.height :=
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P
  have hle : p.height ≤ 1 := by
    rw [← hP, heq]
    exact self_le_add_right _ _
  have hp : p.height = 1 := le_antisymm hle
    (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hvertical))
  rw [hP, hp] at heq
  have hJ0 : J.height = 0 := by
    apply ENat.add_right_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤)
    simpa only [add_zero] using heq.symm
  haveI : I.IsPrime := inferInstanceAs (p.map Polynomial.C).IsPrime
  have hJ : J = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp hJ0
  have hIP : I ≤ P := Ideal.map_comap_le
  change p.height = 1 ∧ P = I
  refine ⟨hp, ?_⟩
  simpa [J, Ideal.comap_map_mk hIP, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] using
    congrArg (Ideal.comap (Ideal.Quotient.mk I)) hJ

end

section
open AlgebraicGeometry CategoryTheory OMA.S_mo_248598
open scoped AlgebraicGeometry


private abbrev specIdeal {R : CommRingCat.{u}} (x : Spec R) : Ideal R :=
  (show PrimeSpectrum R from x).asIdeal

private instance {R : CommRingCat.{u}} (x : Spec R) : (specIdeal x).IsPrime :=
  (show PrimeSpectrum R from x).isPrime

private noncomputable def specGerm {R : CommRingCat.{u}} (x : Spec R) :
    R ⟶ (Spec R).presheaf.stalk x :=
  CommRingCat.ofHom (algebraMap R (Localization.AtPrime (specIdeal x))) ≫ (Spec.stalkIso R x).inv

private theorem specGerm_eq {R : CommRingCat.{u}} (x : Spec R) :
    specGerm x = (Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) :=
  Spec.algebraMap_stalkIso_inv x

private theorem specGerm_under {R : CommRingCat.{u}} (x : Spec R) :
    Ideal.comap (specGerm x).hom (IsLocalRing.maximalIdeal ((Spec R).presheaf.stalk x)) =
      specIdeal x := by
  rw [specGerm, CommRingCat.hom_comp, CommRingCat.hom_ofHom, ← Ideal.comap_comap]
  haveI : IsLocalHom (Spec.stalkIso R x).inv.hom := isLocalHom_of_isIso _
  have h : Ideal.comap (Spec.stalkIso R x).inv.hom
      (IsLocalRing.maximalIdeal ((Spec R).presheaf.stalk x)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime (specIdeal x)) := by
    ext r
    change ¬ IsUnit ((Spec.stalkIso R x).inv r) ↔ ¬ IsUnit r
    exact not_congr ⟨isUnit_of_map_unit (Spec.stalkIso R x).inv.hom r,
      IsUnit.map (Spec.stalkIso R x).inv.hom⟩
  rw [h]
  change (IsLocalRing.maximalIdeal (Localization.AtPrime (specIdeal x))).under R = _
  exact Localization.AtPrime.under_maximalIdeal

private theorem specGerm_map_comap {R : CommRingCat.{u}} (x : Spec R)
    (I : Ideal ((Spec R).presheaf.stalk x)) :
    (I.comap (specGerm x).hom).map (specGerm x).hom = I := by
  rw [specGerm, CommRingCat.hom_comp, CommRingCat.hom_ofHom, ← Ideal.comap_comap,
    ← Ideal.map_map, IsLocalization.map_under (specIdeal x).primeCompl]
  exact Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2 _

private theorem specGerm_specializes {R : CommRingCat.{u}} {x y : Spec R} (h : x ⤳ y) :
    specGerm y ≫ (Spec R).presheaf.stalkSpecializes h = specGerm x := by
  rw [specGerm_eq x, specGerm_eq y, Category.assoc,
    TopCat.Presheaf.germ_stalkSpecializes (Spec R).presheaf (TopologicalSpace.Opens.mem_top y) h]

private theorem specGerm_stalkMap {R S : CommRingCat.{u}} (g : R ⟶ S) (a : Spec S) :
    specGerm (Spec.map g a) ≫ (Spec.map g).stalkMap a = g ≫ specGerm a := by
  rw [specGerm_eq (Spec.map g a), specGerm_eq a, Category.assoc]
  refine (congrArg ((Scheme.ΓSpecIso R).inv ≫ ·)
    (Scheme.Hom.germ_stalkMap (Spec.map g) ⊤ a (TopologicalSpace.Opens.mem_top _))).trans ?_
  change (Scheme.ΓSpecIso R).inv ≫ (Spec.map g).appTop ≫
      (Spec S).presheaf.germ ⊤ a (TopologicalSpace.Opens.mem_top a) = _
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc]

private theorem spec_divisor_ideal {R : CommRingCat.{u}} (x y : Spec R) (h : x ⤳ y)
    (w : R) (hw : specIdeal x = Ideal.span {w}) :
    Ideal.comap ((Spec R).presheaf.stalkSpecializes h).hom
      (IsLocalRing.maximalIdeal ((Spec R).presheaf.stalk x)) =
      Ideal.span {specGerm y w} := by
  let I := Ideal.comap ((Spec R).presheaf.stalkSpecializes h).hom
    (IsLocalRing.maximalIdeal ((Spec R).presheaf.stalk x))
  have hI : I.comap (specGerm y).hom = specIdeal x := by
    simp only [I, Ideal.comap_comap, ← CommRingCat.hom_comp, specGerm_specializes h,
      specGerm_under]
  change I = _
  rw [← specGerm_map_comap y I, hI, hw, Ideal.map_span, Set.image_singleton]

private theorem specGerm_isUnit_of_not_specializes {R : CommRingCat.{u}} (x y : Spec R)
    (w : R) (hw : specIdeal x = Ideal.span {w}) (h : ¬ x ⤳ y) :
    IsUnit (specGerm y w) := by
  by_contra hunit
  apply h
  apply (PrimeSpectrum.le_iff_specializes x y).mp
  change specIdeal x ≤ specIdeal y
  rw [hw, Ideal.span_singleton_le_iff_mem, ← specGerm_under y]
  exact (IsLocalRing.mem_maximalIdeal _).mpr hunit

end

section
open AlgebraicGeometry CategoryTheory OMA.S_mo_248598 Polynomial
open scoped AlgebraicGeometry Polynomial

private theorem intersection_of_principal_spec {R S : CommRingCat.{u}} (g : R ⟶ S)
    (hg : Function.Surjective g) (x : Spec R) (a : Spec S) (w : R)
    (hw : specIdeal x = Ideal.span {w}) :
    intersectionMultiplicity (Spec.map g) x a =
      (Ring.ord ((Spec S).presheaf.stalk a) (specGerm a (g w))).toNat := by
  haveI : IsClosedImmersion (Spec.map g) := IsClosedImmersion.spec_of_surjective _ hg
  have h := congrArg (fun m : R ⟶ (Spec S).presheaf.stalk a => m w) (specGerm_stalkMap g a)
  change (Spec.map g).stalkMap a (specGerm (Spec.map g a) w) = specGerm a (g w) at h
  rw [← h]
  apply intersectionMultiplicity_eq_order
  · exact fun hs => spec_divisor_ideal x (Spec.map g a) hs w hw
  · exact fun hs => (specGerm_isUnit_of_not_specializes x (Spec.map g a) w hw hs).map
      ((Spec.map g).stalkMap a).hom

private theorem order_at_closedPoint {R : Type u} [CommRing R] [IsLocalRing R] (w : R) :
    Ring.ord ((Spec (CommRingCat.of R)).presheaf.stalk (IsLocalRing.closedPoint R))
      (specGerm (R := CommRingCat.of R) (IsLocalRing.closedPoint R) w) = Ring.ord R w := by
  let x : Spec (CommRingCat.of R) := IsLocalRing.closedPoint R
  let e₀ : R ≃ₐ[R] Localization.AtPrime (specIdeal x) := IsLocalization.atUnits R (specIdeal x).primeCompl
    (show (specIdeal x).primeCompl ≤ IsUnit.submonoid R from fun _ hx =>
      not_not.mp ((IsLocalRing.mem_maximalIdeal _).not.mp hx))
  let e := e₀.toRingEquiv.trans (Spec.stalkIso (CommRingCat.of R) x).commRingCatIsoToRingEquiv.symm
  have h := quotient_length_principal e.toRingHom e.surjective w
  have hk : RingHom.ker e.toRingHom = ⊥ :=
    (RingHom.ker_eq_bot_iff_eq_zero _).mpr fun r hr => e.injective (hr.trans (map_zero e).symm)
  rw [hk, sup_bot_eq] at h
  exact h.symm

private theorem affine_endpoint_order {R K : Type u} [CommRing R] [IsLocalRing R]
    [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [NormalizedGCDMonoid R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (P : K[X]) (h0 : P.eval 0 ≠ 0) (h1 : P.eval 1 ≠ 0) (x : Spec (CommRingCat.of R[X]))
    (hx : specIdeal x = Ideal.comap (Polynomial.mapRingHom (algebraMap R K)) (Ideal.span {P})) :
    let a := IsLocalRing.closedPoint R
    let m (i : R) := intersectionMultiplicity (Spec.map (CommRingCat.ofHom (evalRingHom i))) x a
    Ring.ordFrac R (K := K) (P.eval 1 / P.eval 0) =
      ((Multiplicative.ofAdd (m 1 - m 0) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  obtain ⟨Q, c, hQ, hc, he⟩ := primitive_equation (R := R) P (by rintro rfl; exact h0 (by simp))
  rw [primitive_contraction Q hQ P c hc he] at hx
  have hsurj (i : R) : Function.Surjective (evalRingHom i) := fun y => ⟨C y, by simp⟩
  have hi (i : R) : intersectionMultiplicity (Spec.map (CommRingCat.ofHom (evalRingHom i))) x
      (IsLocalRing.closedPoint R) = (Ring.ord R (Q.eval i)).toNat := by
    exact (intersection_of_principal_spec
      (R := CommRingCat.of R[X]) (S := CommRingCat.of R)
      (CommRingCat.ofHom (evalRingHom i)) (hsurj i) x (IsLocalRing.closedPoint R) Q hx).trans
      (congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) (order_at_closedPoint (Q.eval i)))
  have heval (i : R) : algebraMap R K (Q.eval i) = c * P.eval (algebraMap R K i) := by
    have h := congrArg (Polynomial.eval (algebraMap R K i)) he
    simpa [Polynomial.eval_map, ← Polynomial.hom_eval₂] using h
  have hn0 : Q.eval 0 ≠ 0 := by
    intro h
    simpa [h, hc, h0] using heval 0
  have hn1 : Q.eval 1 ≠ 0 := by
    intro h
    simpa [h, hc, h1] using heval 1
  dsimp only
  rw [hi 0, hi 1, ← primitive_eval_ratio Q P c hc he]
  exact order_of_endpoint_ratio _ _ hn0 hn1

end

section
open AlgebraicGeometry CategoryTheory OMA.S_mo_248598
open scoped AlgebraicGeometry

private theorem maximalIdeal_comap_stalkMap {X Y : Scheme.{u}} (g : X ⟶ Y) (x : X) :
    Ideal.comap (g.stalkMap x).hom (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) =
      IsLocalRing.maximalIdeal (Y.presheaf.stalk (g x)) := by
  ext r
  change ¬ IsUnit (g.stalkMap x r) ↔ ¬ IsUnit r
  exact not_congr ⟨isUnit_of_map_unit (g.stalkMap x).hom r, IsUnit.map (g.stalkMap x).hom⟩

private theorem intersectionMultiplicity_transport {X Y Z W : Scheme.{u}}
    (i : Z ⟶ X) (j : W ⟶ Y) (g : X ⟶ Y) (h : Z ⟶ W)
    (comm : i ≫ g = h ≫ j) (x : X) (a : Z)
    (hsp : g x ⤳ g (i a) ↔ x ⤳ i a) [IsIso (g.stalkMap (i a))]
    [IsIso (h.stalkMap a)] :
    intersectionMultiplicity j (g x) (h a) = intersectionMultiplicity i x a := by
  classical
  have pte : g (i a) = j (h a) := congrArg (fun m : Z ⟶ Y => m a) comm
  have ht : g x ⤳ j (h a) ↔ x ⤳ i a := pte ▸ hsp
  by_cases hs : x ⤳ i a
  · let d := (Y.presheaf.stalkCongr (Inseparable.of_eq pte)).hom
    let e := inv d ≫ g.stalkMap (i a)
    haveI : IsIso (e) := inferInstanceAs (IsIso (inv d ≫ g.stalkMap (i a)))
    have he : Function.Bijective e := ConcreteCategory.bijective_of_isIso e
    have hk : RingHom.ker e.hom = ⊥ :=
      (RingHom.ker_eq_bot_iff_eq_zero _).mpr fun r hr => he.1 (hr.trans (map_zero e.hom).symm)
    let A := Ideal.comap (Y.presheaf.stalkSpecializes (ht.mpr hs)).hom
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (g x)))
    let B := Ideal.comap (X.presheaf.stalkSpecializes hs).hom
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    have hs₀ : d ≫ Y.presheaf.stalkSpecializes (ht.mpr hs) =
        Y.presheaf.stalkSpecializes (g.base.hom.map_specializes hs) := by
      exact TopCat.Presheaf.stalkSpecializes_comp _ (ht.mpr hs)
        (specializes_of_eq pte.symm)
    have hA : A = B.comap e.hom := by
      have hc : e ≫ X.presheaf.stalkSpecializes hs =
          Y.presheaf.stalkSpecializes (ht.mpr hs) ≫ g.stalkMap x := by
        dsimp only [e]
        rw [Category.assoc, ← g.stalkSpecializes_stalkMap, ← hs₀]
        simp only [Category.assoc, IsIso.inv_hom_id_assoc]
      change A = Ideal.comap _ (Ideal.comap _ _)
      rw [Ideal.comap_comap, ← CommRingCat.hom_comp, hc, CommRingCat.hom_comp,
        ← Ideal.comap_comap, maximalIdeal_comap_stalkMap]
    have hface : e ≫ i.stalkMap a = j.stalkMap (h a) ≫ h.stalkMap a := by
      have hs₁ := Scheme.Hom.stalkMap_congr_hom _ _ comm a
      rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at hs₁
      change g.stalkMap (i a) ≫ i.stalkMap a = d ≫ j.stalkMap (h a) ≫ h.stalkMap a at hs₁
      dsimp only [e]
      rw [Category.assoc, hs₁, IsIso.inv_hom_id_assoc]
    have hker : RingHom.ker (j.stalkMap (h a)).hom =
        Ideal.comap e.hom (RingHom.ker (i.stalkMap a).hom) := by
      ext r
      have p := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hface) r
      change i.stalkMap a (e r) = h.stalkMap a (j.stalkMap (h a) r) at p
      change j.stalkMap (h a) r = 0 ↔ i.stalkMap a (e r) = 0
      rw [p]
      exact (map_eq_zero_iff (h.stalkMap a).hom (ConcreteCategory.bijective_of_isIso _).1).symm
    have hm : (A ⊔ RingHom.ker (j.stalkMap (h a)).hom).map e.hom =
        B ⊔ RingHom.ker (i.stalkMap a).hom := by
      rw [Ideal.map_sup, hA, hker, Ideal.map_comap_of_surjective _ he.2,
        Ideal.map_comap_of_surjective _ he.2]
    have hl := quotient_length_map e.hom he.2 (A ⊔ RingHom.ker (j.stalkMap (h a)).hom)
    rw [hk, sup_bot_eq, hm] at hl
    simp only [intersectionMultiplicity, dif_pos hs, dif_pos (ht.mpr hs)]
    exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) hl
  · simp [intersectionMultiplicity, hs, (ht.not.mpr hs)]

end

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry


section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Polynomial
open OMA.S_mo_248598

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

private theorem vertex_admissible_iff_generic {Y : Scheme.{u}} [IrreducibleSpace Y]
    (f : Y ⟶ Spec (CommRingCat.of k)) (n : ℕ) (x : simplexOver f n) (i : Fin (n + 1)) :
    (¬ Set.range (vertex f n i) ⊆ closure ({x} : Set (simplexOver f n))) ↔
      ¬ x ⤳ vertex f n i (genericPoint Y) := by
  have h : Set.range (vertex f n i) ⊆ closure ({x} : Set (simplexOver f n)) ↔
      x ⤳ vertex f n i (genericPoint Y) := by
    constructor
    · intro h
      exact specializes_iff_mem_closure.mpr (h ⟨genericPoint Y, rfl⟩)
    · rintro h _ ⟨y, rfl⟩
      exact specializes_iff_mem_closure.mp (h.trans ((genericPoint_specializes y).map (vertex f n i).continuous))
  exact not_congr h

private theorem simplexBaseMap_isPrimeDivisor_iff {Y Z : Scheme.{u}}
    [IrreducibleSpace Y] [IrreducibleSpace Z]
    (f : Y ⟶ Spec (CommRingCat.of k)) (e : Z ⟶ Y) [IsPreimmersion e]
    (he : e (genericPoint Z) = genericPoint Y) (n : ℕ)
    (hg : ∀ x, IsIso ((simplexBaseMap f e n).stalkMap x)) (x : simplexOver (e ≫ f) n) :
    ((ringKrullDim ((simplexOver f n).presheaf.stalk (simplexBaseMap f e n x)) = 1 ∧
        ∀ i : Fin (n + 1), ¬ Set.range (vertex f n i) ⊆
          closure ({simplexBaseMap f e n x} : Set (simplexOver f n))) ↔
      (ringKrullDim ((simplexOver (e ≫ f) n).presheaf.stalk x) = 1 ∧
        ∀ i : Fin (n + 1), ¬ Set.range (vertex (e ≫ f) n i) ⊆
          closure ({x} : Set (simplexOver (e ≫ f) n)))) := by
  let g := simplexBaseMap f e n
  haveI : IsPreimmersion g := simplexBaseMap_isPreimmersion f e n
  change (ringKrullDim _ = 1 ∧ ∀ i, _) ↔ (ringKrullDim _ = 1 ∧ ∀ i, _)
  letI : IsIso (g.stalkMap x) := hg x
  have hd := ringKrullDim_eq_of_ringEquiv (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv
  rw [hd]
  apply and_congr_right'
  apply forall_congr'
  intro i
  rw [vertex_admissible_iff_generic, vertex_admissible_iff_generic]
  have hv : g (vertex (e ≫ f) n i (genericPoint Z)) = vertex f n i (genericPoint Y) := by
    rw [← he]
    exact congrArg (fun m : Z ⟶ simplexOver f n => m (genericPoint Z)) (vertex_baseMap f e n i)
  rw [← hv]
  exact not_congr (g.isEmbedding.isInducing.specializes_iff)

private noncomputable def simplexBaseMap_primeDivisors {Y Z : Scheme.{u}}
    [IrreducibleSpace Y] [IrreducibleSpace Z]
    (f : Y ⟶ Spec (CommRingCat.of k)) (e : Z ⟶ Y) [IsPreimmersion e]
    (he : e (genericPoint Z) = genericPoint Y) (n : ℕ)
    (hg : ∀ x, IsIso ((simplexBaseMap f e n).stalkMap x)) :
    primeDivisors (e ≫ f) n ≃
      {x : primeDivisors f n // pullback.fst f (simplexProjection k n) x.val ∈ Set.range e} := by
  let g := simplexBaseMap f e n
  haveI : IsPreimmersion g := simplexBaseMap_isPreimmersion f e n
  refine Equiv.ofBijective (fun x => ⟨⟨g x.val,
    (simplexBaseMap_isPrimeDivisor_iff f e he n hg x.val).mpr x.property⟩, ?_⟩) ⟨?_, ?_⟩
  · change g x.val ∈ (pullback.fst f (simplexProjection k n)) ⁻¹' Set.range e
    rw [← simplexBaseMap_range]
    exact ⟨x.val, rfl⟩
  · intro x y h
    apply Subtype.ext
    apply g.isEmbedding.injective
    exact congrArg (fun z => z.val.val) h
  · intro x
    have hr : x.val.val ∈ Set.range g := by
      rw [simplexBaseMap_range]
      exact x.property
    obtain ⟨y, hy⟩ := hr
    refine ⟨⟨y, (simplexBaseMap_isPrimeDivisor_iff f e he n hg y).mp ?_⟩,
      Subtype.ext (Subtype.ext hy)⟩
    exact hy.symm ▸ x.val.property

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Polynomial
open OMA.S_mo_248598

private theorem intersectionMultiplicity_affine_endpoint {k A : Type u}
    [Field k] [CommRing A] [Algebra k A]
    (x : simplexOver (Spec.map (CommRingCat.ofHom (algebraMap k A))) 1)
    (a : simplexOver (Spec.map (CommRingCat.ofHom (algebraMap k A))) 0) (i : Fin 2) :
    intersectionMultiplicity (face (Spec.map (CommRingCat.ofHom (algebraMap k A))) 0 i) x a =
      intersectionMultiplicity
        (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (if i = 0 then (1 : A) else 0))))
        ((simplexOneSpecIso (k := k) (A := A)).hom x)
        ((pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) (simplexProjection k 0)) a) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let g := (simplexOneSpecIso (k := k) (A := A)).hom
  let h := pullback.fst f (simplexProjection k 0)
  letI : IsIso h := simplexZeroFst_isIso f
  exact (intersectionMultiplicity_transport (face f 0 i)
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (if i = 0 then (1 : A) else 0))))
    g h (simplexOneSpecIso_face i) x a
    g.isEmbedding.isInducing.specializes_iff).symm

private theorem affine_simplex_endpoint_order {k R K : Type u} [Field k] [CommRing R]
    [Algebra k R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [NormalizedGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    (P : K[X]) (h0 : P.eval 0 ≠ 0) (h1 : P.eval 1 ≠ 0)
    (x : simplexOver (Spec.map (CommRingCat.ofHom (algebraMap k R))) 1)
    (hx : specIdeal ((simplexOneSpecIso (k := k) (A := R)).hom x) =
      Ideal.comap (Polynomial.mapRingHom (algebraMap R K)) (Ideal.span {P})) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap k R))
    let a := vertex f 0 0 (IsLocalRing.closedPoint R)
    let m (i : Fin 2) := intersectionMultiplicity (face f 0 i) x a
    Ring.ordFrac R (K := K) (P.eval 1 / P.eval 0) =
      ((Multiplicative.ofAdd (m 0 - m 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k R))
  let a := vertex f 0 0 (IsLocalRing.closedPoint R)
  have ha : (pullback.fst f (simplexProjection k 0)) a = IsLocalRing.closedPoint R :=
    congrArg (fun g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R) =>
      g (IsLocalRing.closedPoint R)) (simplexZeroFst_eq f)
  dsimp only
  rw [intersectionMultiplicity_affine_endpoint, intersectionMultiplicity_affine_endpoint]
  rw [ha]
  simpa only [if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide)] using
    affine_endpoint_order P h0 h1 ((simplexOneSpecIso (k := k) (A := R)).hom x) hx

end

section
open scoped nonZeroDivisors TensorProduct

private theorem flat_divisibility {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] {r s : R} (hr : Prime r) (hs : ¬ r ∣ s) (v : S)
    (hv : algebraMap R S r ∣ algebraMap R S s * v) : algebraMap R S r ∣ v := by
  let I : Ideal R := Ideal.span {r}
  let J := I.map (algebraMap R S)
  haveI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hr
  have hj : J = Ideal.span {algebraMap R S r} := by simp [J, I, Ideal.map_span]
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I
  let q := Ideal.Quotient.mk I
  have hs' : q s ≠ 0 := by simpa [q, I, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] using hs
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors
    (M := (R ⧸ I) ⊗[R] S) (mem_nonZeroDivisors_of_ne_zero hs')
  have hzero : Ideal.Quotient.mk J (algebraMap R S s * v) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hj.symm ▸ Ideal.mem_span_singleton.mpr hv)
  have hh := congrArg e hzero
  rw [map_zero, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk] at hh
  have hsmul : q s • (1 ⊗ₜ[R] v : (R ⧸ I) ⊗[R] S) = 0 := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    calc
      q s ⊗ₜ[R] v = (s • (1 : R ⧸ I)) ⊗ₜ[R] v := by simp [q, Algebra.smul_def]
      _ = 1 ⊗ₜ[R] (s • v) := by rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      _ = 0 := by simpa only [Algebra.smul_def] using hh
  have hz : Ideal.Quotient.mk J v = 0 := by
    apply e.injective
    rw [map_zero, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
    exact hreg (hsmul.trans (smul_zero _).symm)
  exact Ideal.mem_span_singleton.mp (hj ▸ Ideal.Quotient.eq_zero_iff_mem.mp hz)

private theorem etale_associated_height_one {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [UniqueFactorizationMonoid R] [IsNoetherianRing S]
    [Algebra R S] [Algebra.Etale R S] (b : S) (hb : b ≠ 0) (P : Ideal S)
    (hP : IsAssociatedPrime P (S ⧸ Ideal.span {b})) : P.height = 1 := by
  haveI hprime : P.IsPrime := (isAssociatedPrime_iff.mp hP).1
  have hbP : b ∈ P := by
    obtain ⟨_, z, hz⟩ := isAssociatedPrime_iff.mp hP
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk (Ideal.span {b}) b * z = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self b), zero_mul]
  have hP0 : P ≠ ⊥ := fun h => hb (Ideal.mem_bot.mp (h ▸ hbP))
  let p := P.under R
  haveI hp : p.IsPrime := hprime.under R
  haveI : P.LiesOver p := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p P
  have hmap := ((Algebra.isUnramifiedAt_iff_map_eq R p P).mp inferInstance).2
  have hPmap : P.map (algebraMap S (Localization.AtPrime P)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    conv_lhs => arg 2; rw [← Localization.AtPrime.under_maximalIdeal (I := P)]
    rw [IsLocalization.map_under P.primeCompl]
  have hheight : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).height = P.height := by
    rw [← hPmap]
    exact IsLocalization.height_map_of_disjoint P.primeCompl _ disjoint_compl_left
  have hp0 : p ≠ ⊥ := by
    intro hp0
    rw [hp0, Ideal.map_bot] at hmap
    have hz : P.height = 0 := by rw [← hheight, ← hmap, Ideal.height_bot]
    exact hP0 (Ideal.height_eq_zero_iff_eq_bot.mp hz)
  have hpPrincipal : ∃ r : R, p = Ideal.span {r} := by
    obtain ⟨a, ha, ha0⟩ : ∃ a : R, a ∈ p ∧ a ≠ 0 := by
      by_contra h
      apply hp0
      apply le_antisymm _ bot_le
      intro a ha
      exact (not_ne_iff.mp (fun ha0 => h ⟨a, ha, ha0⟩) : a = 0)
    have hf (a : R) (ha : a ∈ p) (ha0 : a ≠ 0) :
        ∃ r ∈ p, Irreducible r := by
      induction a using WfDvdMonoid.induction_on_irreducible with
      | zero => exact (ha0 rfl).elim
      | unit u hu => exact (hp.ne_top (Ideal.eq_top_of_isUnit_mem p ha hu)).elim
      | mul x y hx hy ih =>
        rcases hp.mem_or_mem ha with h | h
        · exact ⟨y, h, hy⟩
        · exact ih h (right_ne_zero_of_mul ha0)
    obtain ⟨t, htp, ht⟩ := hf _ ha ha0
    refine ⟨t, le_antisymm (fun v hv => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr htp)⟩
    by_contra hv'
    have hreg := flat_divisibility (S := S) (UniqueFactorizationMonoid.irreducible_iff_prime.mp ht)
      (fun hd => hv' (Ideal.mem_span_singleton.mpr hd))
    have ht0 : algebraMap R S t ≠ 0 := by
      intro h
      have hf := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S)
        (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)
      exact one_ne_zero (hf (show t • (1 : S) = t • (0 : S) by simp [Algebra.smul_def, h]))
    exact associated_prime_excludes_regular_pair hb hP htp hv ht0 hreg
  obtain ⟨r, hr⟩ := hpPrincipal
  rw [hr, Ideal.map_span, Set.image_singleton] at hmap
  have hu : ¬ IsUnit (algebraMap R (Localization.AtPrime P) r) := by
    apply (IsLocalRing.mem_maximalIdeal _).mp
    rw [← hmap]
    exact Ideal.mem_span_singleton_self _
  refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hP0))
  rw [← hheight, ← hmap]
  exact Ideal.height_span_singleton_le_one hu

private theorem etale_dvd_of_dvd_at_height_one {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [UniqueFactorizationMonoid R] [IsNoetherianRing S]
    [Algebra R S] [Algebra.Etale R S] {a b : S} (hb : b ≠ 0)
    (h : ∀ (P : Ideal S) [P.IsPrime], P.height = 1 →
      algebraMap S (Localization.AtPrime P) b ∣ algebraMap S (Localization.AtPrime P) a) : b ∣ a := by
  by_contra hba
  obtain ⟨P, hP, how⟩ := divisibility_obstruction a b hba
  haveI : P.IsPrime := (isAssociatedPrime_iff.mp hP).1
  obtain ⟨c, hc⟩ := h P (etale_associated_height_one (R := R) b hb P hP)
  obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.surj P.primeCompl c
  apply s.property
  apply how s
  refine ⟨t, ?_⟩
  apply IsLocalization.injective (Localization.AtPrime P) (P.primeCompl_le_nonZeroDivisors)
  let ι := algebraMap S (Localization.AtPrime P)
  change ι (s * a) = ι (b * t)
  change c * ι s = ι t at hts
  rw [map_mul, hc, map_mul]
  calc
    ι s * (ι b * c) = ι b * (c * ι s) := by ring
    _ = ι b * ι t := by rw [hts]

end

section
open scoped Polynomial nonZeroDivisors

private theorem height_one_localization_generator {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain S] [UniqueFactorizationMonoid S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (p : Ideal R) [p.IsPrime] (hp : p.height = 1)
    (hd : Disjoint (M : Set R) (p : Set R)) :
    ∃ q : S, Irreducible q ∧ Ideal.map (algebraMap R S) p = Ideal.span {q} ∧
      p = Ideal.comap (algebraMap R S) (Ideal.span {q}) := by
  let J := p.map (algebraMap R S)
  haveI : J.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S p ‹p.IsPrime› hd
  have hj : J.height = 1 := (IsLocalization.height_map_of_disjoint M p hd).trans hp
  haveI : J.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hj
  let q := Submodule.IsPrincipal.generator J
  have hq : Ideal.span {q} = J := Ideal.span_singleton_generator J
  have hn : q ≠ 0 := by
    intro h
    have hz := hq.symm.trans (Ideal.span_singleton_eq_bot.mpr h)
    exact J.ne_bot_of_height_eq_one hj hz
  have hqp : Prime q := (Ideal.span_singleton_prime hn).mp (hq.symm ▸ ‹J.IsPrime›)
  refine ⟨q, hqp.irreducible, hq.symm, ?_⟩
  rw [hq]
  exact (IsLocalization.under_map_of_isPrime_disjoint M S ‹p.IsPrime› hd).symm

private theorem horizontal_prime_polynomial {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R[X]) [p.IsPrime] (hp : p.height = 1) (hc : p.comap Polynomial.C = ⊥) :
    ∃ q : K[X], Irreducible q ∧
      p.map (Polynomial.mapRingHom (algebraMap R K)) = Ideal.span {q} ∧
      p = Ideal.comap (Polynomial.mapRingHom (algebraMap R K)) (Ideal.span {q}) := by
  letI := Polynomial.algebra R K
  let M : Submonoid R[X] := Submonoid.map Polynomial.C R⁰
  haveI : IsLocalization M K[X] := Polynomial.isLocalization R⁰ K
  apply height_one_localization_generator M p hp
  rw [Set.disjoint_left]
  intro x hx hp'
  obtain ⟨a, ha, rfl⟩ := hx
  have haz : a ∈ p.comap Polynomial.C := hp'
  rw [hc] at haz
  exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) (Ideal.mem_bot.mp haz)

private theorem horizontal_prime_le_eval_ker_iff {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R[X]) (q : K[X]) (h : p.map (Polynomial.mapRingHom (algebraMap R K)) = Ideal.span {q})
    (a : R) : p ≤ RingHom.ker (Polynomial.evalRingHom a) ↔
      q.eval (algebraMap R K a) = 0 := by
  have hcomp : (Polynomial.evalRingHom (algebraMap R K a)).comp
      (Polynomial.mapRingHom (algebraMap R K)) =
        (algebraMap R K).comp (Polynomial.evalRingHom a) := by
    apply Polynomial.ringHom_ext
    · simp
    · simp
  have hker : RingHom.ker (Polynomial.evalRingHom a) =
      Ideal.comap (Polynomial.mapRingHom (algebraMap R K))
        (RingHom.ker (Polynomial.evalRingHom (algebraMap R K a))) := by
    ext w
    change w.eval a = 0 ↔ (w.map (algebraMap R K)).eval (algebraMap R K a) = 0
    rw [show (w.map (algebraMap R K)).eval (algebraMap R K a) = algebraMap R K (w.eval a)
      from DFunLike.congr_fun hcomp w]
    exact (map_eq_zero_iff _ (IsFractionRing.injective R K)).symm
  rw [hker, ← Ideal.map_le_iff_le_comap, h, Ideal.span_singleton_le_iff_mem]
  rfl

private theorem horizontal_prime_mvPolynomial {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) R)) [p.IsPrime] (hp : p.height = 1)
    (hc : p.comap MvPolynomial.C = ⊥) :
    ∃ q : MvPolynomial (Fin n) K, Irreducible q ∧
      p.map (MvPolynomial.map (algebraMap R K)) = Ideal.span {q} ∧
      p = Ideal.comap (MvPolynomial.map (algebraMap R K)) (Ideal.span {q}) := by
  letI : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) K) := MvPolynomial.algebraMvPolynomial
  let M : Submonoid (MvPolynomial (Fin n) R) := Submonoid.map MvPolynomial.C R⁰
  haveI : IsLocalization M (MvPolynomial (Fin n) K) := inferInstanceAs
    (IsLocalization (R⁰.map MvPolynomial.C) (MvPolynomial (Fin n) K))
  apply height_one_localization_generator M p hp
  rw [Set.disjoint_left]
  intro x hx hp'
  obtain ⟨a, ha, rfl⟩ := hx
  have haz : a ∈ p.comap MvPolynomial.C := hp'
  rw [hc] at haz
  exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) (Ideal.mem_bot.mp haz)

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open OMA.S_mo_248598

private theorem fromSpecStalk_flat {Y : Scheme.{u}} (y : Y) : Flat (Y.fromSpecStalk y) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hy, _⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hy]
  let g := Y.presheaf.germ U y hy
  change Flat (Spec.map g ≫ hU.fromSpec)
  let q := (hU.primeIdealOf ⟨y, hy⟩).asIdeal
  letI := g.hom.toAlgebra
  haveI : IsLocalization.AtPrime (Y.presheaf.stalk y) q := hU.isLocalization_stalk ⟨y, hy⟩
  have hg : g.hom.Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (Y.presheaf.stalk y) q.primeCompl)
  haveI : Flat (Spec.map g) := Flat.SpecMap_iff.mpr hg
  haveI : Flat hU.fromSpec := by
    apply Flat.of_stalkMap
    intro x
    haveI : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    letI := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion hU.fromSpec)).2 x
    exact RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (hU.fromSpec.stalkMap x))
  exact MorphismProperty.comp_mem @Flat _ _ inferInstance inferInstance

private theorem flat_preimmersion_stalkMap_isIso {X Y : Scheme.{u}} (g : X ⟶ Y)
    [Flat g] [IsPreimmersion g] (x : X) : IsIso (g.stalkMap x) := by
  letI := (g.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  haveI : Module.Flat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := Flat.stalkMap (f := g) x
  haveI : Module.FaithfullyFlat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have h : Function.Bijective (g.stalkMap x).hom := ⟨
    FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (g x)) (X.presheaf.stalk x),
    SurjectiveOnStalks.stalkMap_surjective (f := g) x⟩
  exact (RingEquiv.ofBijective (g.stalkMap x).hom h).toCommRingCatIso.isIso_hom

private theorem simplexBaseMap_stalkMap_isIso {Y Z : Scheme.{u}} {k : Type u} [Field k]
    (f : Y ⟶ Spec (CommRingCat.of k)) (e : Z ⟶ Y) [IsPreimmersion e] [Flat e]
    (n : ℕ) (x : simplexOver (e ≫ f) n) : IsIso ((simplexBaseMap f e n).stalkMap x) := by
  letI := simplexBaseMap_isPreimmersion f e n
  letI : Flat (simplexBaseMap f e n) :=
    MorphismProperty.of_isPullback (P := @Flat) (simplexBaseMap_isPullback f e n) inferInstance
  exact flat_preimmersion_stalkMap_isIso _ x

private theorem intersectionMultiplicity_simplexBaseMap {Y Z : Scheme.{u}} {k : Type u} [Field k]
    (f : Y ⟶ Spec (CommRingCat.of k)) (e : Z ⟶ Y) [IsPreimmersion e] [Flat e]
    (n : ℕ) (i : Fin (n + 2)) (x : simplexOver (e ≫ f) (n + 1))
    (a : simplexOver (e ≫ f) n) :
    intersectionMultiplicity (face f n i) (simplexBaseMap f e (n + 1) x)
      (simplexBaseMap f e n a) = intersectionMultiplicity (face (e ≫ f) n i) x a := by
  letI := simplexBaseMap_isPreimmersion f e (n + 1)
  letI := simplexBaseMap_stalkMap_isIso f e (n + 1) (face (e ≫ f) n i a)
  letI := simplexBaseMap_stalkMap_isIso f e n a
  exact intersectionMultiplicity_transport _ _ _ _ (face_baseMap f e n i) x a
    (simplexBaseMap f e (n + 1)).isEmbedding.isInducing.specializes_iff

private theorem fromSpecStalk_genericPoint {Y : Scheme.{u}} [IsIntegral Y] (y : Y) :
    Y.fromSpecStalk y (genericPoint (Spec (Y.presheaf.stalk y))) = genericPoint Y := by
  obtain ⟨z, hz⟩ : genericPoint Y ∈ Set.range (Y.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes y
  apply Inseparable.eq
  apply Specializes.antisymm
  · rw [← hz]
    exact (genericPoint_specializes z).map (Y.fromSpecStalk y).continuous
  · exact genericPoint_specializes _

private noncomputable def primeDivisors_fromSpecStalk {Y : Scheme.{u}} [IsIntegral Y]
    {k : Type u} [Field k] (f : Y ⟶ Spec (CommRingCat.of k)) (y : Y) (n : ℕ) :
    primeDivisors (Y.fromSpecStalk y ≫ f) n ≃
      {x : primeDivisors f n // pullback.fst f (simplexProjection k n) x.val ⤳ y} := by
  letI := fromSpecStalk_flat y
  simpa only [Scheme.range_fromSpecStalk, Set.mem_setOf_eq] using
    simplexBaseMap_primeDivisors f (Y.fromSpecStalk y) (fromSpecStalk_genericPoint y) n
      (simplexBaseMap_stalkMap_isIso f (Y.fromSpecStalk y) n)

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Polynomial
open OMA.S_mo_248598

private theorem simplexSpecIso_edge {k A : Type u} [Field k] [Field A] [Algebra k A]
    (i : Fin 3) :
    face (Spec.map (CommRingCat.ofHom (algebraMap k A))) 1 i ≫
        (simplexSpecIso (k := k) (A := A) 2).hom =
      (simplexOneSpecIso (k := k) (A := A)).hom ≫ Spec.map (CommRingCat.ofHom (edge i)) := by
  rw [simplexSpecIso_face]
  change _ = ((simplexSpecIso 1).hom ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv A (Fin 1)).symm.toRingHom)) ≫ _
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  rw [edge, ← RingHom.comp_assoc]
  let e := MvPolynomial.uniqueAlgEquiv A (Fin 1)
  have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
    RingHom.ext (fun z => e.symm_apply_apply z)
  rw [h, RingHom.id_comp]
  rfl

private theorem intersectionMultiplicity_affine_edge {k A : Type u} [Field k] [Field A] [Algebra k A]
    (x : simplexOver (Spec.map (CommRingCat.ofHom (algebraMap k A))) 2)
    (a : simplexOver (Spec.map (CommRingCat.ofHom (algebraMap k A))) 1) (i : Fin 3) :
    intersectionMultiplicity (face (Spec.map (CommRingCat.ofHom (algebraMap k A))) 1 i) x a =
      intersectionMultiplicity (Spec.map (CommRingCat.ofHom (edge i)))
        ((simplexSpecIso (k := k) (A := A) 2).hom x)
        ((simplexOneSpecIso (k := k) (A := A)).hom a) := by
  let g := (simplexSpecIso (k := k) (A := A) 2).hom
  exact (intersectionMultiplicity_transport _ _ g _ (simplexSpecIso_edge i) x a
    g.isEmbedding.isInducing.specializes_iff).symm

private theorem affine_edge_order {k A : Type u} [Field k] [Field A] [Algebra k A]
    (x : simplexOver (Spec.map (CommRingCat.ofHom (algebraMap k A))) 2)
    (a : simplexOver (Spec.map (CommRingCat.ofHom (algebraMap k A))) 1)
    (H : MvPolynomial (Fin 2) A) (hx : specIdeal ((simplexSpecIso (k := k) (A := A) 2).hom x) =
      Ideal.span {H}) (i : Fin 3) :
    let a' := (simplexOneSpecIso (k := k) (A := A)).hom a
    intersectionMultiplicity (face (Spec.map (CommRingCat.ofHom (algebraMap k A))) 1 i) x a =
      (Ring.ord ((Spec (CommRingCat.of A[X])).presheaf.stalk a') (specGerm a' (edge i H))).toNat := by
  dsimp only
  rw [intersectionMultiplicity_affine_edge]
  exact intersection_of_principal_spec
    (R := CommRingCat.of (MvPolynomial (Fin 2) A)) (S := CommRingCat.of A[X])
    (CommRingCat.ofHom (edge i))
    ((MvPolynomial.uniqueAlgEquiv A (Fin 1)).surjective.comp (faceMap_surjective 1 i))
    ((simplexSpecIso (k := k) (A := A) 2).hom x)
    ((simplexOneSpecIso (k := k) (A := A)).hom a) H hx

end


section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Polynomial
open OMA.S_mo_248598

private theorem face_zero_eq_vertex {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) (i : Fin 2) :
    face f 0 i = pullback.fst f (simplexProjection k 0) ≫ vertex f 1 (1 - i) := by
  apply pullback.hom_ext
  · simp only [face, vertex, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, Category.comp_id, Category.id_comp]
  · simp only [face, vertex, pullback.map, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    rw [pullback.condition_assoc]
    unfold simplexProjection
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [simplexProjection]
    · intro j
      fin_cases i <;> fin_cases j <;> simp [simplexProjection, faceSubstitution, coordinate]

private theorem simplexOneSpecIso_vertex {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (i : Fin 2) :
    vertex (Spec.map (CommRingCat.ofHom (algebraMap k A))) 1 (1 - i) ≫
        (simplexOneSpecIso (k := k) (A := A)).hom =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (if i = 0 then (1 : A) else 0))) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let g := pullback.fst f (simplexProjection k 0)
  letI : IsIso g := simplexZeroFst_isIso f
  have h := simplexOneSpecIso_face (k := k) (A := A) i
  rw [face_zero_eq_vertex, Category.assoc] at h
  exact (cancel_epi g).mp h

private theorem specIdeal_stalk_krullDim {R : CommRingCat.{u}} (x : Spec R) :
    ringKrullDim ((Spec R).presheaf.stalk x) = (specIdeal x).height := by
  rw [ringKrullDim_eq_of_ringEquiv
    (Spec.stalkIso R x).commRingCatIsoToRingEquiv]
  exact IsLocalization.AtPrime.ringKrullDim_eq_height (specIdeal x) _

private theorem horizontal_affine_simplex_order {k R K : Type u} [Field k] [CommRing R]
    [Algebra k R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [NormalizedGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    (x : primeDivisors (Spec.map (CommRingCat.ofHom (algebraMap k R))) 1)
    (hx : (specIdeal ((simplexOneSpecIso (k := k) (A := R)).hom x.val)).comap Polynomial.C = ⊥) :
    ∃ P : K[X], Irreducible P ∧ P.eval 0 ≠ 0 ∧ P.eval 1 ≠ 0 ∧
      (specIdeal ((simplexOneSpecIso (k := k) (A := R)).hom x.val)).map
        (Polynomial.mapRingHom (algebraMap R K)) = Ideal.span {P} ∧
      let f := Spec.map (CommRingCat.ofHom (algebraMap k R))
      let a := vertex f 0 0 (IsLocalRing.closedPoint R)
      let m (i : Fin 2) := intersectionMultiplicity (face f 0 i) x.val a
      Ring.ordFrac R (K := K) (P.eval 1 / P.eval 0) =
        ((Multiplicative.ofAdd (m 0 - m 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k R))
  let g := (simplexOneSpecIso (k := k) (A := R)).hom
  let p := specIdeal (g x.val)
  have ht : p.height = 1 := by
    have hd := (ringKrullDim_eq_of_ringEquiv (asIso (g.stalkMap x.val)).commRingCatIsoToRingEquiv)
    have hh := (specIdeal_stalk_krullDim (g x.val)).symm.trans (hd.trans x.property.1)
    exact WithBot.coe_inj.mp hh
  obtain ⟨P, hPi, hm, hp⟩ := horizontal_prime_polynomial (K := K) p ht hx
  have hne (i : Fin 2) : P.eval (if i = 0 then 1 else 0) ≠ 0 := by
    intro h
    have hle := (horizontal_prime_le_eval_ker_iff p P hm
      (if i = 0 then (1 : R) else 0)).mpr (by simpa only [apply_ite, map_one, map_zero] using h)
    apply x.property.2 (1 - i)
    rintro _ ⟨y, rfl⟩
    apply specializes_iff_mem_closure.mp
    apply g.isEmbedding.isInducing.specializes_iff.mp
    have he := congrArg (fun q : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R[X]) => q y)
      (simplexOneSpecIso_vertex (k := k) (A := R) i)
    rw [Scheme.Hom.comp_apply] at he
    rw [he]
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    change p ≤ _
    exact hle.trans (show RingHom.ker (Polynomial.evalRingHom _) ≤
      specIdeal (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom _)) y) from
      fun w hw => by
        change (Polynomial.evalRingHom (if i = 0 then (1 : R) else 0)) w ∈ specIdeal y
        change (Polynomial.evalRingHom (if i = 0 then (1 : R) else 0)) w = 0 at hw
        rw [hw]
        exact (specIdeal y).zero_mem)
  have h0 : P.eval 0 ≠ 0 := by simpa using hne 1
  have h1 : P.eval 1 ≠ 0 := by simpa using hne 0
  exact ⟨P, hPi, h0, h1, hm, affine_simplex_endpoint_order P h0 h1 x.val hp⟩

end


section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open OMA.S_mo_248598

variable {Y : Scheme.{u}} [IsIntegral Y] {k : Type u} [Field k]
variable (f : Y ⟶ Spec (CommRingCat.of k)) (y : Y)

private noncomputable def primeDivisorFromStalk (n : ℕ) :
    primeDivisors (Y.fromSpecStalk y ≫ f) n ↪ primeDivisors f n := by
  letI := fromSpecStalk_flat y
  let e := Y.fromSpecStalk y
  exact (simplexBaseMap_primeDivisors f e (fromSpecStalk_genericPoint y) n
      (simplexBaseMap_stalkMap_isIso f e n)).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

private theorem primeDivisorFromStalk_val (n : ℕ) (x : primeDivisors (Y.fromSpecStalk y ≫ f) n) :
    (primeDivisorFromStalk f y n x).val = simplexBaseMap f (Y.fromSpecStalk y) n x.val := by
  rfl

private theorem mem_range_primeDivisorFromStalk (n : ℕ) (x : primeDivisors f n) :
    x ∈ Set.range (primeDivisorFromStalk f y n) ↔
      pullback.fst f (simplexProjection k n) x.val ⤳ y := by
  letI := fromSpecStalk_flat y
  let e := simplexBaseMap_primeDivisors f (Y.fromSpecStalk y) (fromSpecStalk_genericPoint y) n
      (simplexBaseMap_stalkMap_isIso f (Y.fromSpecStalk y) n)
  have h (a : primeDivisors f n) : pullback.fst f (simplexProjection k n) a.val ⤳ y ↔
      pullback.fst f (simplexProjection k n) a.val ∈ Set.range (Y.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]
    rfl
  constructor
  · rintro ⟨a, rfl⟩
    exact (h _).mpr (e a).property
  · intro h
    obtain ⟨a, ha⟩ := e.surjective ⟨x, (by rwa [Scheme.range_fromSpecStalk])⟩
    exact ⟨a, congrArg Subtype.val ha⟩

private noncomputable def cycleFromStalk (n : ℕ) (z : cycles f n) :
    cycles (Y.fromSpecStalk y ≫ f) n :=
  Finsupp.comapDomain (primeDivisorFromStalk f y n) z
    (primeDivisorFromStalk f y n).injective.injOn

private theorem boundary_fromStalk (n : ℕ) (z : cycles f (n + 1))
    (a : primeDivisors (Y.fromSpecStalk y ≫ f) n) :
    boundary (Y.fromSpecStalk y ≫ f) n (cycleFromStalk f y (n + 1) z) a =
      boundary f n z (primeDivisorFromStalk f y n a) := by
  classical
  haveI : Flat (Y.fromSpecStalk y) := fromSpecStalk_flat y
  have ha : ∀ i : Fin (n + 2),
      (pullback.fst f (simplexProjection k (n + 1)))
        (face f n i (primeDivisorFromStalk f y n a).val) ⤳ y := by
    intro i
    have h := (mem_range_primeDivisorFromStalk f y n (primeDivisorFromStalk f y n a)).mp ⟨a, rfl⟩
    have hface : face f n i ≫ pullback.fst f (simplexProjection k (n + 1)) =
        pullback.fst f (simplexProjection k n) := by
      simp only [face, pullback.map, pullback.lift_fst, Category.comp_id]
    rwa [← congrArg (fun m : simplexOver f n ⟶ Y => m (primeDivisorFromStalk f y n a).val) hface] at h
  induction z using Finsupp.induction_linear with
  | zero =>
      have hz : cycleFromStalk f y (n + 1) 0 = 0 := by ext; simp [cycleFromStalk, Finsupp.comapDomain_apply]
      simp [hz]
  | add u v hu hv =>
      have hadd : cycleFromStalk f y (n + 1) (u + v) =
          cycleFromStalk f y (n + 1) u + cycleFromStalk f y (n + 1) v := by
        ext
        simp [cycleFromStalk, Finsupp.comapDomain_apply]
      simp [hadd, map_add, hu, hv]
  | single x m =>
      by_cases hx : x ∈ Set.range (primeDivisorFromStalk f y (n + 1))
      · obtain ⟨x', rfl⟩ := hx
        rw [cycleFromStalk, Finsupp.comapDomain_single]
        simp only [boundary, Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply]
        simp only [primeDivisorFromStalk_val, intersectionMultiplicity_simplexBaseMap]
      · rw [cycleFromStalk, Finsupp.comapDomain_single_of_not_mem_range hx, map_zero]
        have hn := (mem_range_primeDivisorFromStalk f y (n + 1) x).not.mp hx
        have hzero (i : Fin (n + 2)) :
            intersectionMultiplicity (face f n i) x.val (primeDivisorFromStalk f y n a).val = 0 := by
          apply dif_neg
          intro hs
          exact hn ((hs.map (pullback.fst f (simplexProjection k (n + 1))).continuous).trans (ha i))
        simp only [Pi.zero_apply, boundary, Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply]
        simp [hzero]

end

section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open OMA.S_mo_248598

variable {Y : Scheme.{u}} [IsIntegral Y] {k : Type u} [Field k]
variable (f : Y ⟶ Spec (CommRingCat.of k)) (y : Y)

private noncomputable def oneCycleFromStalk :
    oneCycles f →+ oneCycles (Y.fromSpecStalk y ≫ f) where
  toFun z := ⟨cycleFromStalk f y 1 z.val, by
    change boundary (Y.fromSpecStalk y ≫ f) 0 (cycleFromStalk f y 1 z.val) = 0
    funext a
    rw [boundary_fromStalk]
    exact congrFun (show boundary f 0 z.val = 0 from z.property) (primeDivisorFromStalk f y 0 a)⟩
  map_zero' := by
    apply Subtype.ext
    ext a
    simp [cycleFromStalk, Finsupp.comapDomain_apply]
  map_add' z z' := by
    apply Subtype.ext
    ext a
    simp [cycleFromStalk, Finsupp.comapDomain_apply]

private theorem oneCycleFromStalk_boundary (z : oneCycles f) (hz : z ∈ oneBoundaries f) :
    oneCycleFromStalk f y z ∈ oneBoundaries (Y.fromSpecStalk y ≫ f) := by
  obtain ⟨w, hw⟩ : ∃ w, boundary f 1 w = (z.val : primeDivisors f 1 → ℤ) := hz
  refine ⟨cycleFromStalk f y 2 w, ?_⟩
  funext a
  change boundary (Y.fromSpecStalk y ≫ f) 1 (cycleFromStalk f y 2 w) a =
    cycleFromStalk f y 1 z.val a
  rw [boundary_fromStalk, cycleFromStalk, Finsupp.comapDomain_apply]
  exact congrFun hw (primeDivisorFromStalk f y 1 a)

private noncomputable def chowOneFromStalk :
    higherChowOne f →+ higherChowOne (Y.fromSpecStalk y ≫ f) :=
  QuotientAddGroup.map _ _ (oneCycleFromStalk f y) (fun z hz => oneCycleFromStalk_boundary f y z hz)

end

/- BEGIN EPISODE 3 -/

section
open scoped Polynomial

private theorem vertical_prime_mvPolynomial {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (n : ℕ) (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime]
    (hP : P.height = 1) (hvertical : P.comap MvPolynomial.C ≠ ⊥) :
    (P.comap MvPolynomial.C).height = 1 ∧ P = (P.comap MvPolynomial.C).map MvPolynomial.C := by
  let p := P.under R
  change p ≠ ⊥ at hvertical
  haveI : p.IsPrime := ‹P.IsPrime›.under R
  haveI : P.LiesOver p := ⟨rfl⟩
  let I := p.map (algebraMap R (MvPolynomial (Fin n) R))
  let J := P.map (Ideal.Quotient.mk I)
  have heq : P.height = p.height + J.height :=
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P
  have hle : p.height ≤ 1 := by
    rw [← hP, heq]
    exact self_le_add_right _ _
  have hp : p.height = 1 := le_antisymm hle
    (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hvertical))
  rw [hP, hp] at heq
  have hJ0 : J.height = 0 := by
    apply ENat.add_right_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤)
    simpa only [add_zero] using heq.symm
  haveI : I.IsPrime := by
    apply (Ideal.Quotient.isDomain_iff_prime I).mp
    let e : MvPolynomial (Fin n) (R ⧸ p) ≃+* MvPolynomial (Fin n) R ⧸ I :=
      (MvPolynomial.quotientEquivQuotientMvPolynomial p).toRingEquiv
    exact Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  have hJ : J = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp hJ0
  have hIP : I ≤ P := Ideal.map_comap_le
  change p.height = 1 ∧ P = I
  refine ⟨hp, ?_⟩
  simpa [J, Ideal.comap_map_mk hIP, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] using
    congrArg (Ideal.comap (Ideal.Quotient.mk I)) hJ

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_248598
open scoped AlgebraicGeometry Polynomial nonZeroDivisors Classical


private theorem specGerm_injective {R : CommRingCat.{u}} [IsDomain R] (x : Spec R) :
    Function.Injective (specGerm x) :=
  (ConcreteCategory.bijective_of_isIso (Spec.stalkIso R x).inv).1.comp
    (IsLocalization.injective (Localization.AtPrime (specIdeal x))
      (specIdeal x).primeCompl_le_nonZeroDivisors)

private theorem ring_ord_span_maximal {R : Type*} [CommRing R] [IsLocalRing R] (r : R)
    (hr : Ideal.span {r} = IsLocalRing.maximalIdeal R) : Ring.ord R r = 1 := by
  rw [Ring.ord, hr, Module.length_eq_one_iff]
  let S := R ⧸ IsLocalRing.maximalIdeal R
  change IsSimpleModule R S
  rw [isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
    (S := S) Ideal.Quotient.mk_surjective]
  letI := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  exact instIsSimpleModule _

private theorem specGerm_ord_indicator_height_one {R : CommRingCat.{u}} [IsDomain R] (x y : Spec R)
    (hx : (specIdeal x).height = 1) (hy : (specIdeal y).height = 1)
    (r : R) (hr : specIdeal x = Ideal.span {r}) :
    (Ring.ord ((Spec R).presheaf.stalk y) (specGerm y r)).toNat =
      (if x = y then 1 else 0 : ℕ) := by
  classical
  by_cases h : x = y
  · subst y
    have hm := specGerm_map_comap x (IsLocalRing.maximalIdeal ((Spec R).presheaf.stalk x))
    rw [specGerm_under, hr, Ideal.map_span, Set.image_singleton] at hm
    simp [ring_ord_span_maximal _ hm]
  · have hh : ¬ x ⤳ y := by
      intro hs
      apply h
      have hle := (PrimeSpectrum.le_iff_specializes _ _).mpr hs
      rcases lt_or_eq_of_le hle with hl | he
      · have ht : (specIdeal x).height + 1 ≤ (specIdeal y).height :=
          Ideal.height_add_one_le_of_lt_of_isPrime (show specIdeal x < specIdeal y from hl)
        rw [hx, hy] at ht
        exact ((by decide : ¬ ((1 : ℕ∞) + 1 ≤ 1)) ht).elim
      · exact he
    simp [h, Ring.ord_of_isUnit (specGerm_isUnit_of_not_specializes x y r hr hh)]

section

variable {k A : Type u} [Field k] [Field A] [Algebra k A]

private noncomputable abbrev stdBase (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

private theorem affine_one_height (x : simplexOver (stdBase k A) 1) :
    ringKrullDim ((simplexOver (stdBase k A) 1).presheaf.stalk x) =
      (specIdeal ((simplexOneSpecIso (k := k) (A := A)).hom x)).height := by
  rw [← specIdeal_stalk_krullDim]
  exact (ringKrullDim_eq_of_ringEquiv
    (asIso ((simplexOneSpecIso (k := k) (A := A)).hom.stalkMap x)).commRingCatIsoToRingEquiv).symm

private theorem affine_height {B : Type u} [CommRing B] [Algebra k B]
    (n : ℕ) (x : simplexOver (stdBase k B) n) :
    ringKrullDim ((simplexOver (stdBase k B) n).presheaf.stalk x) =
      (specIdeal ((simplexSpecIso (k := k) (A := B) n).hom x)).height := by
  rw [← specIdeal_stalk_krullDim]
  exact (ringKrullDim_eq_of_ringEquiv
    (asIso ((simplexSpecIso (k := k) (A := B) n).hom.stalkMap x)).commRingCatIsoToRingEquiv).symm

private theorem field_one_vertex_ideal (i : Fin 2) (y : Spec (CommRingCat.of A)) :
    specIdeal ((simplexOneSpecIso (k := k) (A := A)).hom (vertex (stdBase k A) 1 i y)) =
      RingHom.ker (Polynomial.evalRingHom (if i = 0 then (0 : A) else 1)) := by
  have h := congrArg (fun g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of A[X]) => g y)
    (simplexOneSpecIso_vertex (k := k) (A := A) (1 - i))
  rw [Scheme.Hom.comp_apply] at h
  have hi : 1 - (1 - i) = i := by fin_cases i <;> rfl
  rw [hi] at h
  rw [h]
  have hy : specIdeal y = ⊥ := Ideal.eq_bot_of_prime (specIdeal y)
  change (specIdeal y).comap (Polynomial.evalRingHom _) = _
  rw [hy, ← RingHom.ker_eq_comap_bot]
  fin_cases i <;> rfl

private theorem field_one_admissible (x : simplexOver (stdBase k A) 1) (P : A[X])
    (hp : specIdeal ((simplexOneSpecIso (k := k) (A := A)).hom x) = Ideal.span {P}) :
    (∀ i : Fin 2, ¬ Set.range (vertex (stdBase k A) 1 i) ⊆ closure ({x} : Set _)) ↔
      P.eval 0 ≠ 0 ∧ P.eval 1 ≠ 0 := by
  have hi (i : Fin 2) :
      (¬ Set.range (vertex (stdBase k A) 1 i) ⊆ closure ({x} : Set _)) ↔
        P.eval (if i = 0 then (0 : A) else 1) ≠ 0 := by
    rw [vertex_admissible_iff_generic]
    apply not_congr
    rw [← (simplexOneSpecIso (k := k) (A := A)).hom.isEmbedding.isInducing.specializes_iff]
    let a := (simplexOneSpecIso (k := k) (A := A)).hom x
    let y := genericPoint (Spec (CommRingCat.of A))
    let b := (simplexOneSpecIso (k := k) (A := A)).hom (vertex (stdBase k A) 1 i y)
    change a ⤳ b ↔ _
    refine (PrimeSpectrum.le_iff_specializes a b).symm.trans ?_
    change specIdeal a ≤ specIdeal b ↔ _
    rw [show specIdeal a = _ from hp, show specIdeal b = _ from field_one_vertex_ideal i y,
      Ideal.span_singleton_le_iff_mem]
    rfl
  constructor
  · intro h
    exact ⟨by simpa using (hi 0).mp (h 0), by simpa using (hi 1).mp (h 1)⟩
  · rintro ⟨h0, h1⟩ i
    apply (hi i).mpr
    fin_cases i <;> assumption

private theorem field_one_equation (x : primeDivisors (stdBase k A) 1) :
    ∃ P : A[X], Irreducible P ∧ P.eval 0 ≠ 0 ∧ P.eval 1 ≠ 0 ∧
      specIdeal ((simplexOneSpecIso (k := k) (A := A)).hom x.val) = Ideal.span {P} := by
  let p := specIdeal ((simplexOneSpecIso (k := k) (A := A)).hom x.val)
  have ht : p.height = 1 := WithBot.coe_inj.mp ((affine_one_height x.val).symm.trans x.property.1)
  let P := Submodule.IsPrincipal.generator p
  have hp : p = Ideal.span {P} := (Ideal.span_singleton_generator p).symm
  have hn : P ≠ 0 := by
    intro he
    exact p.ne_bot_of_height_eq_one ht (hp.trans (Ideal.span_singleton_eq_bot.mpr he))
  have hP : Irreducible P := ((Ideal.span_singleton_prime hn).mp (hp ▸ inferInstance)).irreducible
  obtain ⟨h0, h1⟩ := (field_one_admissible x.val P hp).mp x.property.2
  exact ⟨P, hP, h0, h1, hp⟩

private noncomputable def fieldOnePrime (P : A[X]) (hP : Irreducible P) (h0 : P.eval 0 ≠ 0)
    (h1 : P.eval 1 ≠ 0) : primeDivisors (stdBase k A) 1 := by
  let a : Spec (CommRingCat.of A[X]) :=
    ⟨Ideal.span {P}, (Ideal.span_singleton_prime hP.ne_zero).mpr hP.prime⟩
  let x := (simplexOneSpecIso (k := k) (A := A)).inv a
  have he : (simplexOneSpecIso (k := k) (A := A)).hom x = a :=
    congrArg (fun m : Spec (CommRingCat.of A[X]) ⟶ Spec (CommRingCat.of A[X]) => m a)
      (simplexOneSpecIso (k := k) (A := A)).inv_hom_id
  have hp : specIdeal ((simplexOneSpecIso (k := k) (A := A)).hom x) = Ideal.span {P} :=
    congrArg specIdeal he
  refine ⟨x, ?_, (field_one_admissible x P hp).mpr ⟨h0, h1⟩⟩
  rw [affine_one_height, hp, Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hP.ne_zero) hP.not_isUnit]
  rfl

private theorem fieldOnePrime_ideal (P : A[X]) (hP : Irreducible P) (h0 : P.eval 0 ≠ 0)
    (h1 : P.eval 1 ≠ 0) :
    specIdeal ((simplexOneSpecIso (k := k) (A := A)).hom
      (fieldOnePrime (k := k) P hP h0 h1).val) = Ideal.span {P} := by
  have h := congrArg (fun (g : Spec (CommRingCat.of A[X]) ⟶ Spec (CommRingCat.of A[X])) =>
      specIdeal (g ⟨Ideal.span {P}, (Ideal.span_singleton_prime hP.ne_zero).mpr hP.prime⟩))
    (simplexOneSpecIso (k := k) (A := A)).inv_hom_id
  exact h

private theorem polynomial_ratio_eq_of_span_eq (P Q : A[X]) (h : Ideal.span {P} = Ideal.span {Q}) :
    P.eval 1 / P.eval 0 = Q.eval 1 / Q.eval 0 := by
  obtain ⟨a, ha⟩ := (Ideal.span_singleton_eq_span_singleton.mp h).symm
  obtain ⟨c, hc, hca⟩ := Polynomial.isUnit_iff.mp a.isUnit
  rw [← ha, ← hca, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]
  exact mul_div_mul_right _ _ (isUnit_iff_ne_zero.mp hc)

end

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_248598
open scoped AlgebraicGeometry Polynomial nonZeroDivisors


section

variable {k A : Type u} [Field k] [Field A] [Algebra k A]

private noncomputable def fieldEndpoint (x : primeDivisors (stdBase k A) 1) : Aˣ :=
  Units.mk0 ((field_one_equation x).choose.eval 1 / (field_one_equation x).choose.eval 0)
    (div_ne_zero (field_one_equation x).choose_spec.2.2.1 (field_one_equation x).choose_spec.2.1)

private theorem fieldEndpoint_val (x : primeDivisors (stdBase k A) 1) (P : A[X])
    (hp : specIdeal ((simplexOneSpecIso (k := k) (A := A)).hom x.val) = Ideal.span {P}) :
    (fieldEndpoint x : A) = P.eval 1 / P.eval 0 :=
  polynomial_ratio_eq_of_span_eq _ _ ((field_one_equation x).choose_spec.2.2.2.symm.trans hp)

private noncomputable def fieldRatio : cycles (stdBase k A) 1 →+ Additive Aˣ :=
  Finsupp.liftAddHom fun x => zmultiplesHom (Additive Aˣ) (Additive.ofMul (fieldEndpoint x))

private theorem fieldRatio_single (x : primeDivisors (stdBase k A) 1) (m : ℤ) :
    fieldRatio (Finsupp.single x m) = Additive.ofMul (fieldEndpoint x ^ m) := by
  rw [fieldRatio, Finsupp.liftAddHom_apply_single]
  rfl

private noncomputable def fieldOrder (P : A[X]) (x : primeDivisors (stdBase k A) 1) : ℤ :=
  let y := (simplexOneSpecIso (k := k) (A := A)).hom x.val
  (Ring.ord ((Spec (CommRingCat.of A[X])).presheaf.stalk y) (specGerm y P)).toNat

private theorem fieldOrder_mul (P Q : A[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (x : primeDivisors (stdBase k A) 1) :
    fieldOrder (P * Q) x = fieldOrder P x + fieldOrder Q x := by
  let y := (simplexOneSpecIso (k := k) (A := A)).hom x.val
  let B := (Spec (CommRingCat.of A[X])).presheaf.stalk y
  haveI : IsNoetherianRing B := inferInstance
  haveI : Ring.KrullDimLE 1 B := by
    apply Ring.krullDimLE_iff.mpr
    rw [specIdeal_stalk_krullDim y, ← affine_one_height x.val, x.property.1]
    exact le_rfl
  have hn (T : A[X]) (hT : T ≠ 0) : specGerm y T ∈ B⁰ :=
    mem_nonZeroDivisors_of_ne_zero fun h => hT ((specGerm_injective y) (h.trans (map_zero _).symm))
  unfold fieldOrder
  dsimp only
  rw [map_mul, Ring.ord_mul _ (hn Q hQ),
    ENat.toNat_add (Ring.ord_ne_top (hn P hP)) (Ring.ord_ne_top (hn Q hQ)), Nat.cast_add]

set_option maxHeartbeats 1000000 in
private theorem fieldPolynomialCycle (P : A[X]) (h0 : P.eval 0 ≠ 0) (h1 : P.eval 1 ≠ 0) :
    ∃ z : cycles (stdBase k A) 1, (∀ x, z x = fieldOrder P x) ∧
      ((Additive.toMul (fieldRatio z) : Aˣ) : A) = P.eval 1 / P.eval 0 := by
  classical
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at h0
  | unit P hP =>
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hP
    refine ⟨0, fun x => ?_, ?_⟩
    · let y := (simplexOneSpecIso (k := k) (A := A)).hom x.val
      have hu := hP.map (specGerm y).hom
      simp [fieldOrder, y, Ring.ord_of_isUnit hu]
    · simp [div_self (isUnit_iff_ne_zero.mp hc)]
  | mul P Q hP hQ ih =>
    rw [mul_comm Q P] at h0 h1 ⊢
    have h0' : P.eval 0 * Q.eval 0 ≠ 0 := by simpa using h0
    have h1' : P.eval 1 * Q.eval 1 ≠ 0 := by simpa using h1
    obtain ⟨z, hz, hr⟩ := ih (left_ne_zero_of_mul h0') (left_ne_zero_of_mul h1')
    let x : primeDivisors (stdBase k A) 1 :=
      fieldOnePrime Q hQ (right_ne_zero_of_mul h0') (right_ne_zero_of_mul h1')
    have hx : specIdeal ((simplexOneSpecIso (k := k) (A := A)).hom x.val) =
        Ideal.span {Q} := fieldOnePrime_ideal _ _ _ _
    refine ⟨z + Finsupp.single x 1, fun y => ?_, ?_⟩
    · have hf := specGerm_ord_indicator_height_one
        ((simplexOneSpecIso (k := k) (A := A)).hom x.val)
        ((simplexOneSpecIso (k := k) (A := A)).hom y.val)
        (WithBot.coe_inj.mp ((affine_one_height x.val).symm.trans x.property.1))
        (WithBot.coe_inj.mp ((affine_one_height y.val).symm.trans y.property.1))
        Q hx
      have he : ((simplexOneSpecIso (k := k) (A := A)).hom x.val =
          (simplexOneSpecIso (k := k) (A := A)).hom y.val) ↔ x = y :=
        ⟨fun h => Subtype.ext ((simplexOneSpecIso (k := k) (A := A)).hom.isEmbedding.injective h),
          fun h => congrArg (fun z : primeDivisors (stdBase k A) 1 => (simplexOneSpecIso (k := k) (A := A)).hom z.val) h⟩
      simp only [he] at hf
      rw [Finsupp.add_apply, hz, fieldOrder_mul P Q
        hP hQ.ne_zero]
      congr 1
      unfold fieldOrder
      dsimp only
      rw [hf]
      by_cases h : x = y <;> simp [h, Finsupp.single_apply]
    · rw [map_add, fieldRatio_single]
      change ((Additive.toMul (fieldRatio z) : Aˣ) : A) * ((fieldEndpoint x ^ (1 : ℤ) : Aˣ) : A) = _
      rw [zpow_one, hr, fieldEndpoint_val x Q hx, Polynomial.eval_mul, Polynomial.eval_mul,
        mul_div_mul_comm]

private theorem fieldPolynomialCycle_ratio (P : A[X]) (h0 : P.eval 0 ≠ 0) (h1 : P.eval 1 ≠ 0)
    (z : cycles (stdBase k A) 1) (hz : ∀ x, z x = fieldOrder P x) :
    ((Additive.toMul (fieldRatio z) : Aˣ) : A) = P.eval 1 / P.eval 0 := by
  obtain ⟨w, hw, hr⟩ := fieldPolynomialCycle (k := k) P h0 h1
  rw [show z = w from Finsupp.ext fun x => (hz x).trans (hw x).symm]
  exact hr

end

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_248598
open scoped AlgebraicGeometry Polynomial nonZeroDivisors


private noncomputable def affineVertexEval (A : Type u) [CommRing A] (n : ℕ) (j : Fin (n + 1)) :
    MvPolynomial (Fin n) A →+* A :=
  MvPolynomial.eval (fun l => if l.succ = j then 1 else 0)

private theorem simplexSpecIso_vertex {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (n : ℕ) (j : Fin (n + 1)) :
    vertex (stdBase k A) n j ≫ (simplexSpecIso (k := k) (A := A) n).hom =
      Spec.map (CommRingCat.ofHom (affineVertexEval A n j)) := by
  apply (cancel_mono (simplexSpecIso (k := k) (A := A) n).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [Category.assoc, simplexSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (affineVertexEval A n j).comp MvPolynomial.C = RingHom.id _ :=
      RingHom.ext fun a => by simp [affineVertexEval]
    rw [h]
    simp only [vertex, pullback.lift_fst]
    exact (Spec.map_id _).symm
  · rw [Category.assoc, simplexSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    unfold vertex
    rw [pullback.lift_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply MvPolynomial.ringHom_ext
    · simp [affineVertexEval]
    · intro l
      by_cases h : l.succ = j <;> simp [affineVertexEval, h]

section

variable {k A : Type u} [Field k] [Field A] [Algebra k A]

private theorem field_affine_admissible (n : ℕ) (x : simplexOver (stdBase k A) n)
    (H : MvPolynomial (Fin n) A)
    (hH : specIdeal ((simplexSpecIso (k := k) (A := A) n).hom x) = Ideal.span {H}) :
    (∀ i : Fin (n + 1), ¬ Set.range (vertex (stdBase k A) n i) ⊆ closure ({x} : Set _)) ↔
      ∀ i, affineVertexEval A n i H ≠ 0 := by
  apply forall_congr'
  intro i
  rw [vertex_admissible_iff_generic]
  apply not_congr
  rw [← (simplexSpecIso (k := k) (A := A) n).hom.isEmbedding.isInducing.specializes_iff]
  refine (PrimeSpectrum.le_iff_specializes _ _).symm.trans ?_
  let η := genericPoint (Spec (CommRingCat.of A))
  have he := congrArg (fun g : Spec (CommRingCat.of A) ⟶
    Spec (CommRingCat.of (MvPolynomial (Fin n) A)) => g η) (simplexSpecIso_vertex n i (k := k) (A := A))
  rw [Scheme.Hom.comp_apply] at he
  change specIdeal ((simplexSpecIso (k := k) (A := A) n).hom x) ≤
    specIdeal ((simplexSpecIso (k := k) (A := A) n).hom (vertex (stdBase k A) n i η)) ↔ _
  rw [he, hH, Ideal.span_singleton_le_iff_mem]
  change affineVertexEval A n i H ∈ specIdeal η ↔ _
  rw [show specIdeal η = ⊥ from Ideal.eq_bot_of_prime _, Ideal.mem_bot]

private theorem triangle_affineVertexEval (H : MvPolynomial (Fin 2) A) :
    affineVertexEval A 2 0 H = (edge 2 H).eval 0 ∧
    affineVertexEval A 2 1 H = (edge 2 H).eval 1 ∧
    affineVertexEval A 2 2 H = (edge 1 H).eval 1 := by
  have h0 : affineVertexEval A 2 0 = (Polynomial.evalRingHom 0).comp (edge 2) := by
    apply MvPolynomial.ringHom_ext
    · simp [affineVertexEval, edge_C]
    · intro j
      fin_cases j <;> simp [affineVertexEval, edge_X]
  have h1 : affineVertexEval A 2 1 = (Polynomial.evalRingHom 1).comp (edge 2) := by
    apply MvPolynomial.ringHom_ext
    · simp [affineVertexEval, edge_C]
    · intro j
      fin_cases j <;> simp [affineVertexEval, edge_X]
  have h2 : affineVertexEval A 2 2 = (Polynomial.evalRingHom 1).comp (edge 1) := by
    apply MvPolynomial.ringHom_ext
    · simp [affineVertexEval, edge_C]
    · intro j
      fin_cases j <;> simp [affineVertexEval, edge_X]
  exact ⟨DFunLike.congr_fun h0 H, DFunLike.congr_fun h1 H, DFunLike.congr_fun h2 H⟩

private theorem field_two_equation (x : primeDivisors (stdBase k A) 2) :
    ∃ H : MvPolynomial (Fin 2) A, Irreducible H ∧
      (∀ i, affineVertexEval A 2 i H ≠ 0) ∧
      specIdeal ((simplexSpecIso (k := k) (A := A) 2).hom x.val) = Ideal.span {H} := by
  let p := specIdeal ((simplexSpecIso (k := k) (A := A) 2).hom x.val)
  have ht : p.height = 1 := WithBot.coe_inj.mp ((affine_height 2 x.val).symm.trans x.property.1)
  haveI := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one ht
  let H := Submodule.IsPrincipal.generator p
  have hH : p = Ideal.span {H} := (Ideal.span_singleton_generator p).symm
  have hn : H ≠ 0 := by
    intro he
    exact p.ne_bot_of_height_eq_one ht (hH.trans (Ideal.span_singleton_eq_bot.mpr he))
  have hr : Irreducible H := ((Ideal.span_singleton_prime hn).mp (hH ▸ inferInstance)).irreducible
  exact ⟨H, hr, (field_affine_admissible 2 x.val H hH).mp x.property.2, hH⟩

private theorem field_two_prime (H : MvPolynomial (Fin 2) A) (hH : Irreducible H)
    (h : ∀ i, affineVertexEval A 2 i H ≠ 0) :
    ∃ x : primeDivisors (stdBase k A) 2,
      specIdeal ((simplexSpecIso (k := k) (A := A) 2).hom x.val) = Ideal.span {H} := by
  let a : Spec (CommRingCat.of (MvPolynomial (Fin 2) A)) :=
    ⟨Ideal.span {H}, (Ideal.span_singleton_prime hH.ne_zero).mpr hH.prime⟩
  let e := simplexSpecIso (k := k) (A := A) 2
  let x := e.inv a
  have he : e.hom x = a := by
    exact congrArg (fun (g : Spec (CommRingCat.of (MvPolynomial (Fin 2) A)) ⟶ _) => g a) e.inv_hom_id
  have hp : specIdeal (e.hom x) = Ideal.span {H} := congrArg specIdeal he
  refine ⟨⟨x, ?_, (field_affine_admissible 2 x H hp).mpr h⟩, hp⟩
  rw [affine_height, hp, Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hH.ne_zero) hH.not_isUnit]
  rfl

private theorem field_edge_nonzero (H : MvPolynomial (Fin 2) A) (h : ∀ i, affineVertexEval A 2 i H ≠ 0)
    (i : Fin 3) : (edge i H).eval 0 ≠ 0 ∧ (edge i H).eval 1 ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := triangle_affineVertexEval H
  obtain ⟨ha, hb, hc⟩ := triangle_endpoints H
  have he0 : (edge 2 H).eval 0 ≠ 0 := h0 ▸ h 0
  have he1 : (edge 2 H).eval 1 ≠ 0 := h1 ▸ h 1
  have he2 : (edge 1 H).eval 1 ≠ 0 := h2 ▸ h 2
  fin_cases i
  · exact ⟨fun he => he1 (ha.symm.trans he), fun he => he2 (hb.symm.trans he)⟩
  · exact ⟨fun he => he0 (hc.symm.trans he), he2⟩
  · exact ⟨he0, he1⟩

private theorem field_boundary_single (x : primeDivisors (stdBase k A) 2) :
    ∃ z : cycles (stdBase k A) 1, (∀ a, z a = boundary (stdBase k A) 1 (Finsupp.single x 1) a) ∧
      fieldRatio z = 0 := by
  obtain ⟨H, _, hH, hx⟩ := field_two_equation x
  choose z hz hr using fun i : Fin 3 => fieldPolynomialCycle (k := k) (edge i H)
    (field_edge_nonzero H hH i).1 (field_edge_nonzero H hH i).2
  refine ⟨z 0 - z 1 + z 2, fun a => ?_, ?_⟩
  · simp only [Finsupp.add_apply, Finsupp.sub_apply, hz, fieldOrder, boundary,
      Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply, one_mul, Fin.sum_univ_three]
    rw [Fin.sum_univ_three]
    simp only [affine_edge_order x.val a.val H hx]
    norm_num
    ring
  · rw [map_add, map_sub]
    change (Additive.toMul (fieldRatio (z 0)) / Additive.toMul (fieldRatio (z 1)) *
      Additive.toMul (fieldRatio (z 2)) : Aˣ) = 1
    apply Units.ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_one]
    change ((Additive.toMul (fieldRatio (z 0)) : Aˣ) : A) /
      ((Additive.toMul (fieldRatio (z 1)) : Aˣ) : A) * ((Additive.toMul (fieldRatio (z 2)) : Aˣ) : A) = 1
    rw [hr, hr, hr]
    exact triangle_ratio H (field_edge_nonzero H hH 2).1
      (field_edge_nonzero H hH 2).2 (field_edge_nonzero H hH 1).2

private theorem field_boundary_ratio (w : cycles (stdBase k A) 2) :
    ∃ z : cycles (stdBase k A) 1, (∀ a, z a = boundary (stdBase k A) 1 w a) ∧
      fieldRatio z = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp, map_zero _⟩
  | add w w' ih ih' =>
    obtain ⟨a, ha, hra⟩ := ih
    obtain ⟨b, hb, hrb⟩ := ih'
    exact ⟨a + b, fun x => by simp [ha, hb], by simp [hra, hrb]⟩
  | single x m =>
    obtain ⟨z, hz, hr⟩ := field_boundary_single x
    refine ⟨m • z, fun a => ?_, by rw [map_zsmul, hr, zsmul_zero]⟩
    rw [show Finsupp.single x m = m • Finsupp.single x (1 : ℤ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_zsmul]
    exact congrArg (m • ·) (hz a)

end

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_248598
open scoped AlgebraicGeometry Polynomial nonZeroDivisors


section

variable {k A : Type u} [Field k] [Field A] [Algebra k A]

private theorem fieldTriangleCycle (H : MvPolynomial (Fin 2) A)
    (hH : ∀ i, affineVertexEval A 2 i H ≠ 0) :
    ∃ w : cycles (stdBase k A) 2, ∀ a, boundary (stdBase k A) 1 w a =
      fieldOrder (edge 0 H) a - fieldOrder (edge 1 H) a + fieldOrder (edge 2 H) a := by
  classical
  induction H using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hH 0 (map_zero _)).elim
  | unit H hU =>
    refine ⟨0, fun a => ?_⟩
    let y := (simplexOneSpecIso (k := k) (A := A)).hom a.val
    have hu (i : Fin 3) := (hU.map (edge i)).map (specGerm y).hom
    simp [fieldOrder, y, Ring.ord_of_isUnit (hu 0), Ring.ord_of_isUnit (hu 1),
      Ring.ord_of_isUnit (hu 2)]
  | mul H P hHne hP ih =>
    have h₁ (i : Fin 3) : affineVertexEval A 2 i P ≠ 0 :=
      left_ne_zero_of_mul (by simpa only [map_mul] using hH i)
    have h₂ (i : Fin 3) : affineVertexEval A 2 i H ≠ 0 :=
      right_ne_zero_of_mul (by simpa only [map_mul] using hH i)
    obtain ⟨x, hx⟩ := field_two_prime (k := k) P hP h₁
    obtain ⟨w, hw⟩ := ih h₂
    refine ⟨Finsupp.single x 1 + w, fun a => ?_⟩
    have hn (Q : MvPolynomial (Fin 2) A) (hQ : ∀ i, affineVertexEval A 2 i Q ≠ 0)
        (i : Fin 3) : edge i Q ≠ 0 :=
      fun he => (field_edge_nonzero Q hQ i).1 (by simp [he])
    have hore (i : Fin 3) : fieldOrder (edge i (P * H)) a =
        fieldOrder (edge i P) a + fieldOrder (edge i H) a := by
      rw [map_mul, fieldOrder_mul _ _ (hn P h₁ i) (hn H h₂ i)]
    rw [map_add, Pi.add_apply, hw]
    simp only [hore, boundary, Finsupp.liftAddHom_apply_single,
      AddMonoidHom.mk'_apply, one_mul]
    rw [Fin.sum_univ_three]
    simp only [affine_edge_order x.val a.val P hx, fieldOrder]
    norm_num
    ring

private noncomputable def fieldDivisor (P : A[X]) (h₀ : P.eval 0 ≠ 0) (h₁ : P.eval 1 ≠ 0) :
    cycles (stdBase k A) 1 := (fieldPolynomialCycle (k := k) P h₀ h₁).choose

private theorem fieldDivisor_apply (P : A[X]) (h₀ : P.eval 0 ≠ 0) (h₁ : P.eval 1 ≠ 0)
    (x : primeDivisors (stdBase k A) 1) :
    fieldDivisor P h₀ h₁ x = fieldOrder P x :=
  (fieldPolynomialCycle (k := k) P h₀ h₁).choose_spec.1 x

private noncomputable def linearUnitPolynomial (a : Aˣ) : A[X] :=
  1 + Polynomial.C ((a : A) - 1) * Polynomial.X

private theorem linearUnitPolynomial_zero (a : Aˣ) : (linearUnitPolynomial a).eval 0 = 1 := by
  simp [linearUnitPolynomial]

private theorem linearUnitPolynomial_one (a : Aˣ) : (linearUnitPolynomial a).eval 1 = (a : A) := by
  simp [linearUnitPolynomial]

private noncomputable def fieldLinearCycle (a : Aˣ) : cycles (stdBase k A) 1 :=
  fieldDivisor (linearUnitPolynomial a)
    (by rw [linearUnitPolynomial_zero]; exact one_ne_zero)
    (by rw [linearUnitPolynomial_one]; exact Units.ne_zero a)

private theorem fieldOrder_of_isUnit (P : A[X]) (hP : IsUnit P)
    (x : primeDivisors (stdBase k A) 1) : fieldOrder P x = 0 := by
  let y := (simplexOneSpecIso (k := k) (A := A)).hom x.val
  have hu := hP.map (specGerm y).hom
  simp [fieldOrder, y, Ring.ord_of_isUnit hu]

private theorem fieldDivisor_reduce (P : A[X]) (h₀ : P.eval 0 ≠ 0) (h₁ : P.eval 1 ≠ 0) :
    ∃ w : cycles (stdBase k A) 2, ∀ x, boundary (stdBase k A) 1 w x =
      fieldDivisor P h₀ h₁ x -
        fieldLinearCycle (Units.mk0 (P.eval 1 / P.eval 0) (div_ne_zero h₁ h₀)) x := by
  let Q := Polynomial.C (P.eval 0)⁻¹ * P
  let a := Units.mk0 (P.eval 1 / P.eval 0) (div_ne_zero h₁ h₀)
  have hQ₀ : Q.eval 0 = 1 := by simp [Q, h₀]
  have hQ₁ : Q.eval 1 = (a : A) := by simp [Q, a, div_eq_mul_inv, mul_comm]
  obtain ⟨H, h0, h1, h2⟩ := triangle_interpolation Q hQ₀ (a : A) hQ₁
  have hn : ∀ i, affineVertexEval A 2 i H ≠ 0 := by
    obtain ⟨he0, he1, he2⟩ := triangle_affineVertexEval H
    intro i
    fin_cases i
    · change affineVertexEval A 2 0 H ≠ 0
      rw [he0, h2, hQ₀]
      exact one_ne_zero
    · change affineVertexEval A 2 1 H ≠ 0
      rw [he1, h2, hQ₁]
      exact Units.ne_zero a
    · change affineVertexEval A 2 2 H ≠ 0
      rw [he2, show edge 1 H = linearUnitPolynomial a from h1, linearUnitPolynomial_one]
      exact Units.ne_zero a
  obtain ⟨w, hw⟩ := fieldTriangleCycle (k := k) H hn
  refine ⟨w, fun x => ?_⟩
  have hunit : IsUnit (Polynomial.C ((P.eval 0)⁻¹)) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero h₀)).map Polynomial.C
  rw [hw, h0, show edge 1 H = linearUnitPolynomial a from h1, h2,
    fieldOrder_of_isUnit _ ((isUnit_iff_ne_zero.mpr (Units.ne_zero a)).map Polynomial.C),
    fieldDivisor_apply, fieldLinearCycle, fieldDivisor_apply, show Q = Polynomial.C (P.eval 0)⁻¹ * P from rfl,
    fieldOrder_mul _ _ hunit.ne_zero (fun h => h₀ (by simp [h])),
    fieldOrder_of_isUnit _ hunit, zero_add]
  ring

private noncomputable def fieldBoundaries : AddSubgroup (cycles (stdBase k A) 1) :=
  (boundary (stdBase k A) 1).range.comap Finsupp.coeFnAddHom

private noncomputable def fieldClass : cycles (stdBase k A) 1 →+
    cycles (stdBase k A) 1 ⧸ fieldBoundaries :=
  QuotientAddGroup.mk' fieldBoundaries

private theorem fieldClass_reduce (P : A[X]) (h₀ : P.eval 0 ≠ 0) (h₁ : P.eval 1 ≠ 0) :
    fieldClass (k := k) (fieldDivisor P h₀ h₁) =
      fieldClass (fieldLinearCycle (Units.mk0 (P.eval 1 / P.eval 0) (div_ne_zero h₁ h₀))) := by
  obtain ⟨w, hw⟩ := fieldDivisor_reduce (k := k) P h₀ h₁
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨w, funext hw⟩

private noncomputable def fieldLinearClass : Additive Aˣ →+
    cycles (stdBase k A) 1 ⧸ fieldBoundaries where
  toFun a := fieldClass (fieldLinearCycle (Additive.toMul a))
  map_zero' := by
    have hp : linearUnitPolynomial (1 : Aˣ) = 1 := by simp [linearUnitPolynomial]
    have hz : fieldLinearCycle (k := k) (1 : Aˣ) = 0 := by
      ext x
      simp only [fieldLinearCycle, fieldDivisor_apply, Finsupp.zero_apply, hp]
      exact fieldOrder_of_isUnit _ isUnit_one _
    change fieldClass (fieldLinearCycle (1 : Aˣ)) = 0
    rw [hz, map_zero]
  map_add' a b := by
    let U := linearUnitPolynomial (Additive.toMul a)
    let V := linearUnitPolynomial (Additive.toMul b)
    have hU₀ : U.eval 0 = 1 := linearUnitPolynomial_zero _
    have hV₀ : V.eval 0 = 1 := linearUnitPolynomial_zero _
    have hU₁ : U.eval 1 = ((Additive.toMul a : Aˣ) : A) := linearUnitPolynomial_one _
    have hV₁ : V.eval 1 = ((Additive.toMul b : Aˣ) : A) := linearUnitPolynomial_one _
    have h₀ : (U * V).eval 0 ≠ 0 := by simp [Polynomial.eval_mul, hU₀, hV₀]
    have h₁ : (U * V).eval 1 ≠ 0 := by
      simpa [Polynomial.eval_mul, hU₁, hV₁] using
        mul_ne_zero (Units.ne_zero (Additive.toMul a)) (Units.ne_zero (Additive.toMul b))
    have hc := fieldClass_reduce (k := k) (U * V) h₀ h₁
    have hu : Units.mk0 ((U * V).eval 1 / (U * V).eval 0) (div_ne_zero h₁ h₀) =
        Additive.toMul (a + b) := by
      apply Units.ext
      change (U * V).eval 1 / (U * V).eval 0 = ((Additive.toMul (a + b) : Aˣ) : A)
      simp [Polynomial.eval_mul, hU₀, hV₀, hU₁, hV₁]
    have hd : fieldDivisor (k := k) (U * V) h₀ h₁ =
        fieldLinearCycle (Additive.toMul a) + fieldLinearCycle (Additive.toMul b) := by
      ext x
      have hUne : U ≠ 0 := fun he => one_ne_zero (hU₀.symm.trans (by simp [he]))
      have hVne : V ≠ 0 := fun he => one_ne_zero (hV₀.symm.trans (by simp [he]))
      simp only [fieldDivisor_apply, Finsupp.add_apply, fieldLinearCycle]
      exact fieldOrder_mul U V hUne hVne x
    rw [hu, hd, map_add] at hc
    exact hc.symm

private theorem fieldClass_eq_linear (z : cycles (stdBase k A) 1) :
    fieldClass z = fieldLinearClass (fieldRatio z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x m =>
    have hm : Finsupp.single x m = m • Finsupp.single x (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hm, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    obtain ⟨P, _, h₀, h₁, hP⟩ := field_one_equation x
    have hd : Finsupp.single x (1 : ℤ) = fieldDivisor P h₀ h₁ := by
      ext y
      rw [fieldDivisor_apply]
      have hf := specGerm_ord_indicator_height_one
        ((simplexOneSpecIso (k := k) (A := A)).hom x.val)
        ((simplexOneSpecIso (k := k) (A := A)).hom y.val)
        (WithBot.coe_inj.mp ((affine_one_height x.val).symm.trans x.property.1))
        (WithBot.coe_inj.mp ((affine_one_height y.val).symm.trans y.property.1)) P hP
      have he : ((simplexOneSpecIso (k := k) (A := A)).hom x.val =
          (simplexOneSpecIso (k := k) (A := A)).hom y.val) ↔ x = y := by
        exact ⟨fun h => Subtype.ext ((simplexOneSpecIso (k := k) (A := A)).hom.isEmbedding.injective h),
          fun h => congrArg (fun q : primeDivisors (stdBase k A) 1 => (simplexOneSpecIso (k := k)
            (A := A)).hom q.val) h⟩
      simp only [he] at hf
      unfold fieldOrder
      dsimp only
      rw [hf]
      by_cases h : x = y <;> simp [he, h]
    have he : fieldEndpoint x = Units.mk0 (P.eval 1 / P.eval 0) (div_ne_zero h₁ h₀) :=
      Units.ext (fieldEndpoint_val x P hP)
    rw [fieldRatio_single, zpow_one, he, hd]
    exact fieldClass_reduce P h₀ h₁

private theorem fieldRatio_ker (z : cycles (stdBase k A) 1) (hz : fieldRatio z = 0) :
    ∃ w : cycles (stdBase k A) 2, ∀ x, boundary (stdBase k A) 1 w x = z x := by
  obtain ⟨w, hw⟩ : z ∈ fieldBoundaries := (QuotientAddGroup.eq_zero_iff _).mp (by
    change fieldClass z = 0
    rw [fieldClass_eq_linear, hz, map_zero])
  exact ⟨w, congrFun hw⟩

end

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_248598
open scoped AlgebraicGeometry


private noncomputable def simplexAffineSpace {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) (n : ℕ) :
    𝔸(ULift.{u} (Fin n); Y) ≅ simplexOver f n := by
  let r := (MvPolynomial.renameEquiv k (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)).toRingEquiv
  let e := AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k) ≪≫
    Scheme.Spec.mapIso r.symm.toCommRingCatIso.op
  have he : e.inv ≫ 𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k) =
      simplexProjection k n := by
    simp only [e, Iso.trans_inv, Category.assoc, AffineSpace.SpecIso_inv_over,
      Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op]
    rw [← Spec.map_comp]
    congr 1
    ext c
    simp [r, simplexProjection]
  let h := (AffineSpace.isPullback_map (n := ULift.{u} (Fin n)) f).flip
  exact (h.of_iso (fst' := 𝔸(ULift.{u} (Fin n); Y) ↘ Y)
    (snd' := AffineSpace.map (ULift.{u} (Fin n)) f ≫ e.hom)
    (f' := f) (g' := simplexProjection k n)
    (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp)
    (by rw [← he, Iso.hom_inv_id_assoc]; simp)).isoPullback

private theorem simplex_integral {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (f : Y ⟶ Spec (CommRingCat.of k)) (n : ℕ) : IsIntegral (simplexOver f n) :=
  IsIntegral.of_isIso (simplexAffineSpace f n).hom

private theorem simplex_noetherian {k : Type u} [Field k] {Y : Scheme.{u}} [IsNoetherian Y]
    (f : Y ⟶ Spec (CommRingCat.of k)) (n : ℕ) : IsNoetherian (simplexOver f n) := by
  let g := 𝔸(ULift.{u} (Fin n); Y) ↘ Y
  haveI : LocallyOfFiniteType g := inferInstance
  haveI : QuasiCompact g := inferInstance
  letI : IsLocallyNoetherian 𝔸(ULift.{u} (Fin n); Y) := LocallyOfFiniteType.isLocallyNoetherian g
  letI : CompactSpace 𝔸(ULift.{u} (Fin n); Y) := QuasiCompact.compactSpace_of_compactSpace g
  exact @AlgebraicGeometry.IsNoetherian.mk _
    (LocallyOfFiniteType.isLocallyNoetherian (simplexAffineSpace f n).inv)
    (QuasiCompact.compactSpace_of_compactSpace (simplexAffineSpace f n).inv)

private theorem heightOne_finite_in_proper_closed {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (Z : Set X) (hZ : IsClosed Z) (hZ' : Z ≠ Set.univ) :
    {x : X | x ∈ Z ∧ ringKrullDim (X.presheaf.stalk x) = 1}.Finite := by
  obtain ⟨S, hSf, hSc, hSi, hSU⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  let gen (W : S) : X := (hSi W.val W.property).genericPoint
  letI : Finite S := hSf.to_subtype
  refine (Set.finite_range gen).subset ?_
  intro x hx
  have hxZ : x ∈ ⋃₀ S := hSU ▸ hx.1
  obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hxZ
  have hg := (hSi W hW).isGenericPoint_genericPoint (hSc W hW)
  let g := gen ⟨W, hW⟩
  refine ⟨⟨W, hW⟩, ?_⟩
  have hle : x ≤ g := hg.specializes hxW
  by_cases hh : g = x
  · exact hh
  · have hlt : x < g := lt_of_le_not_ge hle (fun hgx => hh (Specializes.antisymm hle hgx).eq)
    have htop : g < (⊤ : X) := by
      refine lt_of_le_not_ge le_top (fun he' => hZ' ?_)
      have he : g = (⊤ : X) := (Specializes.antisymm he' (genericPoint_specializes g)).eq
      apply Set.eq_univ_of_univ_subset
      rw [hSU]
      have hg' : closure {g} = W := hg
      rw [he, show (⊤ : X) = genericPoint X from rfl, genericPoint_closure] at hg'
      rw [hg']
      exact Set.subset_sUnion_of_mem hW
    have h1 : Order.coheight (g) ≠ 0 := by
      exact Order.coheight_ne_zero.mpr (fun hm => (not_le_of_gt htop) (hm htop.le))
    have h2 := Order.coheight_add_one_le hlt
    have h3 : Order.coheight x = 1 :=
      WithBot.coe_inj.mp ((ringKrullDim_stalk_eq_coheight x).symm.trans hx.2)
    rw [h3] at h2
    have h4 : (1 : ℕ∞) ≤ Order.coheight (g) :=
      Order.one_le_iff_ne_zero.mpr h1
    exact ((by decide : ¬ ((1 : ℕ∞) + 1 ≤ 1)) ((add_le_add_left h4 1).trans h2)).elim

private theorem vertex_zero_face_one {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) (i : Fin 3) :
    vertex f 1 0 ≫ face f 1 i = vertex f 2 (if i = 0 then 1 else 0) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, vertex, face, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
  · simp only [Category.assoc, vertex, face, pullback.lift_snd_assoc, pullback.lift_snd]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro j
      fin_cases i <;> fin_cases j <;> simp [faceSubstitution, coordinate] <;>
        change MvPolynomial.constantCoeff (MvPolynomial.X (0 : Fin 1)) = 0 <;> simp

private theorem boundary_support_finite {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    [IsNoetherian Y] (f : Y ⟶ Spec (CommRingCat.of k)) (w : cycles f 2) :
    {a : primeDivisors f 1 | boundary f 1 w a ≠ 0}.Finite := by
  classical
  letI := simplex_integral f 1
  letI := simplex_noetherian f 1
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w w' hw hw' =>
    refine (hw.union hw').subset ?_
    intro a ha
    change (boundary f 1 (w + w')) a ≠ 0 at ha
    rw [map_add, Pi.add_apply] at ha
    by_contra hc
    have h₁ : boundary f 1 w a = 0 := not_not.mp (fun h => hc (Or.inl h))
    have h₂ : boundary f 1 w' a = 0 := not_not.mp (fun h => hc (Or.inr h))
    exact ha (by rw [h₁, h₂, add_zero])
  | single x m =>
    let Z (i : Fin 3) : Set (simplexOver f 1) :=
      (face f 1 i) ⁻¹' closure ({x.val} : Set (simplexOver f 2))
    have hZ (i : Fin 3) : IsClosed (Z i) :=
      isClosed_closure.preimage (face f 1 i).continuous
    have hZ' (i : Fin 3) : Z i ≠ Set.univ := by
      intro h
      apply x.property.2 (if i = 0 then 1 else 0)
      rintro _ ⟨y, rfl⟩
      have hh : vertex f 1 0 y ∈ Z i := h ▸ trivial
      have he := congrArg (fun g : Y ⟶ simplexOver f 2 => g y) (vertex_zero_face_one f i)
      exact he ▸ hh
    have hF (i : Fin 3) : {a : primeDivisors f 1 | a.val ∈ Z i}.Finite := by
      apply ((heightOne_finite_in_proper_closed (Z i) (hZ i) (hZ' i)).preimage
        Subtype.val_injective.injOn).subset
      exact fun a ha => ⟨ha, a.property.1⟩
    refine (Set.finite_iUnion hF).subset ?_
    intro a ha
    contrapose! ha
    have hzero (i : Fin 3) :
        intersectionMultiplicity (face f 1 i) x.val a.val = 0 := by
      apply dif_neg
      exact fun hs => ha (Set.mem_iUnion.mpr ⟨i, specializes_iff_mem_closure.mp hs⟩)
    simp only [boundary, Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply]
    simp [hzero]

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_248598
open scoped AlgebraicGeometry Polynomial nonZeroDivisors


section
variable {k A : Type u} [Field k] [Field A]

private noncomputable def fieldRatioTransport [Algebra k A]
    (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k)) (h : stdBase k A = g) :
    cycles g 1 →+ Additive Aˣ :=
  h ▸ fieldRatio (k := k) (A := A)

private theorem field_ratio_boundary_exact [Algebra k A]
    (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k)) (h : stdBase k A = g)
    (z : cycles g 1) :
    fieldRatioTransport g h z = 0 ↔ ∃ w : cycles g 2, ∀ a, boundary g 1 w a = z a := by
  subst g
  refine ⟨fieldRatio_ker z, ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨v, hv, hr⟩ := field_boundary_ratio w
  rw [show z = v from Finsupp.ext fun a => (hw a).symm.trans (hv a).symm]
  exact hr

end

section
variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
variable (f : Y ⟶ Spec (CommRingCat.of k))

private noncomputable def genericCycleRatio : oneCycles f →+ Additive Y.functionFieldˣ := by
  let g := Y.fromSpecStalk (genericPoint Y) ≫ f
  letI : Algebra k Y.functionField := (Spec.preimage g).hom.toAlgebra
  have hg : stdBase k Y.functionField = g := Spec.map_preimage g
  exact (fieldRatioTransport g hg).comp
    ((oneCycles g).subtype.comp (oneCycleFromStalk f (genericPoint Y)))

private theorem genericCycleRatio_eq_zero_iff (z : oneCycles f) :
    genericCycleRatio f z = 0 ↔
      ∃ w : cycles (Y.fromSpecStalk (genericPoint Y) ≫ f) 2, ∀ a,
        boundary (Y.fromSpecStalk (genericPoint Y) ≫ f) 1 w a =
          z.val (primeDivisorFromStalk f (genericPoint Y) 1 a) := by
  let g := Y.fromSpecStalk (genericPoint Y) ≫ f
  letI : Algebra k Y.functionField := (Spec.preimage g).hom.toAlgebra
  have hg : stdBase k Y.functionField = g := Spec.map_preimage g
  change fieldRatioTransport g hg (cycleFromStalk f (genericPoint Y) 1 z.val) = 0 ↔ _
  rw [field_ratio_boundary_exact]

  simp only [cycleFromStalk, Finsupp.comapDomain_apply]
  rfl

private theorem genericCycleRatio_boundary (z : oneCycles f) (hz : z ∈ oneBoundaries f) :
    genericCycleRatio f z = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, boundary f 1 w = (z.val : primeDivisors f 1 → ℤ) := hz
  refine (genericCycleRatio_eq_zero_iff f z).mpr ⟨cycleFromStalk f (genericPoint Y) 2 w, fun a => ?_⟩
  rw [boundary_fromStalk, hw]

private noncomputable def genericChowRatio : higherChowOne f →+ Additive Y.functionFieldˣ :=
  QuotientAddGroup.lift (oneBoundaries f) (genericCycleRatio f) (genericCycleRatio_boundary f)

end

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_248598
open scoped AlgebraicGeometry Polynomial nonZeroDivisors


section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]

private theorem simplexOneSpecIso_fst :
    (simplexOneSpecIso (k := k) (A := R)).hom ≫ Spec.map (CommRingCat.ofHom Polynomial.C) =
      pullback.fst (stdBase k R) (simplexProjection k 1) := by
  change ((simplexSpecIso (k := k) (A := R) 1).hom ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingHom)) ≫
    Spec.map (CommRingCat.ofHom Polynomial.C) = _
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingHom).comp Polynomial.C =
      (MvPolynomial.C : R →+* MvPolynomial (Fin 1) R) := by
    apply RingHom.ext
    intro r
    exact (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.commutes r
  rw [h, simplexSpecIso_fst]

private theorem affine_one_ideal_height (a : primeDivisors (stdBase k R) 1) :
    (specIdeal ((simplexOneSpecIso (k := k) (A := R)).hom a.val)).height = 1 := by
  let e := simplexOneSpecIso (k := k) (A := R)
  have hd := ringKrullDim_eq_of_ringEquiv (asIso (e.hom.stalkMap a.val)).commRingCatIsoToRingEquiv
  exact WithBot.coe_inj.mp ((specIdeal_stalk_krullDim (e.hom a.val)).symm.trans (hd.trans a.property.1))

private noncomputable def affineEdgeOver (i : Fin 3) : MvPolynomial (Fin 2) R →+* R[X] :=
  (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingHom.comp (affineFaceCoefficient R 1 i)

private theorem affineEdgeOver_C (i : Fin 3) (r : R) : affineEdgeOver i (MvPolynomial.C r) = Polynomial.C r := by
  simp [affineEdgeOver, affineFaceCoefficient]

private theorem affineEdgeOver_surjective (i : Fin 3) : Function.Surjective (affineEdgeOver (R := R) i) := by
  apply (MvPolynomial.uniqueAlgEquiv R (Fin 1)).surjective.comp
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c, by simp [affineFaceCoefficient]⟩
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', map_add _ _ _⟩
  | mul_X p j hp =>
    obtain ⟨p', rfl⟩ := hp
    fin_cases i <;> fin_cases j
    · refine ⟨p' * MvPolynomial.X 1, ?_⟩
      simp [affineFaceCoefficient, affineFaceSubstitution, affineCoordinate]
      exact Or.inl rfl
    · refine ⟨p' * MvPolynomial.X 1, ?_⟩
      simp [affineFaceCoefficient, affineFaceSubstitution, affineCoordinate]
      exact Or.inl rfl
    · refine ⟨p' * MvPolynomial.X 0, ?_⟩
      simp [affineFaceCoefficient, affineFaceSubstitution, affineCoordinate]
      exact Or.inl rfl

private theorem simplexSpecIso_affineEdgeOver (i : Fin 3) :
    face (stdBase k R) 1 i ≫ (simplexSpecIso (k := k) (A := R) 2).hom =
      (simplexOneSpecIso (k := k) (A := R)).hom ≫ Spec.map (CommRingCat.ofHom (affineEdgeOver i)) := by
  rw [simplexSpecIso_face]
  change _ = ((simplexSpecIso 1).hom ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingHom)) ≫ _
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  rw [affineEdgeOver, ← RingHom.comp_assoc]
  let e := MvPolynomial.uniqueAlgEquiv R (Fin 1)
  have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
    RingHom.ext (fun z => e.symm_apply_apply z)
  rw [h, RingHom.id_comp]

private theorem affine_edge_constant_order
    (x : simplexOver (stdBase k R) 2) (a : simplexOver (stdBase k R) 1)
    (r : R) (hx : specIdeal ((simplexSpecIso (k := k) (A := R) 2).hom x) =
      Ideal.span {MvPolynomial.C r}) (i : Fin 3) :
    let a' := (simplexOneSpecIso (k := k) (A := R)).hom a
    intersectionMultiplicity (face (stdBase k R) 1 i) x a =
      (Ring.ord ((Spec (CommRingCat.of R[X])).presheaf.stalk a')
        (specGerm a' (Polynomial.C r))).toNat := by
  dsimp only
  let g := (simplexSpecIso (k := k) (A := R) 2).hom
  rw [← intersectionMultiplicity_transport _ _ g _ (simplexSpecIso_affineEdgeOver i) x a
    g.isEmbedding.isInducing.specializes_iff]
  have he := intersection_of_principal_spec
    (R := CommRingCat.of (MvPolynomial (Fin 2) R)) (S := CommRingCat.of R[X])
    (CommRingCat.ofHom (affineEdgeOver i)) (affineEdgeOver_surjective i)
    (g x) ((simplexOneSpecIso (k := k) (A := R)).hom a) (MvPolynomial.C r) hx
  simpa only [CommRingCat.hom_ofHom, affineEdgeOver_C] using he

variable [IsLocalRing R] [IsNoetherianRing R]

private theorem affine_vertical_one_ideal (x : primeDivisors (stdBase k R) 1)
    (hmax : IsLocalRing.maximalIdeal R ≠ ⊥)
    (hx : pullback.fst (stdBase k R) (simplexProjection k 1) x.val = IsLocalRing.closedPoint R) :
    (IsLocalRing.maximalIdeal R).height = 1 ∧
    specIdeal ((simplexOneSpecIso (k := k) (A := R)).hom x.val) =
      (IsLocalRing.maximalIdeal R).map Polynomial.C := by
  let p := specIdeal ((simplexOneSpecIso (k := k) (A := R)).hom x.val)
  have hp : p.comap Polynomial.C = IsLocalRing.maximalIdeal R := by
    have he := congrArg (fun (g : simplexOver (stdBase k R) 1 ⟶ Spec (CommRingCat.of R)) =>
      specIdeal (g x.val)) (simplexOneSpecIso_fst (k := k) (R := R))
    simp only [Scheme.Hom.comp_apply, hx] at he
    exact he
  have hn : p.comap Polynomial.C ≠ ⊥ := hp.symm ▸ hmax
  have hv := vertical_prime_polynomial p (affine_one_ideal_height x) hn
  simpa only [hp] using hv

end

section
variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]

private theorem affine_constant_admissible (n : ℕ) (x : simplexOver (stdBase k R) n)
    (r : R) (hr : r ≠ 0)
    (hx : specIdeal ((simplexSpecIso (k := k) (A := R) n).hom x) = Ideal.span {MvPolynomial.C r}) :
    ∀ i : Fin (n + 1), ¬ Set.range (vertex (stdBase k R) n i) ⊆ closure ({x} : Set _) := by
  intro i
  rw [vertex_admissible_iff_generic,
    ← (simplexSpecIso (k := k) (A := R) n).hom.isEmbedding.isInducing.specializes_iff]
  apply (not_congr (PrimeSpectrum.le_iff_specializes _ _)).mp
  let η := genericPoint (Spec (CommRingCat.of R))
  have he := congrArg (fun g : Spec (CommRingCat.of R) ⟶
    Spec (CommRingCat.of (MvPolynomial (Fin n) R)) => g η) (simplexSpecIso_vertex n i (k := k) (A := R))
  rw [Scheme.Hom.comp_apply] at he
  change ¬ specIdeal ((simplexSpecIso (k := k) (A := R) n).hom x) ≤
    specIdeal ((simplexSpecIso (k := k) (A := R) n).hom (vertex (stdBase k R) n i η))
  rw [he, hx, Ideal.span_singleton_le_iff_mem]
  change ¬ affineVertexEval R n i (MvPolynomial.C r) ∈ specIdeal η
  rw [show specIdeal η = ⊥ by unfold η; rw [genericPoint_eq_bot_of_affine]; rfl, Ideal.mem_bot]
  simpa [affineVertexEval] using hr

variable [IsDiscreteValuationRing R]

private theorem affine_vertical_single_boundary (x : primeDivisors (stdBase k R) 1)
    (hx : pullback.fst (stdBase k R) (simplexProjection k 1) x.val = IsLocalRing.closedPoint R) :
    ∃ b : primeDivisors (stdBase k R) 2,
      pullback.fst (stdBase k R) (simplexProjection k 2) b.val = IsLocalRing.closedPoint R ∧
      boundary (stdBase k R) 1 (Finsupp.single b 1) = Finsupp.single x 1 := by
  classical
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm : IsLocalRing.maximalIdeal R = Ideal.span {r} := hr.maximalIdeal_eq
  have hne : IsLocalRing.maximalIdeal R ≠ ⊥ := by
    rw [hm, ne_eq, Ideal.span_singleton_eq_bot]
    exact hr.ne_zero
  have hi := (affine_vertical_one_ideal x hne hx).2
  rw [hm, Ideal.map_span, Set.image_singleton] at hi
  let I := (IsLocalRing.maximalIdeal R).map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)
  have hI : I = Ideal.span {MvPolynomial.C r} := by
    dsimp only [I]
    rw [hm, Ideal.map_span, Set.image_singleton]
  haveI : I.IsPrime := by
    apply (Ideal.Quotient.isDomain_iff_prime I).mp
    let e : MvPolynomial (Fin 2) (R ⧸ IsLocalRing.maximalIdeal R) ≃+*
        MvPolynomial (Fin 2) R ⧸ I :=
      (MvPolynomial.quotientEquivQuotientMvPolynomial (IsLocalRing.maximalIdeal R)).toRingEquiv
    exact Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  let p : Spec (CommRingCat.of (MvPolynomial (Fin 2) R)) := ⟨I, inferInstance⟩
  let e := simplexSpecIso (k := k) (A := R) 2
  let y := e.inv p
  have he : e.hom y = p :=
    congrArg (fun (g : Spec (CommRingCat.of (MvPolynomial (Fin 2) R)) ⟶ _) => g p) e.inv_hom_id
  have hp : specIdeal (e.hom y) = Ideal.span {MvPolynomial.C r} := (congrArg specIdeal he).trans hI
  have hph : (specIdeal (e.hom y)).height = 1 := by
    rw [hp, Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (by simpa using hr.ne_zero))]
    intro hu
    exact ‹I.IsPrime›.ne_top (hI.trans (Ideal.span_singleton_eq_top.mpr hu))
  have hy : ringKrullDim ((simplexOver (stdBase k R) 2).presheaf.stalk y) = 1 := by
    rw [← ringKrullDim_eq_of_ringEquiv (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv]
    rw [specIdeal_stalk_krullDim, hph]
    rfl
  let b : primeDivisors (stdBase k R) 2 := ⟨y, hy, affine_constant_admissible 2 y r hr.ne_zero hp⟩
  refine ⟨b, ?_, ?_⟩
  · apply PrimeSpectrum.ext
    have hf := congrArg (fun (g : simplexOver (stdBase k R) 2 ⟶ Spec (CommRingCat.of R)) => g y)
      (simplexSpecIso_fst (k := k) (A := R) 2)
    rw [Scheme.Hom.comp_apply] at hf
    change specIdeal (pullback.fst (stdBase k R) (simplexProjection k 2) y) = IsLocalRing.maximalIdeal R
    rw [← hf, he]
    change I.comap MvPolynomial.C = IsLocalRing.maximalIdeal R
    exact ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le
      (show (I.comap MvPolynomial.C).IsPrime from ‹I.IsPrime›.comap _).ne_top Ideal.le_comap_map).symm
  funext a
  simp only [boundary, Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply, one_mul]
  have horder (i : Fin 3) : intersectionMultiplicity (face (stdBase k R) 1 i) y a.val =
      (if x = a then 1 else 0 : ℤ) := by
    have hf := affine_edge_constant_order y a.val r hp i
    have ho := specGerm_ord_indicator_height_one _ _ (affine_one_ideal_height x)
      (affine_one_ideal_height a) (Polynomial.C r) hi
    rw [hf, ho]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact False.elim (h₂ (Subtype.ext (simplexOneSpecIso.hom.isEmbedding.injective h₁)))
    · subst a; exact False.elim (h₁ rfl)
    · rfl
  change ∑ i : Fin 3, (-1 : ℤ) ^ i.val * intersectionMultiplicity (face (stdBase k R) 1 i) y a.val = _
  rw [Fin.sum_univ_three, horder, horder, horder, Finsupp.single_apply]
  split_ifs <;> norm_num

end

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_248598
open scoped AlgebraicGeometry Polynomial nonZeroDivisors


section
variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
private theorem rational_section_locally (f : Y ⟶ Spec (CommRingCat.of k)) [Smooth f] (r : Y.functionField)
    (hr : ∀ y : Y, ringKrullDim (Y.presheaf.stalk y) = 1 →
      r ∈ Set.range (algebraMap (Y.presheaf.stalk y) Y.functionField)) (x : Y) :
    ∃ (V : Y.Opens) (_ : x ∈ V) (_ : Nonempty V) (s : Γ(Y, V)),
      Y.germToFunctionField V s = r := by
  obtain ⟨U, hU, V, hV, hxV, hUV, h⟩ := Smooth.exists_isStandardSmooth f x
  have htop : U = ⊤ := by
    apply top_unique
    intro y _
    rw [Subsingleton.elim y (f x)]
    exact hUV hxV
  subst U
  haveI : Nonempty (⊤ : (Spec (CommRingCat.of k)).Opens) := ⟨⟨f x, hUV hxV⟩⟩
  haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
  haveI := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  haveI : UniqueFactorizationMonoid Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv
      |>.symm.uniqueFactorizationMonoid inferInstance
  obtain ⟨n, g, _, hg⟩ := h.exists_etale_mvPolynomial
  letI := g.toAlgebra
  haveI := hg.toAlgebra
  haveI := functionField_isFractionRing_of_isAffineOpen Y V hV
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (Γ(Y, V)) r
  have hb0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hb' : algebraMap Γ(Y, V) Y.functionField b ≠ 0 :=
    fun h0 => hb0 ((IsFractionRing.injective Γ(Y, V) Y.functionField) (h0.trans (map_zero _).symm))
  have hba : b ∣ a := by
    apply etale_dvd_of_dvd_at_height_one (R := MvPolynomial (Fin n) Γ(Spec (CommRingCat.of k), ⊤)) hb0
    intro P hP hht
    let p : PrimeSpectrum Γ(Y, V) := ⟨P, hP⟩
    let y := hV.fromSpec p
    have hy : y ∈ V := (hV.isoSpec.inv p).2
    letI : Algebra Γ(Y, V) (Y.presheaf.stalk y) := (Y.presheaf.germ V y hy).hom.toAlgebra
    haveI : IsLocalization.AtPrime (Y.presheaf.stalk y) P := hV.isLocalization_stalk' p hy
    have hdim : ringKrullDim (Y.presheaf.stalk y) = 1 := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height P, hht]
      rfl
    obtain ⟨v, hv⟩ := hr y hdim
    let e := IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (Y.presheaf.stalk y)
    apply (map_dvd_iff e).mp
    simp only [AlgEquiv.commutes]
    refine ⟨v, ?_⟩
    apply IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
    rw [map_mul, hv]
    change algebraMap (Y.presheaf.stalk y) Y.functionField (Y.presheaf.germ V y hy a) =
      algebraMap (Y.presheaf.stalk y) Y.functionField (Y.presheaf.germ V y hy b) * r
    rw [Y.algebraMap_germ_eq_germToFunctionField hy, Y.algebraMap_germ_eq_germToFunctionField hy]
    change algebraMap Γ(Y, V) Y.functionField a = algebraMap Γ(Y, V) Y.functionField b * r
    rw [mul_comm]
    exact (div_eq_iff hb').mp hab
  obtain ⟨s, hs⟩ := hba
  refine ⟨V, hxV, inferInstance, s, ?_⟩
  change algebraMap Γ(Y, V) Y.functionField s = r
  rw [← hab, hs, map_mul, mul_comm, mul_div_cancel_right₀ _ hb']

private theorem rational_section_glue (r : Y.functionField)
    (hr : ∀ x : Y, ∃ (V : Y.Opens) (_ : x ∈ V) (_ : Nonempty V) (s : Γ(Y, V)),
      Y.germToFunctionField V s = r) :
    ∃ s : Γ(Y, ⊤), Y.presheaf.germ ⊤ (genericPoint Y) trivial s = r := by
  choose V hx hn s hs using hr
  let iV (x : Y) : V x ⟶ ⊤ := homOfLE le_top
  have hc : (⊤ : Y.Opens) ≤ ⨆ x, V x := by
    intro x _
    exact (le_iSup V x) (hx x)
  have hη (x : Y) : genericPoint Y ∈ V x :=
    ((genericPoint_spec Y).mem_open_set_iff (V x).isOpen).mpr (by simpa using hn x)
  have hs' (x : Y) : Y.presheaf.germ (V x) (genericPoint Y) (hη x) (s x) = r := hs x
  have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf V s := by
    intro x y
    have hη' : genericPoint Y ∈ V x ⊓ V y := ⟨hη x, hη y⟩
    apply germ_injective_of_isIntegral Y (genericPoint Y) hη'
    rw [Y.presheaf.germ_res_apply, Y.presheaf.germ_res_apply, hs' x, hs' y]
  obtain ⟨a, ha, _⟩ := Y.sheaf.existsUnique_gluing' V ⊤ iV hc s hcompat
  refine ⟨a, ?_⟩
  let x : Y := genericPoint Y
  have hax : Y.presheaf.map (iV x).op a = s x := ha x
  calc
    _ = Y.presheaf.germ (V x) x (hη x) (Y.presheaf.map (iV x).op a) :=
      (Y.presheaf.germ_res_apply (iV x) x (hη x) a).symm
    _ = r := by rw [hax]; exact hs' x

private theorem rational_section_of_codim_one (f : Y ⟶ Spec (CommRingCat.of k)) [Smooth f]
    (r : Y.functionField)
    (hr : ∀ y : Y, ringKrullDim (Y.presheaf.stalk y) = 1 →
      r ∈ Set.range (algebraMap (Y.presheaf.stalk y) Y.functionField)) :
    ∃ s : Γ(Y, ⊤), Y.presheaf.germ ⊤ (genericPoint Y) trivial s = r :=
  rational_section_glue r (rational_section_locally f r hr)

private noncomputable def globalUnitToFunctionField : Γ(Y, ⊤)ˣ →* Y.functionFieldˣ :=
  Units.map (Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom

private theorem globalUnitToFunctionField_injective :
    Function.Injective (globalUnitToFunctionField (Y := Y)) := by
  intro a b hab
  apply Units.ext
  apply germ_injective_of_isIntegral Y (genericPoint Y) (show genericPoint Y ∈ ⊤ from trivial)
  exact congrArg Units.val hab

private theorem unit_of_order_one_at_codim_one [IsLocallyNoetherian Y]
    (f : Y ⟶ Spec (CommRingCat.of k)) [Smooth f]
    (r : Y.functionFieldˣ)
    (hr : ∀ (y : Y) (hy : ringKrullDim (Y.presheaf.stalk y) = 1),
      letI : Ring.KrullDimLE 1 (Y.presheaf.stalk y) := Ring.krullDimLE_iff.mpr hy.le
      Ring.ordFrac (Y.presheaf.stalk y) (r : Y.functionField) = 1) :
    ∃ a : Γ(Y, ⊤)ˣ, globalUnitToFunctionField a = r := by
  have localUnit (y : Y) (hy : ringKrullDim (Y.presheaf.stalk y) = 1) :
      ∃ v : (Y.presheaf.stalk y)ˣ,
        algebraMap (Y.presheaf.stalk y) Y.functionField (v : Y.presheaf.stalk y) = r := by
    haveI := smooth_stalk_DVR f y hy
    haveI : Ring.KrullDimLE 1 (Y.presheaf.stalk y) := Ring.krullDimLE_iff.mpr hy.le
    have hm : (r : Y.functionField) ∈ MonoidHom.mker (Ring.ordFrac (Y.presheaf.stalk y)) := hr y hy
    rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hm
    obtain ⟨v, hv, he⟩ := hm
    obtain ⟨u, rfl⟩ := hv
    exact ⟨u, he⟩
  obtain ⟨s, hs⟩ := rational_section_of_codim_one f (r : Y.functionField) fun y hy => by
    obtain ⟨v, hv⟩ := localUnit y hy
    exact ⟨v, hv⟩
  obtain ⟨t, ht⟩ := rational_section_of_codim_one f (↑(r⁻¹) : Y.functionField) fun y hy => by
    obtain ⟨v, hv⟩ := localUnit y hy
    let φ := Units.map (algebraMap (Y.presheaf.stalk y) Y.functionField).toMonoidHom
    have he : φ v = r := Units.ext hv
    have he' : φ (v⁻¹) = r⁻¹ := by rw [map_inv, he]
    refine ⟨↑(v⁻¹), ?_⟩
    exact congrArg Units.val he'
  let g := (Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom
  have hst : s * t = 1 := by
    apply germ_injective_of_isIntegral Y (genericPoint Y) (show genericPoint Y ∈ ⊤ from trivial)
    change g (s * t) = g 1
    rw [map_mul, map_one, show g s = r from hs, show g t = ↑(r⁻¹) from ht]
    exact r.mul_inv
  exact ⟨⟨s, t, hst, by simpa [mul_comm] using hst⟩, Units.ext hs⟩

end

end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_248598
open scoped AlgebraicGeometry Polynomial nonZeroDivisors


section
variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
variable (f : Y ⟶ Spec (CommRingCat.of k))

private theorem primeDivisorFromStalk_base (y : Y) (n : ℕ)
    (a : primeDivisors (Y.fromSpecStalk y ≫ f) n) :
    pullback.fst f (simplexProjection k n) (primeDivisorFromStalk f y n a).val =
      Y.fromSpecStalk y (pullback.fst (Y.fromSpecStalk y ≫ f) (simplexProjection k n) a.val) := by
  have h := congrArg (fun g : simplexOver (Y.fromSpecStalk y ≫ f) n ⟶ Y => g a.val)
    (simplexBaseMap_isPullback f (Y.fromSpecStalk y) n).w
  simpa only [Scheme.Hom.comp_apply, primeDivisorFromStalk_val] using h.symm

private theorem affine_vertical_base_dim {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    (hg : stdBase k R = g) (x : primeDivisors g 1)
    (hmax : IsLocalRing.maximalIdeal R ≠ ⊥)
    (hx : pullback.fst g (simplexProjection k 1) x.val = IsLocalRing.closedPoint R) :
    ringKrullDim R = 1 := by
  subst g
  have h := (affine_vertical_one_ideal x hmax hx).1
  have he := specIdeal_stalk_krullDim (R := CommRingCat.of R) (IsLocalRing.closedPoint R)
  change ringKrullDim ((Spec (CommRingCat.of R)).presheaf.stalk (IsLocalRing.closedPoint R)) =
    ↑(IsLocalRing.maximalIdeal R).height at he
  rw [h] at he
  exact (ringKrullDim_eq_of_ringEquiv
    (stalkClosedPointIso (CommRingCat.of R)).commRingCatIsoToRingEquiv).symm.trans he

private theorem vertical_base_dim [IsLocallyNoetherian Y] (x : primeDivisors f 1)
    (h : pullback.fst f (simplexProjection k 1) x.val ≠ genericPoint Y) :
    ringKrullDim (Y.presheaf.stalk (pullback.fst f (simplexProjection k 1) x.val)) = 1 := by
  let y := pullback.fst f (simplexProjection k 1) x.val
  let g := Y.fromSpecStalk y ≫ f
  let R := Y.presheaf.stalk y
  letI : IsDomain R := inferInstanceAs (IsDomain (Y.presheaf.stalk y))
  letI : Algebra k R := (Spec.preimage g).hom.toAlgebra
  have hg : stdBase k R = g := Spec.map_preimage g
  have hmax : IsLocalRing.maximalIdeal R ≠ ⊥ := by
    intro hm
    apply h
    have he : IsLocalRing.closedPoint R = genericPoint (Spec R) := by
      apply PrimeSpectrum.ext
      rw [genericPoint_eq_bot_of_affine]
      exact hm
    exact Scheme.fromSpecStalk_closedPoint.symm.trans
      ((congrArg (Y.fromSpecStalk y) he).trans (fromSpecStalk_genericPoint y))
  obtain ⟨a, ha⟩ := (mem_range_primeDivisorFromStalk f y 1 x).mpr specializes_rfl
  have ha' : pullback.fst g (simplexProjection k 1) a.val = IsLocalRing.closedPoint R := by
    apply (Y.fromSpecStalk y).isEmbedding.injective
    rw [← primeDivisorFromStalk_base f y 1 a, ha, Scheme.fromSpecStalk_closedPoint]
  exact affine_vertical_base_dim g hg a hmax ha'

private theorem affine_vertical_single_boundary_transport {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra k R]
    (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k)) (hg : stdBase k R = g)
    (x : primeDivisors g 1)
    (hx : pullback.fst g (simplexProjection k 1) x.val = IsLocalRing.closedPoint R) :
    ∃ b : primeDivisors g 2, pullback.fst g (simplexProjection k 2) b.val = IsLocalRing.closedPoint R ∧
      boundary g 1 (Finsupp.single b 1) = Finsupp.single x 1 := by
  subst g
  exact affine_vertical_single_boundary x hx

private theorem cycleFromStalk_embDomain (y : Y) (n : ℕ) (w : cycles (Y.fromSpecStalk y ≫ f) n) :
    cycleFromStalk f y n (Finsupp.embDomain (primeDivisorFromStalk f y n) w) = w := by
  ext a
  simp only [cycleFromStalk, Finsupp.comapDomain_apply, Finsupp.embDomain_apply_self]

private theorem vertical_single_boundary [Smooth f] (x : primeDivisors f 1)
    (hx : pullback.fst f (simplexProjection k 1) x.val ≠ genericPoint Y) :
    ∃ w : cycles f 2, boundary f 1 w = Finsupp.single x 1 := by
  classical
  haveI := LocallyOfFiniteType.isLocallyNoetherian f
  let y := pullback.fst f (simplexProjection k 1) x.val
  let g := Y.fromSpecStalk y ≫ f
  let R := Y.presheaf.stalk y
  letI : IsDomain R := inferInstanceAs (IsDomain (Y.presheaf.stalk y))
  letI : Algebra k R := (Spec.preimage g).hom.toAlgebra
  have hg : stdBase k R = g := Spec.map_preimage g
  have hd := vertical_base_dim f x hx
  haveI := smooth_stalk_DVR f y hd
  obtain ⟨a, ha⟩ := (mem_range_primeDivisorFromStalk f y 1 x).mpr specializes_rfl
  have ha' : pullback.fst g (simplexProjection k 1) a.val = IsLocalRing.closedPoint R := by
    apply (Y.fromSpecStalk y).isEmbedding.injective
    rw [← primeDivisorFromStalk_base f y 1 a, ha, Scheme.fromSpecStalk_closedPoint]
  have hDR : IsDiscreteValuationRing R := smooth_stalk_DVR f y hd
  obtain ⟨d, hd₀, hv⟩ := @affine_vertical_single_boundary_transport k _ R _
    (inferInstanceAs (IsDomain (Y.presheaf.stalk y))) hDR _ g hg a ha'
  let w : cycles f 2 := Finsupp.embDomain (primeDivisorFromStalk f y 2) (Finsupp.single d 1)
  refine ⟨w, ?_⟩
  funext b
  by_cases hb : b ∈ Set.range (primeDivisorFromStalk f y 1)
  · obtain ⟨b', rfl⟩ := hb
    rw [← boundary_fromStalk, cycleFromStalk_embDomain, hv, ← ha]
    simp only [Finsupp.single_apply, (primeDivisorFromStalk f y 1).injective.eq_iff]
  · have hxb : x ≠ b := fun e => hb (e ▸ ⟨a, ha⟩)
    rw [Finsupp.single_eq_of_ne hxb.symm]
    have hnot : ¬ pullback.fst f (simplexProjection k 1) b.val ⤳ y :=
      fun h => hb ((mem_range_primeDivisorFromStalk f y 1 b).mpr h)
    have hz (i : Fin 3) :
        intersectionMultiplicity (face f 1 i) (primeDivisorFromStalk f y 2 d).val b.val = 0 := by
      apply dif_neg
      intro hs
      have hs' := hs.map (pullback.fst f (simplexProjection k 2)).continuous
      rw [primeDivisorFromStalk_base, hd₀, Scheme.fromSpecStalk_closedPoint] at hs'
      have he : face f 1 i ≫ pullback.fst f (simplexProjection k 2) =
          pullback.fst f (simplexProjection k 1) := by
        simp only [face, pullback.map, pullback.lift_fst, Category.comp_id]
      rw [← Scheme.Hom.comp_apply, he] at hs'
      let b₀ := pullback.fst f (simplexProjection k 1) b.val
      have hb₀ : b₀ ≠ genericPoint Y := by
        intro e
        have hey : b₀ ⤳ y := e.symm ▸ genericPoint_specializes y
        exact hx ((hs'.antisymm hey).eq.trans e)
      have hdc : Order.coheight y = 1 := WithBot.coe_inj.mp ((ringKrullDim_stalk_eq_coheight y).symm.trans hd)
      have hbc : Order.coheight b₀ = 1 := WithBot.coe_inj.mp
        ((ringKrullDim_stalk_eq_coheight b₀).symm.trans (vertical_base_dim f b hb₀))
      have hlt : b₀ < y := lt_of_le_not_ge (show b₀ ≤ y from hs') (show ¬ y ≤ b₀ from hnot)
      have hbad := Order.coheight_add_one_le hlt
      rw [hdc, hbc] at hbad
      exact (by decide : ¬ ((1 : ℕ∞) + 1 ≤ 1)) hbad
    dsimp only [w]
    rw [Finsupp.embDomain_single]
    simp only [boundary, Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply, hz,
      mul_zero, Finset.sum_const_zero]

private theorem genericChowRatio_injective [Smooth f] [IsNoetherian Y] :
    Function.Injective (genericChowRatio f) := by
  classical
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro q hq
  change q = 0
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
  change genericCycleRatio f z = 0 at hq
  obtain ⟨v, hv⟩ := (genericCycleRatio_eq_zero_iff f z).mp hq
  let η : Y := genericPoint Y
  let w := Finsupp.embDomain (primeDivisorFromStalk f η 2) v
  let b := Finsupp.ofSupportFinite (boundary f 1 w) (boundary_support_finite f w)
  let z' : cycles f 1 := z.val - b
  have hzero (a : primeDivisors f 1)
      (ha : pullback.fst f (simplexProjection k 1) a.val = η) : z' a = 0 := by
    obtain ⟨a', rfl⟩ := (mem_range_primeDivisorFromStalk f η 1 a).mpr (specializes_of_eq ha)
    have he := boundary_fromStalk f η 1 w a'
    rw [cycleFromStalk_embDomain, hv] at he
    change z.val (primeDivisorFromStalk f η 1 a') -
      boundary f 1 w (primeDivisorFromStalk f η 1 a') = 0
    exact sub_eq_zero.mpr he
  have hex (a : primeDivisors f 1) : ∃ v : cycles f 2, boundary f 1 v = Finsupp.single a (z' a) := by
    by_cases ha : pullback.fst f (simplexProjection k 1) a.val = η
    · exact ⟨0, by simp [hzero a ha]⟩
    · obtain ⟨w', hw'⟩ := vertical_single_boundary f a ha
      refine ⟨z' a • w', ?_⟩
      rw [map_zsmul, hw']
      funext c
      simp only [Pi.smul_apply, Finsupp.single_apply]
      split_ifs <;> simp
  let w' := ∑ a ∈ z'.support, (hex a).choose
  have hw' : boundary f 1 w' = z' := by
    change boundary f 1 (∑ a ∈ z'.support, (hex a).choose) = _
    rw [map_sum]
    simp_rw [(hex _).choose_spec]
    funext a
    simp [Finset.sum_apply, Finsupp.single_apply, Finsupp.mem_support_iff] <;> exact Eq.symm
  apply (QuotientAddGroup.eq_zero_iff z).mpr
  change ∃ t : cycles f 2, boundary f 1 t = z.val
  refine ⟨w' + w, ?_⟩
  rw [map_add, hw']
  funext a
  change (z.val a - boundary f 1 w a) + boundary f 1 w a = z.val a
  exact sub_add_cancel _ _

end

end


section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_248598
open scoped AlgebraicGeometry Polynomial nonZeroDivisors


section
variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

private theorem simplexSpecIso_change_coefficients (φ : A →ₐ[k] B) (n : ℕ)
    (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ stdBase k A = stdBase k B) :
    pullback.map (stdBase k B) (simplexProjection k n) (stdBase k A) (simplexProjection k n)
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp) ≫
      (simplexSpecIso (k := k) (A := A) n).hom = (simplexSpecIso (k := k) (A := B) n).hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map φ.toRingHom)) := by
  let e := simplexSpecIso (k := k) (A := A) n
  apply (cancel_mono e.inv).mp
  dsimp only [e]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · have hf : (simplexSpecIso (k := k) (A := A) n).inv ≫
        pullback.fst (stdBase k A) (simplexProjection k n) = Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
      rw [show pullback.fst (stdBase k A) (simplexProjection k n) = _ from (simplexSpecIso_fst n).symm,
        Iso.inv_hom_id_assoc]
    simp only [Category.assoc, hf, pullback.map, pullback.lift_fst]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have he : (MvPolynomial.map (σ := Fin n) φ.toRingHom).comp MvPolynomial.C =
        MvPolynomial.C.comp φ.toRingHom := RingHom.ext (fun r => MvPolynomial.map_C _ r)
    rw [he, CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc, simplexSpecIso_fst]
  · have hf : (simplexSpecIso (k := k) (A := A) n).inv ≫
        pullback.snd (stdBase k A) (simplexProjection k n) =
          Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k A))) := by
      rw [show pullback.snd (stdBase k A) (simplexProjection k n) = _ from (simplexSpecIso_snd n).symm,
        Iso.inv_hom_id_assoc]
    simp only [Category.assoc, hf, pullback.map, pullback.lift_snd, Category.comp_id]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have he : (MvPolynomial.map (σ := Fin n) φ.toRingHom).comp (MvPolynomial.map (algebraMap k A)) =
        MvPolynomial.map (algebraMap k B) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, MvPolynomial.map_C]
        exact congrArg MvPolynomial.C (φ.commutes c)
      · intro j
        simp
    rw [he, simplexSpecIso_snd]

end

section
variable {k R K : Type u} [Field k] [CommRing R] [IsDomain R] [Field K]
variable [Algebra k R] [Algebra R K] [Algebra k K] [IsScalarTower k R K]

private theorem simplexOneSpecIso_change_coefficients
    (h : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ stdBase k R = stdBase k K) :
    pullback.map (stdBase k K) (simplexProjection k 1) (stdBase k R) (simplexProjection k 1)
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp) ≫
      (simplexOneSpecIso (k := k) (A := R)).hom = (simplexOneSpecIso (k := k) (A := K)).hom ≫
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R K))) := by
  let φ : R →ₐ[k] K := IsScalarTower.toAlgHom k R K
  change _ ≫ ((simplexSpecIso (k := k) (A := R) 1).hom ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingHom)) =
    ((simplexSpecIso (k := k) (A := K) 1).hom ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm.toRingHom)) ≫ _
  rw [← Category.assoc]
  erw [simplexSpecIso_change_coefficients φ 1 h]
  rw [Category.assoc, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 3
  apply Polynomial.ringHom_ext
  · intro r
    simp [φ]
  · have hx (A : Type u) [CommRing A] : (MvPolynomial.uniqueAlgEquiv A (Fin 1)).symm Polynomial.X =
        MvPolynomial.X 0 := by
      apply (MvPolynomial.uniqueAlgEquiv A (Fin 1)).injective
      simp
    simp [hx, φ]

end

section
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

private theorem affine_constant_endpoint_eq
    (x : simplexOver (stdBase k R) 1) (a : simplexOver (stdBase k R) 0)
    (r : R) (hx : specIdeal ((simplexOneSpecIso (k := k) (A := R)).hom x) =
      Ideal.span {Polynomial.C r}) :
    intersectionMultiplicity (face (stdBase k R) 0 0) x a =
      intersectionMultiplicity (face (stdBase k R) 0 1) x a := by
  let b := pullback.fst (stdBase k R) (simplexProjection k 0) a
  have he (i : Fin 2) : intersectionMultiplicity (face (stdBase k R) 0 i) x a =
      (Ring.ord ((Spec (CommRingCat.of R)).presheaf.stalk b) (specGerm b r)).toNat := by
    rw [intersectionMultiplicity_affine_endpoint]
    let φ := Polynomial.evalRingHom (if i = 0 then (1 : R) else 0)
    have hv := intersection_of_principal_spec (R := CommRingCat.of R[X]) (S := CommRingCat.of R)
      (CommRingCat.ofHom φ) (fun s => ⟨Polynomial.C s, Polynomial.eval_C⟩)
      ((simplexOneSpecIso (k := k) (A := R)).hom x) b (Polynomial.C r) hx
    have hφ : φ (Polynomial.C r) = r := Polynomial.eval_C
    simpa only [CommRingCat.hom_ofHom, hφ] using hv
  rw [he 0, he 1]

variable {K : Type u} [IsLocalRing R] [IsDomain R]
  [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [NormalizedGCDMonoid R]
  [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K]

private theorem affine_horizontal_endpoint_transport
    (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k)) (hg : stdBase k R = g)
    (G : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) (hG : stdBase k K = G)
    (h : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ g = G)
    (x : primeDivisors g 1) (X : primeDivisors G 1)
    (hx : pullback.map G (simplexProjection k 1) g (simplexProjection k 1)
      (Spec.map (CommRingCat.ofHom (algebraMap R K))) (𝟙 _) (𝟙 _)
      (by simpa using h.symm) (by simp) X.val = x.val) :
    let Z := vertex g 0 0 (IsLocalRing.closedPoint R)
    let m (i : Fin 2) := intersectionMultiplicity (face g 0 i) x.val Z
    Ring.ordFrac R (K := K)
      ((Additive.toMul (fieldRatioTransport G hG (Finsupp.single X 1)) : Kˣ) : K) =
      ((Multiplicative.ofAdd (m 0 - m 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  subst g
  subst G
  let P := (field_one_equation X).choose
  have he := (field_one_equation X).choose_spec
  have hp' : specIdeal ((simplexOneSpecIso (k := k) (A := R)).hom x.val) =
      Ideal.comap (Polynomial.mapRingHom (algebraMap R K)) (Ideal.span {P}) := by
    have hn := congrArg (fun q : simplexOver (stdBase k K) 1 ⟶ Spec (CommRingCat.of R[X]) =>
      q X.val) (simplexOneSpecIso_change_coefficients h)
    simp only [Scheme.Hom.comp_apply] at hn
    rw [hx] at hn
    rw [hn, ← he.2.2.2]
    rfl
  dsimp only
  change Ring.ordFrac R (K := K) ((Additive.toMul (fieldRatio (Finsupp.single X 1)) : Kˣ) : K) = _
  rw [fieldRatio_single]
  change Ring.ordFrac R (K := K) ((fieldEndpoint X ^ (1 : ℤ) : Kˣ) : K) = _
  rw [zpow_one, fieldEndpoint_val X P he.2.2.2]
  exact affine_simplex_endpoint_order P he.2.1 he.2.2.1 x.val hp'

end

private theorem affine_vertical_endpoint_transport {k R : Type u} [Field k] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra k R]
    (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k)) (hg : stdBase k R = g)
    (x : primeDivisors g 1)
    (hx : pullback.fst g (simplexProjection k 1) x.val = IsLocalRing.closedPoint R)
    (hmax : IsLocalRing.maximalIdeal R ≠ ⊥) :
    ∀ a : simplexOver g 0,
      intersectionMultiplicity (face g 0 0) x.val a =
      intersectionMultiplicity (face g 0 1) x.val a := by
  subst g
  intro a
  obtain ⟨r, hr⟩ := IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal R)
  have hp := (affine_vertical_one_ideal x hmax hx).2
  rw [hr, Ideal.map_span, Set.image_singleton] at hp
  exact affine_constant_endpoint_eq x.val a r hp

section
variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
variable (f : Y ⟶ Spec (CommRingCat.of k))

private noncomputable def zeroDivisor (y : Y) (hy : ringKrullDim (Y.presheaf.stalk y) = 1) :
    primeDivisors f 0 := by
  let p := pullback.fst f (simplexProjection k 0)
  letI := simplexZeroFst_isIso f
  let a := vertex f 0 0 y
  have hp : p a = y := congrArg (fun m : Y ⟶ Y => m y) (simplexZeroFst_eq f)
  have hη : y ≠ genericPoint Y := by
    intro h
    have hz : ringKrullDim Y.functionField = 0 := ringKrullDim_eq_zero_of_field _
    have hy' : @ringKrullDim (Y.presheaf.stalk (genericPoint Y)) CommRing.toCommSemiring = 1 :=
      (congrArg (fun p : Y => @ringKrullDim (Y.presheaf.stalk p) CommRing.toCommSemiring) h).symm.trans hy
    exact zero_ne_one (hz.symm.trans hy')
  refine ⟨a, ?_, ?_⟩
  · have he := ringKrullDim_eq_of_ringEquiv (asIso (p.stalkMap a)).commRingCatIsoToRingEquiv
    rw [hp] at he
    exact he.symm.trans hy
  · intro i hi
    have hs : a ⤳ vertex f 0 i (genericPoint Y) :=
      specializes_iff_mem_closure.mpr (hi ⟨genericPoint Y, rfl⟩)
    have h := hs.map p.continuous
    have hi₀ : i = (0 : Fin 1) := Fin.eq_zero i
    rw [hi₀] at h
    change p a ⤳ p (vertex f 0 0 (genericPoint Y)) at h
    rw [hp, show p (vertex f 0 0 (genericPoint Y)) = genericPoint Y from
      congrArg (fun m : Y ⟶ Y => m (genericPoint Y)) (simplexZeroFst_eq f)] at h
    exact hη ((h.antisymm (genericPoint_specializes y)).eq)

private theorem zeroDivisor_base (y : Y) (hy : ringKrullDim (Y.presheaf.stalk y) = 1) :
    pullback.fst f (simplexProjection k 0) (zeroDivisor f y hy).val = y :=
  congrArg (fun m : Y ⟶ Y => m y) (simplexZeroFst_eq f)

private theorem zeroDivisor_lift (y : Y) (hy : ringKrullDim (Y.presheaf.stalk y) = 1) :
    ∃ a : primeDivisors (Y.fromSpecStalk y ≫ f) 0,
      primeDivisorFromStalk f y 0 a = zeroDivisor f y hy ∧
      a.val = vertex (Y.fromSpecStalk y ≫ f) 0 0 (IsLocalRing.closedPoint (Y.presheaf.stalk y)) := by
  obtain ⟨a, ha⟩ := (mem_range_primeDivisorFromStalk f y 0 _).mpr
    (specializes_of_eq (zeroDivisor_base f y hy))
  refine ⟨a, ha, ?_⟩
  let g := Y.fromSpecStalk y ≫ f
  letI := simplexZeroFst_isIso g
  apply (pullback.fst g (simplexProjection k 0)).isEmbedding.injective
  apply (Y.fromSpecStalk y).isEmbedding.injective
  rw [← primeDivisorFromStalk_base f y 0 a, ha, zeroDivisor_base]
  let b : Spec (Y.presheaf.stalk y) := IsLocalRing.closedPoint (Y.presheaf.stalk y)
  have hb : pullback.fst g (simplexProjection k 0) (vertex g 0 0 b) = b :=
    congrArg (fun m : Spec (Y.presheaf.stalk y) ⟶ Spec (Y.presheaf.stalk y) => m b)
      (simplexZeroFst_eq g)
  change y = Y.fromSpecStalk y (pullback.fst g (simplexProjection k 0) (vertex g 0 0 b))
  rw [hb]
  exact Scheme.fromSpecStalk_closedPoint.symm

private theorem stalk_maximalIdeal_ne_bot (y : Y) (h : y ≠ genericPoint Y) :
    IsLocalRing.maximalIdeal (Y.presheaf.stalk y) ≠ ⊥ := by
  intro hm
  apply h
  have he : IsLocalRing.closedPoint (Y.presheaf.stalk y) =
      genericPoint (Spec (Y.presheaf.stalk y)) := by
    apply PrimeSpectrum.ext
    rw [genericPoint_eq_bot_of_affine]
    exact hm
  exact Scheme.fromSpecStalk_closedPoint.symm.trans
    ((congrArg (Y.fromSpecStalk y) he).trans (fromSpecStalk_genericPoint y))

private noncomputable def genericRawRatio : cycles f 1 →+ Additive Y.functionFieldˣ := by
  let g := Y.fromSpecStalk (genericPoint Y) ≫ f
  letI : Algebra k Y.functionField := (Spec.preimage g).hom.toAlgebra
  exact (fieldRatioTransport g (Spec.map_preimage g)).comp (Finsupp.comapDomain.addMonoidHom
    (primeDivisorFromStalk f (genericPoint Y) 1).injective)

private theorem genericRawRatio_apply (z : cycles f 1) :
    let g := Y.fromSpecStalk (genericPoint Y) ≫ f
    letI : Algebra k Y.functionField := (Spec.preimage g).hom.toAlgebra
    genericRawRatio f z = fieldRatioTransport g (Spec.map_preimage g)
      (cycleFromStalk f (genericPoint Y) 1 z) := rfl

private theorem boundary_zero_single (x : primeDivisors f 1) (a : primeDivisors f 0) :
    boundary f 0 (Finsupp.single x 1) a =
      intersectionMultiplicity (face f 0 0) x.val a.val -
        intersectionMultiplicity (face f 0 1) x.val a.val := by
  let m (i : Fin 2) := intersectionMultiplicity (face f 0 i) x.val a.val
  simp only [boundary, Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply, one_mul]
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val * m i) = m 0 - m 1
  simp [Fin.sum_univ_two, sub_eq_add_neg]

set_option maxHeartbeats 800000 in
private theorem raw_boundary_single_order [Smooth f] [IsLocallyNoetherian Y]
    (y : Y) (hy : ringKrullDim (Y.presheaf.stalk y) = 1)
    (x : primeDivisors f 1) :
    let R := Y.presheaf.stalk y
    letI : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hy.le
    Ring.ordFrac R ((Additive.toMul (genericRawRatio f (Finsupp.single x 1)) :
      Y.functionFieldˣ) : Y.functionField) =
      ((Multiplicative.ofAdd (boundary f 0 (Finsupp.single x 1) (zeroDivisor f y hy)) :
        Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  classical
  let R : Type u := Y.presheaf.stalk y
  let K : Type u := Y.functionField
  let η := genericPoint Y
  let g := Y.fromSpecStalk y ≫ f
  let G := Y.fromSpecStalk η ≫ f
  letI domR : IsDomain R := inferInstanceAs (IsDomain (Y.presheaf.stalk y))
  letI dvrR : IsDiscreteValuationRing R := smooth_stalk_DVR f y hy
  letI dimR : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hy.le
  letI gcdR : NormalizedGCDMonoid R := Classical.arbitrary _
  letI algR : Algebra k R := (Spec.preimage g).hom.toAlgebra
  letI algK : Algebra k K := (Spec.preimage G).hom.toAlgebra
  have hg : stdBase k R = g := Spec.map_preimage g
  have hG : stdBase k K = G := Spec.map_preimage G
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hρ : ρ ≫ Y.fromSpecStalk y = Y.fromSpecStalk η :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y)
  have hbase : ρ ≫ g = G := (Category.assoc _ _ _).symm.trans (by rw [hρ])
  letI tower : IsScalarTower k R K := by
    apply IsScalarTower.of_algebraMap_eq'
    have h := congrArg Spec.preimage hbase
    rw [Spec.preimage_comp] at h
    change Spec.preimage g ≫ Spec.preimage ρ = Spec.preimage G at h
    dsimp only [ρ] at h
    rw [Spec.preimage_map] at h
    exact (congrArg CommRingCat.Hom.hom h).symm
  let B := pullback.map G (simplexProjection k 1) g (simplexProjection k 1) ρ
    (𝟙 _) (𝟙 _) (by simpa using hbase.symm) (by simp)
  have Bfst : B ≫ pullback.fst g (simplexProjection k 1) =
      pullback.fst G (simplexProjection k 1) ≫ ρ := by
    simp only [B, pullback.map, pullback.lift_fst]
  have Bsnd : B ≫ pullback.snd g (simplexProjection k 1) =
      pullback.snd G (simplexProjection k 1) := by
    simp only [B, pullback.map, pullback.lift_snd, Category.comp_id]
  have hB : B ≫ simplexBaseMap f (Y.fromSpecStalk y) 1 =
      simplexBaseMap f (Y.fromSpecStalk η) 1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, ← (simplexBaseMap_isPullback f (Y.fromSpecStalk y) 1).w,
        ← (simplexBaseMap_isPullback f (Y.fromSpecStalk η) 1).w]
      change B ≫ pullback.fst g (simplexProjection k 1) ≫ Y.fromSpecStalk y =
        pullback.fst G (simplexProjection k 1) ≫ Y.fromSpecStalk η
      rw [← Category.assoc, Bfst, Category.assoc, hρ]
    · simp only [simplexBaseMap, pullback.map, Category.assoc, pullback.lift_snd,
        Category.comp_id]
      exact Bsnd
  obtain ⟨a, ha, hvertex⟩ := zeroDivisor_lift f y hy
  rw [← ha, ← boundary_fromStalk, genericRawRatio_apply]
  change Ring.ordFrac R ((Additive.toMul (fieldRatioTransport G hG
    (cycleFromStalk f η 1 (Finsupp.single x 1))) : Kˣ) : K) = _
  by_cases hη : x ∈ Set.range (primeDivisorFromStalk f η 1)
  · obtain ⟨X, hX⟩ := hη
    have hxbase : pullback.fst f (simplexProjection k 1) x.val ⤳ y := by
      have h := (mem_range_primeDivisorFromStalk f η 1 x).mp ⟨X, hX⟩
      exact h.trans (genericPoint_specializes y)
    obtain ⟨xR, hxR⟩ := (mem_range_primeDivisorFromStalk f y 1 x).mpr hxbase
    have he : B X.val = xR.val := by
      letI := simplexBaseMap_isPreimmersion f (Y.fromSpecStalk y) 1
      apply (simplexBaseMap f (Y.fromSpecStalk y) 1).isEmbedding.injective
      have h := congrArg (fun m : simplexOver G 1 ⟶ simplexOver f 1 => m X.val) hB
      change (simplexBaseMap f (Y.fromSpecStalk y) 1) (B X.val) =
        (primeDivisorFromStalk f η 1 X).val at h
      rw [hX, ← hxR] at h
      exact h
    have hK : cycleFromStalk f η 1 (Finsupp.single x 1) = Finsupp.single X 1 := by
      rw [← hX, cycleFromStalk, Finsupp.comapDomain_single]
    have hR : cycleFromStalk f y 1 (Finsupp.single x 1) = Finsupp.single xR 1 := by
      rw [← hxR, cycleFromStalk, Finsupp.comapDomain_single]
    rw [hK, hR, boundary_zero_single, hvertex]
    exact @affine_horizontal_endpoint_transport k R _ _ algR K _ domR _ dimR gcdR _ algK _ tower _
      g hg G hG hbase xR X he
  · have hK : cycleFromStalk f η 1 (Finsupp.single x 1) = 0 := by
      rw [cycleFromStalk, Finsupp.comapDomain_single_of_not_mem_range hη]
    rw [hK, map_zero]
    change Ring.ordFrac R (1 : K) = _
    rw [map_one]
    by_cases hY : x ∈ Set.range (primeDivisorFromStalk f y 1)
    · obtain ⟨xR, rfl⟩ := hY
      have hne : pullback.fst g (simplexProjection k 1) xR.val ≠ genericPoint (Spec (CommRingCat.of R)) := by
        intro h
        apply hη
        apply (mem_range_primeDivisorFromStalk f η 1 _).mpr
        rw [primeDivisorFromStalk_base, h]
        exact specializes_of_eq (fromSpecStalk_genericPoint y)
      let p := pullback.fst g (simplexProjection k 1) xR.val
      have hp : specIdeal p ≠ ⊥ := by
        intro h
        apply hne
        apply PrimeSpectrum.ext
        rw [genericPoint_eq_bot_of_affine]
        exact h
      have hclosed : p = IsLocalRing.closedPoint R :=
        PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal_of_ne_bot inferInstance hp))
      have hmax : IsLocalRing.maximalIdeal R ≠ ⊥ := by
        rw [← show specIdeal p = IsLocalRing.maximalIdeal R from congrArg PrimeSpectrum.asIdeal hclosed]
        exact hp
      have he := @affine_vertical_endpoint_transport k R _ _ domR dvrR algR g hg xR hclosed hmax a.val
      change intersectionMultiplicity (face (Y.fromSpecStalk y ≫ f) 0 0) xR.val a.val =
        intersectionMultiplicity (face (Y.fromSpecStalk y ≫ f) 0 1) xR.val a.val at he
      rw [cycleFromStalk, Finsupp.comapDomain_single, boundary_zero_single, he, sub_self]
      rfl
    · rw [cycleFromStalk, Finsupp.comapDomain_single_of_not_mem_range hY, map_zero]
      rfl

private theorem raw_boundary_order [Smooth f] [IsLocallyNoetherian Y]
    (y : Y) (hy : ringKrullDim (Y.presheaf.stalk y) = 1) (z : cycles f 1) :
    let R := Y.presheaf.stalk y
    letI : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hy.le
    Ring.ordFrac R ((Additive.toMul (genericRawRatio f z) : Y.functionFieldˣ) : Y.functionField) =
      ((Multiplicative.ofAdd (boundary f 0 z (zeroDivisor f y hy)) :
        Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  classical
  let R := Y.presheaf.stalk y
  let K := Y.functionField
  letI : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hy.le
  let L : cycles f 1 →+ Additive Kˣ := genericRawRatio f
  let d (z : cycles f 1) := boundary f 0 z (zeroDivisor f y hy)
  change Ring.ordFrac R ((Additive.toMul (L z) : Kˣ) : K) = WithZero.coe (Multiplicative.ofAdd (d z))
  induction z using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    change Ring.ordFrac R (1 : K) = 1
    exact map_one _
  | add v w hv hw =>
    rw [map_add]
    change Ring.ordFrac R (((Additive.toMul (L v) : Kˣ) : K) * ((Additive.toMul (L w) : Kˣ) : K)) = _
    rw [map_mul, hv, hw, ← WithZero.coe_mul]
    change _ = WithZero.coe (Multiplicative.ofAdd (d (v + w)))
    simp [d, map_add, Pi.add_apply]
  | single x m =>
    have he : Finsupp.single x m = m • Finsupp.single x (1 : ℤ) := by
      ext w
      by_cases h : x = w <;> simp [Finsupp.single_apply, h, zsmul_eq_mul]
    rw [he, map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val]
    change Ring.ordFrac R (((Additive.toMul (L (Finsupp.single x 1)) : Kˣ) : K) ^ m) = _
    rw [map_zpow₀, raw_boundary_single_order f y hy, ← WithZero.coe_zpow]
    change _ = WithZero.coe (Multiplicative.ofAdd (d (m • Finsupp.single x 1)))
    rw [← ofAdd_zsmul]
    congr 2
    exact (congrFun (map_zsmul (boundary f 0) m (Finsupp.single x 1)) (zeroDivisor f y hy)).symm

end

section
variable {k : Type u} [Field k] {Y : Scheme.{u}}

private noncomputable def unitSection (f : Y ⟶ Spec (CommRingCat.of k)) (a : Γ(Y, ⊤)ˣ) :
    Γ(simplexOver f 1, ⊤) :=
  1 + ((pullback.fst f (simplexProjection k 1)).appTop (a : Γ(Y, ⊤)) - 1) *
    simplexParameter f

private theorem unitSection_pullback (f : Y ⟶ Spec (CommRingCat.of k))
    {Z : Scheme.{u}} (e : Z ⟶ Y) (a : Γ(Y, ⊤)ˣ) :
    (simplexBaseMap f e 1).appTop (unitSection f a) =
      unitSection (e ≫ f) (Units.map e.appTop.hom a) := by
  have hfst := (simplexBaseMap_isPullback f e 1).w
  have hsnd : simplexBaseMap f e 1 ≫ pullback.snd f (simplexProjection k 1) =
      pullback.snd (e ≫ f) (simplexProjection k 1) := by
    simp only [simplexBaseMap, pullback.map, pullback.lift_snd, Category.comp_id]
  have hc : (simplexBaseMap f e 1).appTop
      ((pullback.fst f (simplexProjection k 1)).appTop (a : Γ(Y, ⊤))) =
      (pullback.fst (e ≫ f) (simplexProjection k 1)).appTop (e.appTop (a : Γ(Y, ⊤))) := by
    change ((pullback.fst f (simplexProjection k 1)).appTop ≫
      (simplexBaseMap f e 1).appTop) (a : Γ(Y, ⊤)) =
      (e.appTop ≫ (pullback.fst (e ≫ f) (simplexProjection k 1)).appTop) (a : Γ(Y, ⊤))
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← hfst]
  have ht : (simplexBaseMap f e 1).appTop (simplexParameter f) = simplexParameter (e ≫ f) := by
    unfold simplexParameter
    change ((pullback.snd f (simplexProjection k 1)).appTop ≫ (simplexBaseMap f e 1).appTop) _ = _
    rw [← Scheme.Hom.comp_appTop, hsnd]
  change _ = 1 + ((pullback.fst (e ≫ f) (simplexProjection k 1)).appTop
    (e.appTop (a : Γ(Y, ⊤))) - 1) * simplexParameter (e ≫ f)
  simp only [unitSection, map_add, map_one, map_sub, map_mul, hc, ht]

private theorem ord_germ_pullback {X Z : Scheme.{u}} (e : Z ⟶ X) (x : Z)
    [IsIso (e.stalkMap x)] (s : Γ(X, ⊤)) :
    Ring.ord (X.presheaf.stalk (e x)) (X.presheaf.germ ⊤ (e x) trivial s) =
      Ring.ord (Z.presheaf.stalk x) (Z.presheaf.germ ⊤ x trivial (e.appTop s)) := by
  let φ := (e.stalkMap x).hom
  have h := quotient_length_principal φ (ConcreteCategory.bijective_of_isIso (e.stalkMap x)).2
    (X.presheaf.germ ⊤ (e x) trivial s)
  have hk := (RingHom.ker_eq_bot_iff_eq_zero φ).mpr fun r hr =>
    (ConcreteCategory.bijective_of_isIso (e.stalkMap x)).1
      (show φ r = φ 0 from hr.trans (map_zero φ).symm)
  rw [hk, sup_bot_eq] at h
  have hg := congrArg (fun m : Γ(X, ⊤) ⟶ Z.presheaf.stalk x => m s)
    (e.germ_stalkMap ⊤ x trivial)
  change φ (X.presheaf.germ ⊤ (e x) trivial s) = _ at hg
  rw [hg] at h
  exact h

end

section
variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [coeffAlg : Algebra k R]

private theorem affine_unitSection (a : Γ(Spec (CommRingCat.of R), ⊤)ˣ) :
    unitSection (stdBase k R) a =
      (simplexOneSpecIso (k := k) (A := R)).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv
          (1 + Polynomial.C ((Scheme.ΓSpecIso (CommRingCat.of R)).hom (a : Γ(Spec (CommRingCat.of R), ⊤)) - 1) *
            Polynomial.X)) := by
  let e := simplexOneSpecIso (k := k) (A := R)
  let φ := ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingHom).comp
    (MvPolynomial.map (algebraMap k R))
  have hsnd : e.hom ≫ Spec.map (CommRingCat.ofHom φ) =
      pullback.snd (stdBase k R) (simplexProjection k 1) := by
    change ((simplexSpecIso (k := k) (A := R) 1).hom ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom φ) = _
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [show (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toRingHom.comp φ =
        MvPolynomial.map (algebraMap k R) from RingHom.ext (fun p => by
      change (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm
        (MvPolynomial.uniqueAlgEquiv R (Fin 1) (MvPolynomial.map (algebraMap k R) p)) = _
      exact (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm_apply_apply _)]
    exact simplexSpecIso_snd 1
  have hparam : simplexParameter (stdBase k R) = e.hom.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv Polynomial.X) := by
    unfold simplexParameter
    rw [← hsnd, Scheme.Hom.comp_appTop]
    change e.hom.appTop (((Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop)
      (MvPolynomial.X (0 : Fin 1))) = _
    rw [← Scheme.ΓSpecIso_inv_naturality]
    change e.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv
      (φ (MvPolynomial.X (0 : Fin 1)))) = _
    simp [φ]
  have hcoeff : (pullback.fst (stdBase k R) (simplexProjection k 1)).appTop
      (a : Γ(Spec (CommRingCat.of R), ⊤)) =
      e.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv
        (Polynomial.C ((Scheme.ΓSpecIso (CommRingCat.of R)).hom (a : Γ(Spec (CommRingCat.of R), ⊤))))) := by
    rw [← simplexOneSpecIso_fst, Scheme.Hom.comp_appTop]
    change e.hom.appTop ((Spec.map (CommRingCat.ofHom Polynomial.C)).appTop
      (a : Γ(Spec (CommRingCat.of R), ⊤))) = _
    congr 1
    let C₀ := CommRingCat.ofHom (Polynomial.C : R →+* R[X])
    let a₀ := (Scheme.ΓSpecIso (CommRingCat.of R)).hom (a : Γ(Spec (CommRingCat.of R), ⊤))
    have h := congrArg (fun m : CommRingCat.of R ⟶ Γ(Spec (CommRingCat.of R[X]), ⊤) => m a₀)
      (Scheme.ΓSpecIso_inv_naturality C₀)
    change _ = (Spec.map C₀).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a₀) at h
    have ha₀ : (Scheme.ΓSpecIso (CommRingCat.of R)).inv a₀ = (a : Γ(Spec (CommRingCat.of R), ⊤)) :=
      congrArg (fun m : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ(Spec (CommRingCat.of R), ⊤) => m (a : Γ(Spec (CommRingCat.of R), ⊤)))
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id
    rw [ha₀] at h
    exact h.symm
  simp only [unitSection, hparam, hcoeff, map_add, map_one, map_sub, map_mul, e]

private noncomputable def affineOneIso (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    (h : stdBase k R = g) : simplexOver g 1 ≅ Spec (CommRingCat.of R[X]) :=
  h ▸ (simplexOneSpecIso (k := k) (A := R))

private theorem affine_unitSection_transport (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    (h : stdBase k R = g) (a : Γ(Spec (CommRingCat.of R), ⊤)ˣ) :
    unitSection g a = (affineOneIso g h).hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv
      (1 + Polynomial.C ((Scheme.ΓSpecIso (CommRingCat.of R)).hom (a : Γ(Spec (CommRingCat.of R), ⊤)) - 1) *
        Polynomial.X)) := by
  subst g
  exact affine_unitSection a

set_option maxHeartbeats 800000 in
private theorem stalk_unitDivisorCoefficient {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] (a : Γ(Y, ⊤)ˣ) (y : Y) :
    let R : Type u := Y.presheaf.stalk y
    let g := Y.fromSpecStalk y ≫ f
    let e := affineOneIso (R := R) (coeffAlg := (Spec.preimage g).hom.toAlgebra) g (Spec.map_preimage g)
    ∀ x : primeDivisors g 1,
      let t := e.hom x.val
      let P : R[X] := 1 + Polynomial.C (Y.presheaf.germ ⊤ y trivial (a : Γ(Y, ⊤)) - 1) * Polynomial.X
      unitDivisorCoefficient f a (primeDivisorFromStalk f y 1 x) =
        (Ring.ord ((Spec (CommRingCat.of R[X])).presheaf.stalk t) (specGerm t P)).toNat := by
  intro R g e x t
  let P : R[X] := 1 + Polynomial.C (Y.presheaf.germ ⊤ y trivial (a : Γ(Y, ⊤)) - 1) * Polynomial.X
  change unitDivisorCoefficient f a (primeDivisorFromStalk f y 1 x) =
    (Ring.ord ((Spec (CommRingCat.of R[X])).presheaf.stalk t) (specGerm t P)).toNat
  letI domR : IsDomain R := inferInstanceAs (IsDomain (Y.presheaf.stalk y))
  letI algR : Algebra k R := (Spec.preimage g).hom.toAlgebra
  have h : stdBase k R = g := Spec.map_preimage g
  letI := fromSpecStalk_flat y
  letI := simplexBaseMap_stalkMap_isIso f (Y.fromSpecStalk y) 1 x.val
  have hpull := ord_germ_pullback (simplexBaseMap f (Y.fromSpecStalk y) 1) x.val (unitSection f a)
  rw [unitSection_pullback] at hpull
  have hsection : unitSection g (Units.map (Y.fromSpecStalk y).appTop.hom a) =
      e.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv P) := by
    let b : Γ(Spec (CommRingCat.of R), ⊤)ˣ := Units.map (Y.fromSpecStalk y).appTop.hom a
    have heq := @affine_unitSection_transport k R _ _ domR algR g h b
    change unitSection g b = _
    have hvalue : (Scheme.ΓSpecIso (CommRingCat.of R)).hom
        ((Y.fromSpecStalk y).appTop (a : Γ(Y, ⊤))) =
        Y.presheaf.germ ⊤ y trivial (a : Γ(Y, ⊤)) := by
      let m := Y.presheaf.germ ⊤ y trivial
      let s : Γ(Y, ⊤) := a
      let E := Scheme.ΓSpecIso (Y.presheaf.stalk y)
      change E.hom ((Y.fromSpecStalk y).appTop s) = m s
      rw [Scheme.fromSpecStalk_appTop]
      simp only [show (homOfLE _ : (⊤ : (Spec (Y.presheaf.stalk y)).Opens) ⟶ ⊤).op = 𝟙 _ from
        Subsingleton.elim _ _, Functor.map_id, Category.comp_id]
      exact congrArg (fun v : Y.presheaf.stalk y ⟶ Y.presheaf.stalk y => v (m s)) E.inv_hom_id
    exact heq.trans (congrArg (fun r : R => e.hom.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv (1 + Polynomial.C (r - 1) * Polynomial.X))) hvalue)
  rw [hsection] at hpull
  letI : IsIso e.hom := e.isIso_hom
  have ht := ord_germ_pullback e.hom x.val ((Scheme.ΓSpecIso (CommRingCat.of R[X])).inv P)
  have ht' := congrArg (fun m : CommRingCat.of R[X] ⟶ (Spec (CommRingCat.of R[X])).presheaf.stalk t =>
    m P) (specGerm_eq t)
  change specGerm t P = _ at ht'
  exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ))
    (hpull.trans (ht.symm.trans (congrArg (Ring.ord _) ht'.symm)))

end

section
variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]

private theorem affine_vertical_unit_order [IsLocalRing R] [IsNoetherianRing R]
    (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k)) (h : stdBase k R = g)
    (x : primeDivisors g 1)
    (hx : pullback.fst g (simplexProjection k 1) x.val = IsLocalRing.closedPoint R)
    (hmax : IsLocalRing.maximalIdeal R ≠ ⊥) (r : R) :
    let t := (affineOneIso (R := R) g h).hom x.val
    Ring.ord ((Spec (CommRingCat.of R[X])).presheaf.stalk t)
      (specGerm t (1 + Polynomial.C (r - 1) * Polynomial.X)) = 0 := by
  subst g
  let t := (simplexOneSpecIso (k := k) (A := R)).hom x.val
  let P : R[X] := 1 + Polynomial.C (r - 1) * Polynomial.X
  change Ring.ord ((Spec (CommRingCat.of R[X])).presheaf.stalk t) (specGerm t P) = 0
  apply Ring.ord_of_isUnit
  by_contra hh
  have hm : P ∈ specIdeal t := by
    rw [← specGerm_under t]
    exact (IsLocalRing.mem_maximalIdeal _).mpr hh
  have hle : specIdeal t ≤ (IsLocalRing.maximalIdeal R).comap (Polynomial.evalRingHom 0) := by
    rw [(affine_vertical_one_ideal x hmax hx).2, Ideal.map_le_iff_le_comap]
    intro z hz
    change (Polynomial.C z).eval 0 ∈ IsLocalRing.maximalIdeal R
    rwa [Polynomial.eval_C]
  have hh' := hle hm
  change P.eval 0 ∈ IsLocalRing.maximalIdeal R at hh'
  exact (IsLocalRing.maximalIdeal R).ne_top_iff_one.mp
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top (by simpa [P] using hh')

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private noncomputable def fieldLinearCycleTransport
    (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) (h : stdBase k K = g) (a : Kˣ) :
    cycles g 1 := h ▸ fieldLinearCycle (k := k) a

private theorem fieldLinearCycleTransport_ratio
    (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) (h : stdBase k K = g) (a : Kˣ) :
    fieldRatioTransport g h (fieldLinearCycleTransport g h a) = Additive.ofMul a := by
  subst g
  change fieldRatio (k := k) (fieldLinearCycle a) = _
  apply congrArg Additive.ofMul (show Additive.toMul (fieldRatio (k := k) (fieldLinearCycle a)) = a from ?_)
  apply Units.ext
  have he := fieldPolynomialCycle_ratio (k := k) (linearUnitPolynomial a)
    (by rw [linearUnitPolynomial_zero]; exact one_ne_zero)
    (by rw [linearUnitPolynomial_one]; exact a.ne_zero)
    (fieldLinearCycle a) (fun x => fieldDivisor_apply _ _ _ x)
  rw [linearUnitPolynomial_zero, linearUnitPolynomial_one, div_one] at he
  exact he

private theorem fieldLinearCycleTransport_coeff
    (g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) (h : stdBase k K = g)
    (a : Kˣ) (x : primeDivisors g 1) :
    let t := (affineOneIso (R := K) g h).hom x.val
    fieldLinearCycleTransport g h a x =
      (Ring.ord ((Spec (CommRingCat.of K[X])).presheaf.stalk t)
        (specGerm t (1 + Polynomial.C ((a : K) - 1) * Polynomial.X))).toNat := by
  subst g
  exact fieldDivisor_apply (linearUnitPolynomial a)
    (by rw [linearUnitPolynomial_zero]; exact one_ne_zero)
    (by rw [linearUnitPolynomial_one]; exact a.ne_zero) x

end

section
variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
variable (f : Y ⟶ Spec (CommRingCat.of k))

private theorem zeroDivisor_surjective (x : primeDivisors f 0) :
    ∃ (y : Y) (hy : ringKrullDim (Y.presheaf.stalk y) = 1), zeroDivisor f y hy = x := by
  let p := pullback.fst f (simplexProjection k 0)
  let y := p x.val
  letI := simplexZeroFst_isIso f
  have h := ringKrullDim_eq_of_ringEquiv (asIso (p.stalkMap x.val)).commRingCatIsoToRingEquiv
  have hy : ringKrullDim (Y.presheaf.stalk y) = 1 := h.trans x.property.1
  refine ⟨y, hy, Subtype.ext (p.isEmbedding.injective ?_)⟩
  exact zeroDivisor_base f y hy

private theorem globalUnit_order [IsLocallyNoetherian Y]
    (a : Γ(Y, ⊤)ˣ) (y : Y) (hy : ringKrullDim (Y.presheaf.stalk y) = 1) :
    letI : Ring.KrullDimLE 1 (Y.presheaf.stalk y) := Ring.krullDimLE_iff.mpr hy.le
    Ring.ordFrac (Y.presheaf.stalk y) (globalUnitToFunctionField a : Y.functionField) = 1 := by
  let R := Y.presheaf.stalk y
  letI : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hy.le
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨y, trivial⟩⟩
  let b : Rˣ := Units.map (Y.presheaf.germ ⊤ y trivial).hom a
  have h : (globalUnitToFunctionField a : Y.functionField) =
      algebraMap R Y.functionField (b : R) :=
    (Y.algebraMap_germ_eq_germToFunctionField (show y ∈ ⊤ from trivial) (a : Γ(Y, ⊤))).symm
  change Ring.ordFrac R (globalUnitToFunctionField a : Y.functionField) = 1
  rw [h, Ring.ordFrac_eq_ord R b.ne_zero]
  have hz := Ring.ordMonoidWithZeroHom_eq_coe R (mem_nonZeroDivisors_of_ne_zero b.ne_zero)
    (show Ring.ord R (b : R) = ↑(0 : ℕ) from Ring.ord_of_isUnit b.isUnit)
  exact hz

set_option maxHeartbeats 1000000 in
private theorem globalUnit_cycle [Smooth f] [IsLocallyNoetherian Y] (a : Γ(Y, ⊤)ˣ) :
    ∃ z : oneCycles f, (∀ x, z.val x = unitDivisorCoefficient f a x) ∧
      genericCycleRatio f z = Additive.ofMul (globalUnitToFunctionField a) := by
  classical
  let η := genericPoint Y
  let K : Type u := Y.functionField
  let G := Y.fromSpecStalk η ≫ f
  letI : Algebra k K := (Spec.preimage G).hom.toAlgebra
  have hG : stdBase k K = G := Spec.map_preimage G
  let v := fieldLinearCycleTransport (k := k) (K := K) G hG (globalUnitToFunctionField a)
  let z : cycles f 1 := Finsupp.embDomain (primeDivisorFromStalk f η 1) v
  have hratio : genericRawRatio f z = Additive.ofMul (globalUnitToFunctionField a) := by
    rw [genericRawRatio_apply]
    change fieldRatioTransport G hG (cycleFromStalk f η 1 z) = _
    rw [show cycleFromStalk f η 1 z = v from cycleFromStalk_embDomain f η 1 v]
    exact fieldLinearCycleTransport_ratio G hG _
  have hzero : z ∈ oneCycles f := by
    change boundary f 0 z = 0
    funext x
    obtain ⟨y, hy, rfl⟩ := zeroDivisor_surjective f x
    letI : Ring.KrullDimLE 1 (Y.presheaf.stalk y) := Ring.krullDimLE_iff.mpr hy.le
    have ho := raw_boundary_order f y hy z
    dsimp only at ho
    rw [hratio] at ho
    change Ring.ordFrac (Y.presheaf.stalk y) (globalUnitToFunctionField a : K) = _ at ho
    rw [globalUnit_order a y hy] at ho
    exact (congrArg Multiplicative.toAdd (WithZero.coe_injective ho.symm))
  refine ⟨⟨z, hzero⟩, ?_, hratio⟩
  intro x
  change z x = _
  by_cases hx : x ∈ Set.range (primeDivisorFromStalk f η 1)
  · obtain ⟨X, rfl⟩ := hx
    rw [show z (primeDivisorFromStalk f η 1 X) = v X from Finsupp.embDomain_apply_self _ _ _]
    rw [fieldLinearCycleTransport_coeff]
    exact (stalk_unitDivisorCoefficient f a η X).symm
  · rw [show z x = 0 from Finsupp.embDomain_of_notMem_range _ _ _ hx]
    let y := pullback.fst f (simplexProjection k 1) x.val
    let R : Type u := Y.presheaf.stalk y
    let g := Y.fromSpecStalk y ≫ f
    letI domR : IsDomain R := inferInstanceAs (IsDomain (Y.presheaf.stalk y))
    letI noethR : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (Y.presheaf.stalk y))
    letI algR : Algebra k R := (Spec.preimage g).hom.toAlgebra
    have hg : stdBase k R = g := Spec.map_preimage g
    have hne : y ≠ η := fun he => hx
      ((mem_range_primeDivisorFromStalk f η 1 x).mpr (specializes_of_eq he))
    obtain ⟨xR, hxR⟩ := (mem_range_primeDivisorFromStalk f y 1 x).mpr specializes_rfl
    have hclosed : pullback.fst g (simplexProjection k 1) xR.val = IsLocalRing.closedPoint R := by
      apply (Y.fromSpecStalk y).isEmbedding.injective
      rw [← primeDivisorFromStalk_base f y 1 xR, hxR, Scheme.fromSpecStalk_closedPoint]
    rw [← hxR, stalk_unitDivisorCoefficient]
    have ho := @affine_vertical_unit_order k R _ _ domR algR _ noethR g hg xR hclosed
      (stalk_maximalIdeal_ne_bot y hne) (Y.presheaf.germ ⊤ y trivial (a : Γ(Y, ⊤)))
    exact (congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) ho).symm

private theorem chowRatio_global [Smooth f] [IsLocallyNoetherian Y] (q : higherChowOne f) :
    ∃ a : Γ(Y, ⊤)ˣ, globalUnitToFunctionField a = Additive.toMul (genericChowRatio f q) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
  change ∃ a : Γ(Y, ⊤)ˣ, globalUnitToFunctionField a = Additive.toMul (genericCycleRatio f z)
  apply unit_of_order_one_at_codim_one f
  intro y hy
  have h := raw_boundary_order f y hy z.val
  have hz : boundary f 0 z.val = 0 := z.property
  rw [hz] at h
  exact h

end

theorem OMA.solution : type_of% @OMA.S_mo_248598.main := by
  intro k _ Y _ f _ _ _
  letI := smooth_isIntegral f
  letI := LocallyOfFiniteType.isLocallyNoetherian f
  letI := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian Y := ⟨⟩
  choose z hz hr using globalUnit_cycle f
  let G : Multiplicative (higherChowOne f) →* Y.functionFieldˣ :=
    AddMonoidHom.toMultiplicativeLeft (genericChowRatio f)
  have hG : Function.Injective G := genericChowRatio_injective f
  let E₀ (a : Γ(Y, ⊤)ˣ) : Multiplicative (higherChowOne f) :=
    Multiplicative.ofAdd (QuotientAddGroup.mk' (oneBoundaries f) (z a))
  have hE (a : Γ(Y, ⊤)ˣ) : G (E₀ a) = globalUnitToFunctionField a := hr a
  let E : Γ(Y, ⊤)ˣ →* Multiplicative (higherChowOne f) :=
    { toFun := E₀
      map_one' := hG ((hE 1).trans ((map_one _).trans (map_one G).symm))
      map_mul' := fun a b => hG ((hE (a * b)).trans ((map_mul _ a b).trans
        ((congrArg₂ (· * ·) (hE a) (hE b)).symm.trans (map_mul G (E₀ a) (E₀ b)).symm))) }
  have hbij : Function.Bijective E := by
    constructor
    · intro a b h
      apply globalUnitToFunctionField_injective
      exact (hE a).symm.trans ((congrArg G h).trans (hE b))
    · intro q
      obtain ⟨a, ha⟩ := chowRatio_global f q.toAdd
      exact ⟨a, hG ((hE a).trans ha)⟩
  exact ⟨MulEquiv.ofBijective E hbij, fun a => ⟨z a, hz a, rfl⟩⟩

end
