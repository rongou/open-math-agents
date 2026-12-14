import OMAStatements.S_mo_466015
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.FieldTheory.Galois.Infinite

/- Crux (finite covers of the cubic family).
For every field K of characteristic two and every a : ℕ → K such that,
for all i j : ℕ with i ≠ j and every s : K, s⁴ + s ≠ (a i)² - (a j)²,
for every n : ℕ, every reps : Fin n → CommGrp (Over (Spec (.of K))),
and every index : ℕ → Fin n, it is impossible that for every i : ℕ
there is a group object isomorphism cubicCommGrp (a i) ≅ reps (index i).
The group object cubicCommGrp b has underlying cubic
Y²Z + YZ² = X³ + bXZ² and unit [0:1:0].
-/

namespace OMA.Mo466015

open AlgebraicGeometry CategoryTheory OMA.S_mo_466015
open Multiplicative WithZero
open scoped Classical DirectSum

universe u v

noncomputable section

private def equation {R : Type u} [CommRing R] (a : R) : WeierstrassCurve R :=
  ⟨0, 0, 1, a, 0⟩


private def quotientGrading {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (G : ℕ → Submodule R A) (I : Ideal A) (n : ℕ) : Submodule R (A ⧸ I) :=
  (G n).map (Ideal.Quotient.mkₐ R I).toLinearMap

private instance quotientGradingMonoid {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (G : ℕ → Submodule R A) [GradedAlgebra G] (I : Ideal A) :
    SetLike.GradedMonoid (quotientGrading G I) where
  one_mem := ⟨1, SetLike.one_mem_graded G, map_one (Ideal.Quotient.mkₐ R I)⟩
  mul_mem {i j a b} := by
    rintro ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩
    exact ⟨a' * b', SetLike.mul_mem_graded ha' hb',
      map_mul (Ideal.Quotient.mkₐ R I) _ _⟩

private noncomputable def quotientGradedAlgebra
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (G : ℕ → Submodule R A) [GradedAlgebra G] (I : Ideal A)
    (hI : I.IsHomogeneous G) : GradedAlgebra (quotientGrading G I) := by
  let q := (Ideal.Quotient.mkₐ R I).toLinearMap
  let f (n : ℕ) : G n →ₗ[R] quotientGrading G I n :=
    (q.comp (G n).subtype).codRestrict _ (fun z => Submodule.mem_map_of_mem z.2)
  let d := DirectSum.decomposeLinearEquiv G
  let g := (DirectSum.lmap f).comp d.toLinearMap
  let c := DirectSum.coeLinearMap (quotientGrading G I)
  have hf (n : ℕ) : Function.Surjective (f n) := by
    rintro ⟨x, ⟨y, hy, rfl⟩⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hg : Function.Surjective g :=
    ((DirectSum.lmap_surjective f).mpr hf).comp d.surjective
  have hcomp : c.comp g = q := by
    apply DirectSum.decompose_lhom_ext G
    intro i
    ext x
    change c (DirectSum.lmap f (DirectSum.decomposeLinearEquiv G x)) = q x
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lmap_lof]
    change c (DirectSum.of _ i (f i x)) = q x
    exact DirectSum.coeLinearMap_of _ _ _
  have h : DirectSum.IsInternal (quotientGrading G I) := by
    change Function.Bijective c
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := hg x
      obtain ⟨b, rfl⟩ := hg y
      have hq : q a = q b := by
        rw [← hcomp]
        exact hxy
      have hab : a - b ∈ I := Ideal.Quotient.eq.mp hq
      ext n
      change Ideal.Quotient.mk I (DirectSum.decompose G a n : A) =
        Ideal.Quotient.mk I (DirectSum.decompose G b n : A)
      apply Ideal.Quotient.eq.mpr
      have hm := hI n hab
      change ((d (a - b)) n : A) ∈ I at hm
      rwa [map_sub, DFinsupp.sub_apply, Submodule.coe_sub] at hm
    · intro x
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨g a, (DFunLike.congr_fun hcomp a).trans ha⟩
  exact h.gradedAlgebra

open MvPolynomial in
private def cubic {R : Type u} [CommRing R] (a : R) : MvPolynomial (Fin 3) R :=
  X 1 ^ 2 * X 2 + X 1 * X 2 ^ 2 - X 0 ^ 3 - C a * (X 0 * X 2 ^ 2)

private theorem cubic_homogeneous {R : Type u} [CommRing R] (a : R) :
    (cubic a).IsHomogeneous 3 := by
  have hX (i : Fin 3) : (MvPolynomial.X (R := R) i).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X _ _
  exact ((((hX 1).pow 2).mul (hX 2)).add ((hX 1).mul ((hX 2).pow 2))).sub
    ((hX 0).pow 3) |>.sub (((hX 0).mul ((hX 2).pow 2)).C_mul a)

private abbrev cubicIdeal {R : Type u} [CommRing R] (a : R) :
    Ideal (MvPolynomial (Fin 3) R) := Ideal.span {cubic a}

private abbrev cubicRing {R : Type u} [CommRing R] (a : R) :=
  MvPolynomial (Fin 3) R ⧸ cubicIdeal a

private def cubicGrading {R : Type u} [CommRing R] (a : R) :
    ℕ → Submodule R (cubicRing a) :=
  quotientGrading (MvPolynomial.homogeneousSubmodule (Fin 3) R) (cubicIdeal a)

private instance cubicGradedAlgebra {R : Type u} [CommRing R] (a : R) :
    GradedAlgebra (cubicGrading a) := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 3) R) :=
    MvPolynomial.gradedAlgebra
  apply quotientGradedAlgebra
  refine Ideal.homogeneous_span _ _ ?_
  intro p hp
  rw [Set.mem_singleton_iff] at hp
  exact ⟨3, hp.symm ▸ cubic_homogeneous a⟩

private def cubicOrigin {R : Type u} [CommRing R] (a : R) : cubicRing a →+* R :=
  Ideal.Quotient.lift _ (MvPolynomial.eval fun _ => 0) (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [cubic])

private def cubicConstants {R : Type u} [CommRing R] (a : R) :
    R →+* cubicGrading a 0 := algebraMap R (cubicGrading a 0)

private def cubicConstantsEquiv {R : Type u} [CommRing R] (a : R) :
    R ≃+* cubicGrading a 0 := by
  refine RingEquiv.ofBijective (cubicConstants a) ⟨?_, ?_⟩
  · have h (x : R) : cubicOrigin a (cubicConstants a x : cubicRing a) = x := by
      change MvPolynomial.eval (fun _ => 0) (MvPolynomial.C x : MvPolynomial (Fin 3) R) = x
      simp
    intro x y hxy
    exact (h x).symm.trans ((congrArg (fun z : cubicGrading a 0 =>
      cubicOrigin a (z : cubicRing a)) hxy).trans (h y))
  · rintro ⟨z, ⟨p, hp, rfl⟩⟩
    change p ∈ MvPolynomial.homogeneousSubmodule _ R 0 at hp
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hp
    obtain ⟨r, rfl⟩ := hp
    exact ⟨r, rfl⟩

private def cubicScheme {R : Type u} [CommRing R] (a : R) : Scheme.{u} :=
  Proj (cubicGrading a)

private def cubicStructure {R : Type u} [CommRing R] (a : R) :
    cubicScheme a ⟶ Spec (.of R) :=
  Proj.toSpecZero (cubicGrading a) ≫ Spec.map (CommRingCat.ofHom (cubicConstants a))

private theorem cubicScalarTower {R : Type u} [CommRing R] (a : R) :
    IsScalarTower R (cubicGrading a 0) (cubicRing a) :=
  IsScalarTower.of_algebraMap_eq' (R := R) (S := cubicGrading a 0) (A := cubicRing a) rfl

private theorem cubicProper {R : Type u} [CommRing R] (a : R) :
    IsProper (cubicStructure a) := by
  haveI : IsIso (CommRingCat.ofHom (cubicConstants a)) :=
    (cubicConstantsEquiv a).toCommRingCatIso.isIso_hom
  letI := cubicScalarTower a
  letI : Algebra.FiniteType (cubicGrading a 0) (cubicRing a) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (cubicGrading a 0) (cubicRing a)
  have hp : IsProper (Proj.toSpecZero (cubicGrading a)) := inferInstance
  haveI : IsIso (Spec.map (CommRingCat.ofHom (cubicConstants a))) := by
    change IsIso (Scheme.Spec.map (CommRingCat.ofHom (cubicConstants a)).op)
    infer_instance
  exact MorphismProperty.RespectsIso.postcomp
    (@IsProper : MorphismProperty Scheme.{u}) _ _ hp

private def cubicCoord {R : Type u} [CommRing R] (a : R) (i : Fin 3) : cubicRing a :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

private theorem cubicCoord_mem {R : Type u} [CommRing R] (a : R) (i : Fin 3) :
    cubicCoord a i ∈ cubicGrading a 1 :=
  ⟨_, MvPolynomial.isHomogeneous_X _ _, rfl⟩

set_option maxHeartbeats 800000 in
private theorem cubicCoord_adjoin {R : Type u} [CommRing R] (a : R) :
    Algebra.adjoin (cubicGrading a 0) (Set.range (cubicCoord a)) = ⊤ := by
  letI := cubicScalarTower a
  have h : Algebra.adjoin R (Set.range (cubicCoord a)) = ⊤ := by
    let q := Ideal.Quotient.mkₐ R (cubicIdeal a)
    change Algebra.adjoin R (Set.range (q ∘ MvPolynomial.X)) = ⊤
    rw [Set.range_comp, ← AlgHom.map_adjoin,
      MvPolynomial.adjoin_range_X, Algebra.map_top]
    exact (AlgHom.range_eq_top q).mpr Ideal.Quotient.mk_surjective
  apply top_unique
  change ⊤ ≤ (Algebra.adjoin (cubicGrading a 0) (Set.range (cubicCoord a))).restrictScalars R
  rw [← h]
  apply Algebra.adjoin_le
  intro x hx
  change x ∈ Algebra.adjoin (cubicGrading a 0) (Set.range (cubicCoord a))
  exact Algebra.subset_adjoin hx

private theorem cubicCoord_cover {R : Type u} [CommRing R] (a : R) :
    ⨆ i, Proj.basicOpen (cubicGrading a) (cubicCoord a i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (cubicGrading a) (cubicCoord a)
    (fun i => ⟨1, cubicCoord_mem a i⟩) (cubicCoord_adjoin a)

open HomogeneousLocalization

private def cubicInfinityEval {R : Type u} [CommRing R] (a : R) : cubicRing a →+* R :=
  Ideal.Quotient.lift _ (MvPolynomial.eval fun i => if i = 1 then 1 else 0) (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [cubic])

private def cubicInfinityChart {R : Type u} [CommRing R] (a : R) :
    Away (cubicGrading a) (cubicCoord a 1) →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away (cubicCoord a 1)) (g := cubicInfinityEval a)
    (cubicCoord a 1) (by change IsUnit (MvPolynomial.eval _ (MvPolynomial.X 1)); simp)).comp
      (algebraMap _ _)

private def cubicInfinity {R : Type u} [CommRing R] (a : R) :
    Spec (.of R) ⟶ cubicScheme a :=
  Spec.map (CommRingCat.ofHom (cubicInfinityChart a)) ≫
    Proj.awayι (cubicGrading a) (cubicCoord a 1) (cubicCoord_mem a 1) (by decide)

private theorem cubicRelation {R : Type u} [CommRing R] (a : R) :
    cubicCoord a 1 ^ 2 * cubicCoord a 2 + cubicCoord a 1 * cubicCoord a 2 ^ 2 -
      cubicCoord a 0 ^ 3 - algebraMap R (cubicRing a) a * (cubicCoord a 0 * cubicCoord a 2 ^ 2)
      = 0 := by
  have h : Ideal.Quotient.mk (cubicIdeal a) (cubic a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hc : Ideal.Quotient.mk (cubicIdeal a) (MvPolynomial.C a) =
      algebraMap R (cubicRing a) a := rfl
  simpa only [cubic, map_add, map_sub, map_mul, map_pow, cubicCoord, hc] using h

private theorem cubicTwoChart_cover {R : Type u} [CommRing R] (a : R) :
    Proj.basicOpen (cubicGrading a) (cubicCoord a 1) ⊔
      Proj.basicOpen (cubicGrading a) (cubicCoord a 2) = ⊤ := by
  rw [← cubicCoord_cover a]
  apply le_antisymm
  · exact sup_le
      (le_iSup (fun i : Fin 3 => Proj.basicOpen (cubicGrading a) (cubicCoord a i)) (1 : Fin 3))
      (le_iSup (fun i : Fin 3 => Proj.basicOpen (cubicGrading a) (cubicCoord a i)) (2 : Fin 3))
  · apply iSup_le
    intro i
    fin_cases i
    · intro x hx
      by_contra hn
      have hy : cubicCoord a 1 ∈ x.asHomogeneousIdeal.toIdeal :=
        Classical.not_not.mp (fun hy => hn (Or.inl hy))
      have hz : cubicCoord a 2 ∈ x.asHomogeneousIdeal.toIdeal :=
        Classical.not_not.mp (fun hz => hn (Or.inr hz))
      apply hx
      apply x.isPrime.mem_of_pow_mem 3
      have h := cubicRelation a
      have he :
          cubicCoord a 0 ^ 3 =
            cubicCoord a 1 ^ 2 * cubicCoord a 2 + cubicCoord a 1 * cubicCoord a 2 ^ 2 -
              algebraMap R (cubicRing a) a * (cubicCoord a 0 * cubicCoord a 2 ^ 2) := by
        linear_combination -h
      let P := x.asHomogeneousIdeal.toIdeal
      have hz₂ := P.pow_mem_of_mem hz 2 (by decide)
      change cubicCoord a 0 ^ 3 ∈ P
      rw [he]
      exact P.sub_mem
        (P.add_mem (P.mul_mem_left _ hz) (P.mul_mem_left _ hz₂))
        (P.mul_mem_left _ (P.mul_mem_left _ hz₂))
    · exact le_sup_left
    · exact le_sup_right

section

open Polynomial

private theorem adjoinRoot_smooth_of_derivative_one {R : Type u} [CommRing R]
    (p : R[X]) (hp : p.derivative = 1) : Algebra.Smooth R (AdjoinRoot p) where
  formallySmooth := by
    apply Algebra.FormallySmooth.of_comp_surjective
    intro B _ _ I hI f
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f (AdjoinRoot.root p))
    change (Ideal.Quotient.mkₐ R I) x = f (AdjoinRoot.root p) at hx
    have he : p.aeval x ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change (Ideal.Quotient.mkₐ R I) (p.aeval x) = 0
      rw [← Polynomial.aeval_algHom_apply, hx]
      exact AdjoinRoot.aeval_algHom_eq_zero p f
    have hsq : (-p.aeval x) ^ 2 = 0 := by
      rw [sq]
      have hm := Ideal.mul_mem_mul (I.neg_mem he) (I.neg_mem he)
      rwa [← pow_two, hI, Submodule.mem_bot] at hm
    have hz : p.aeval (x + -p.aeval x) = 0 := by
      rw [Polynomial.aeval_add_of_sq_eq_zero p x _ hsq, hp, map_one, one_mul, add_neg_cancel]
    let φ := AdjoinRoot.liftAlgHom p (Algebra.ofId R B) (x + -p.aeval x)
      (show p.eval₂ (Algebra.ofId R B) (x + -p.aeval x) = 0 from hz)
    have hφ : φ (AdjoinRoot.root p) = x + -p.aeval x :=
      AdjoinRoot.liftAlgHom_root p (Algebra.ofId R B) _ _
    refine ⟨φ, AdjoinRoot.algHom_ext ?_⟩
    rw [AlgHom.comp_apply, hφ, map_add, map_neg,
      show (Ideal.Quotient.mkₐ R I) (p.aeval x) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr he,
      neg_zero, add_zero]
    exact hx

private def zEquation {R : Type u} [CommRing R] (a : R) : R[X][X] :=
  X ^ 2 + X - C (X ^ 3 + C a * X)

private def yEquation {R : Type u} [CommRing R] (a : R) : R[X][X] :=
  X + X ^ 2 - C (X ^ 3) - C (C a * X) * X ^ 2

private theorem zSmooth {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    Algebra.Smooth R (AdjoinRoot (zEquation a)) := by
  have h₂ : (2 : R[X]) = 0 := CharP.cast_eq_zero _ 2
  letI : Algebra.Smooth R[X] (AdjoinRoot (zEquation a)) :=
    adjoinRoot_smooth_of_derivative_one _ (by simp [zEquation, derivative_pow, h₂])
  letI : Algebra.Smooth R R[X] := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp R R[X] _

private theorem ySmooth {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    Algebra.Smooth R (AdjoinRoot (yEquation a)) := by
  have h₂ : (2 : R[X]) = 0 := CharP.cast_eq_zero _ 2
  letI : Algebra.Smooth R[X] (AdjoinRoot (yEquation a)) :=
    adjoinRoot_smooth_of_derivative_one _ (by simp [yEquation, derivative_pow, derivative_mul, h₂])
  letI : Algebra.Smooth R R[X] := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp R R[X] _

end

private abbrev cubicChartRing {R : Type u} [CommRing R] (a : R) (k : Fin 3) :=
  Away (cubicGrading a) (cubicCoord a k)

private def cubicRatio {R : Type u} [CommRing R] (a : R) (k i : Fin 3) :
    cubicChartRing a k :=
  Away.isLocalizationElem (cubicCoord_mem a k) (cubicCoord_mem a i)

private def cubicEval {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {a : R}
    (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) : cubicRing a →+* B :=
  Ideal.Quotient.lift _ (MvPolynomial.aeval v).toRingHom (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    change MvPolynomial.aeval v (cubic a * q) = 0
    rw [map_mul, hv, zero_mul])

private def cubicChartEval {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {a : R}
    (k : Fin 3) (v : Fin 3 → B) (hk : v k = 1)
    (hv : MvPolynomial.aeval v (cubic a) = 0) : cubicChartRing a k →+* B :=
  (IsLocalization.Away.lift (S := Localization.Away (cubicCoord a k)) (g := cubicEval v hv)
    (cubicCoord a k) (by
      change IsUnit (MvPolynomial.aeval v (MvPolynomial.X k))
      simp [hk])).comp (algebraMap _ _)

private theorem cubicChartEval_constants {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (k : Fin 3) (v : Fin 3 → B) (hk : v k = 1)
    (hv : MvPolynomial.aeval v (cubic a) = 0) (x : R) :
    cubicChartEval k v hk hv
      (fromZeroRingHom (cubicGrading a) (Submonoid.powers (cubicCoord a k))
        (cubicConstants a x)) = algebraMap R B x := by
  unfold cubicChartEval
  rw [RingHom.comp_apply]
  change (IsLocalization.Away.lift _ _) (Localization.mk
      (cubicConstants a x : cubicRing a) 1) = algebraMap R B x
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
  exact MvPolynomial.aeval_C v x

private theorem cubicChartEval_ratio {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (k : Fin 3) (v : Fin 3 → B) (hk : v k = 1)
    (hv : MvPolynomial.aeval v (cubic a) = 0) (i : Fin 3) :
    cubicChartEval k v hk hv (cubicRatio a k i) = v i := by
  unfold cubicChartEval
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  unfold cubicRatio Away.isLocalizationElem
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec]
  change cubicEval v hv (cubicCoord a i ^ 1) =
    cubicEval v hv (cubicCoord a k ^ 1) * v i
  simp only [pow_one]
  change MvPolynomial.aeval v (MvPolynomial.X i : MvPolynomial (Fin 3) R) =
    MvPolynomial.aeval v (MvPolynomial.X k : MvPolynomial (Fin 3) R) * v i
  simp [hk]

private theorem cubicRatio_adjoin {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    Algebra.adjoin (cubicGrading a 0) (Set.range (cubicRatio a k)) = ⊤ := by
  rw [← top_le_iff, ← Away.adjoin_mk_prod_pow_eq_top (cubicCoord_mem a k)
    (Fin 3) (cubicCoord a) (cubicCoord_adjoin a) (fun _ => 1) (cubicCoord_mem a),
    Algebra.adjoin_le_iff]
  rintro _ ⟨n, exps, hn, _, rfl⟩
  have hn' : ∑ i, exps i = n := by simpa using hn
  have he : (∏ i, cubicRatio a k i ^ exps i) =
      Away.mk (cubicGrading a) (cubicCoord_mem a k) n (∏ i, cubicCoord a i ^ exps i)
        (hn ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun i _ => cubicCoord_mem a i) := by
    apply (show Function.Injective (algebraMap (cubicChartRing a k)
      (Localization.Away (cubicCoord a k))) from HomogeneousLocalization.val_injective _)
    simp only [map_prod, map_pow, HomogeneousLocalization.algebraMap_apply,
      cubicRatio, Away.isLocalizationElem, Away.val_mk, pow_one,
      Localization.mk_pow, Localization.mk_prod]
    congr 1
    apply Subtype.ext
    change (∏ i, (cubicCoord a k) ^ exps i) = (cubicCoord a k) ^ n
    rw [Finset.prod_pow_eq_pow_sum, hn']
  rw [← he]
  exact Subalgebra.prod_mem _ fun i _ =>
    pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _

private def chartAlgebraMap {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    R →+* cubicChartRing a k :=
  (fromZeroRingHom (cubicGrading a) (Submonoid.powers (cubicCoord a k))).comp
    (cubicConstants a)

private instance chartAlgebra {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    Algebra R (cubicChartRing a k) := (chartAlgebraMap a k).toAlgebra

private theorem chartAlgebraMap_val {R : Type u} [CommRing R]
    (a : R) (k : Fin 3) (x : R) :
    (algebraMap R (cubicChartRing a k) x).val =
      algebraMap (cubicRing a) (Localization.Away (cubicCoord a k))
        (algebraMap R (cubicRing a) x) := by
  change Localization.mk (algebraMap R (cubicRing a) x) 1 = _
  exact Localization.mk_one_eq_algebraMap _

private theorem cubicRatio_mul {R : Type u} [CommRing R] (a : R) (k i : Fin 3) :
    algebraMap (cubicRing a) (Localization.Away (cubicCoord a k)) (cubicCoord a k) *
      (cubicRatio a k i).val =
    algebraMap (cubicRing a) (Localization.Away (cubicCoord a k)) (cubicCoord a i) := by
  unfold cubicRatio Away.isLocalizationElem
  rw [Away.val_mk, Localization.mk_eq_mk']
  simpa only [pow_one] using
    IsLocalization.mk'_spec' (Localization.Away (cubicCoord a k))
      (cubicCoord a i) ⟨cubicCoord a k, Submonoid.mem_powers _⟩

private theorem cubicRatio_self {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    cubicRatio a k k = 1 := by
  apply HomogeneousLocalization.val_injective
  have hu := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (cubicCoord a k)) (cubicCoord a k)
  apply hu.mul_left_cancel
  rw [cubicRatio_mul, val_one, mul_one]

private theorem cubicRatio_relation {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    (cubicRatio a k 1) ^ 2 * cubicRatio a k 2 +
      cubicRatio a k 1 * (cubicRatio a k 2) ^ 2 -
      (cubicRatio a k 0) ^ 3 -
      algebraMap R (cubicChartRing a k) a * (cubicRatio a k 0 * (cubicRatio a k 2) ^ 2) = 0 := by
  let L := Localization.Away (cubicCoord a k)
  let f := algebraMap (cubicRing a) L
  let d := f (cubicCoord a k)
  let x := (cubicRatio a k 0).val
  let y := (cubicRatio a k 1).val
  let z := (cubicRatio a k 2).val
  let A := f (algebraMap R (cubicRing a) a)
  have hu : IsUnit d := IsLocalization.Away.algebraMap_isUnit (S := L) (cubicCoord a k)
  have he := congrArg f (cubicRelation a)
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at he
  change (f (cubicCoord a 1)) ^ 2 * f (cubicCoord a 2) +
    f (cubicCoord a 1) * (f (cubicCoord a 2)) ^ 2 -
    (f (cubicCoord a 0)) ^ 3 - A * (f (cubicCoord a 0) * (f (cubicCoord a 2)) ^ 2) = 0 at he
  rw [← cubicRatio_mul a k 0, ← cubicRatio_mul a k 1, ← cubicRatio_mul a k 2] at he
  change (d * y) ^ 2 * (d * z) + (d * y) * (d * z) ^ 2 -
    (d * x) ^ 3 - A * ((d * x) * (d * z) ^ 2) = 0 at he
  apply HomogeneousLocalization.val_injective
  simp only [val_add, val_sub, val_mul, val_pow, val_zero, chartAlgebraMap_val]
  change y ^ 2 * z + y * z ^ 2 - x ^ 3 - A * (x * z ^ 2) = 0
  apply (hu.pow 3).mul_left_cancel
  rw [mul_zero]
  linear_combination he

private theorem cubicChart_ext {R B : Type u} [CommRing R] [CommRing B]
    {a : R} {k : Fin 3} (f g : cubicChartRing a k →+* B)
    (hc : ∀ x : R, f (algebraMap R (cubicChartRing a k) x) =
      g (algebraMap R (cubicChartRing a k) x))
    (hx : ∀ i, f (cubicRatio a k i) = g (cubicRatio a k i)) : f = g := by
  apply RingHom.ext
  intro t
  have ht : t ∈ Algebra.adjoin (cubicGrading a 0) (Set.range (cubicRatio a k)) := by
    rw [cubicRatio_adjoin]
    trivial
  induction ht using Algebra.adjoin_induction with
  | mem t h =>
    obtain ⟨i, rfl⟩ := h
    exact hx i
  | algebraMap t =>
    obtain ⟨x, rfl⟩ := (cubicConstantsEquiv a).surjective t
    exact hc x
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

section

open Polynomial

private def chartVariables {R : Type u} [CommRing R] (p : R[X][X])
    (j : Fin 3) (i : Fin 3) : AdjoinRoot p :=
  if i = 0 then AdjoinRoot.of p X else if i = j then AdjoinRoot.root p else 1

private theorem adjoinRoot_ext_two {R B : Type u} [CommRing R] [CommRing B]
    {p : R[X][X]} {f g : AdjoinRoot p →+* B}
    (hc : ∀ x : R, f (algebraMap R (AdjoinRoot p) x) =
      g (algebraMap R (AdjoinRoot p) x))
    (hx : f (AdjoinRoot.of p X) = g (AdjoinRoot.of p X))
    (hy : f (AdjoinRoot.root p) = g (AdjoinRoot.root p)) : f = g := by
  apply AdjoinRoot.ringHom_ext _ hy
  apply Polynomial.ringHom_ext
  · intro x
    exact hc x
  · exact hx

private def chartEquiv {R : Type u} [CommRing R] {a : R}
    (k j : Fin 3) (hk₀ : k ≠ 0) (hj₀ : j ≠ 0) (hkj : k ≠ j)
    (p : R[X][X])
    (hv : MvPolynomial.aeval (chartVariables p j) (cubic a) = 0)
    (hp : p.eval₂ (Polynomial.aeval (R := R) (cubicRatio a k 0)).toRingHom
      (cubicRatio a k j) = 0) : cubicChartRing a k ≃ₐ[R] AdjoinRoot p := by
  have hk : chartVariables p j k = 1 := by simp [chartVariables, hk₀, hkj]
  let f : cubicChartRing a k →ₐ[R] AdjoinRoot p :=
    { __ := cubicChartEval k (chartVariables p j) hk hv
      commutes' := cubicChartEval_constants k (chartVariables p j) hk hv }
  let g : AdjoinRoot p →ₐ[R] cubicChartRing a k :=
    AdjoinRoot.liftAlgHom p (Polynomial.aeval (cubicRatio a k 0)) (cubicRatio a k j) hp
  have hf (i : Fin 3) : f (cubicRatio a k i) = chartVariables p j i :=
    cubicChartEval_ratio k (chartVariables p j) hk hv i
  have gx : g (AdjoinRoot.of p X) = cubicRatio a k 0 := by
    change AdjoinRoot.lift (Polynomial.aeval (R := R) (cubicRatio a k 0)).toRingHom
      (cubicRatio a k j) hp (AdjoinRoot.of p X) = _
    rw [AdjoinRoot.lift_of]
    exact Polynomial.aeval_X _
  have gy : g (AdjoinRoot.root p) = cubicRatio a k j :=
    AdjoinRoot.lift_root hp
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.coe_ringHom_injective
    apply adjoinRoot_ext_two
    · intro x
      exact (f.comp g).commutes x
    · change f (g _) = _
      rw [gx, hf]
      simp [chartVariables]
    · change f (g _) = _
      rw [gy, hf]
      simp [chartVariables, hj₀]
  · apply AlgHom.coe_ringHom_injective
    apply cubicChart_ext
    · intro x
      exact (g.comp f).commutes x
    · intro i
      change g (f _) = _
      rw [hf]
      by_cases hi₀ : i = 0
      · subst i
        simpa [chartVariables] using gx
      by_cases hij : i = j
      · subst i
        simpa [chartVariables, hj₀] using gy
      have hik : i = k := by omega
      subst i
      rw [hk, map_one, cubicRatio_self]
      rfl

private theorem zEval_equation {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (a : R) (x y : B) :
    (zEquation a).eval₂ (Polynomial.aeval (R := R) x).toRingHom y =
      y ^ 2 + y - (x ^ 3 + algebraMap R B a * x) := by
  simp [zEquation, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C]

private theorem yEval_equation {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (a : R) (x z : B) :
    (yEquation a).eval₂ (Polynomial.aeval (R := R) x).toRingHom z =
      z + z ^ 2 - x ^ 3 - algebraMap R B a * x * z ^ 2 := by
  simp [yEquation, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]

private theorem cubicEval_equation {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (a : R) (v : Fin 3 → B) :
    MvPolynomial.aeval v (cubic a) =
      v 1 ^ 2 * v 2 + v 1 * v 2 ^ 2 - v 0 ^ 3 -
        algebraMap R B a * (v 0 * v 2 ^ 2) := by simp [cubic]

private def zChartEquiv {R : Type u} [CommRing R] (a : R) :
    cubicChartRing a 2 ≃ₐ[R] AdjoinRoot (zEquation a) := by
  let p := zEquation a
  refine chartEquiv 2 1 (by decide) (by decide) (by decide) p ?_ ?_
  · rw [cubicEval_equation]
    have h := AdjoinRoot.eval₂_root p
    change p.eval₂ (algebraMap R[X] (AdjoinRoot p)) (AdjoinRoot.root p) = 0 at h
    have he : (Polynomial.aeval (R := R) (AdjoinRoot.of p X)).toRingHom =
        algebraMap R[X] (AdjoinRoot p) := by
      apply Polynomial.ringHom_ext
      · intro x
        exact (Polynomial.aeval (AdjoinRoot.of p X)).commutes x
      · simp [AdjoinRoot.algebraMap_eq]
    rw [← he, zEval_equation] at h
    simp only [chartVariables, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      if_false, if_true, one_pow, mul_one]
    linear_combination h
  · rw [zEval_equation]
    have h := cubicRatio_relation a 2
    rw [cubicRatio_self a 2] at h
    simp only [one_pow, mul_one] at h
    linear_combination h

private def yChartEquiv {R : Type u} [CommRing R] (a : R) :
    cubicChartRing a 1 ≃ₐ[R] AdjoinRoot (yEquation a) := by
  let p := yEquation a
  refine chartEquiv 1 2 (by decide) (by decide) (by decide) p ?_ ?_
  · rw [cubicEval_equation]
    have h := AdjoinRoot.eval₂_root p
    change p.eval₂ (algebraMap R[X] (AdjoinRoot p)) (AdjoinRoot.root p) = 0 at h
    have he : (Polynomial.aeval (R := R) (AdjoinRoot.of p X)).toRingHom =
        algebraMap R[X] (AdjoinRoot p) := by
      apply Polynomial.ringHom_ext
      · intro x
        exact (Polynomial.aeval (AdjoinRoot.of p X)).commutes x
      · simp [AdjoinRoot.algebraMap_eq]
    rw [← he, yEval_equation] at h
    simp only [chartVariables, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      if_false, if_true, one_pow, one_mul]
    linear_combination h
  · rw [yEval_equation]
    have h := cubicRatio_relation a 1
    rw [cubicRatio_self a 1] at h
    simp only [one_pow, one_mul] at h
    linear_combination h

end

private def cubicChartι {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    Spec (.of (cubicChartRing a k)) ⟶ cubicScheme a :=
  Proj.awayι (cubicGrading a) (cubicCoord a k) (cubicCoord_mem a k) (by decide)

private instance {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    IsOpenImmersion (cubicChartι a k) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι (cubicGrading a) (cubicCoord a k)
    (cubicCoord_mem a k) (by decide)))

private theorem cubicChart_range {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    (cubicChartι a k).opensRange = Proj.basicOpen (cubicGrading a) (cubicCoord a k) :=
  Proj.opensRange_awayι _ _ _ _

private theorem cubicChart_structure {R : Type u} [CommRing R] (a : R) (k : Fin 3) :
    cubicChartι a k ≫ cubicStructure a = Spec.map (CommRingCat.ofHom (chartAlgebraMap a k)) := by
  change Proj.awayι (cubicGrading a) (cubicCoord a k) (cubicCoord_mem a k) (by decide) ≫
    Proj.toSpecZero (cubicGrading a) ≫ Spec.map (CommRingCat.ofHom (cubicConstants a)) = _
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

private def chartIndex (y : Bool) : Fin 3 := if y then 1 else 2

private def cubicCover {R : Type u} [CommRing R] (a : R) : (cubicScheme a).OpenCover where
  I₀ := Bool
  X i := Spec (.of (cubicChartRing a (chartIndex i)))
  f i := cubicChartι a (chartIndex i)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, inferInstance⟩
    intro x
    have hx : x ∈ Proj.basicOpen (cubicGrading a) (cubicCoord a 1) ⊔
        Proj.basicOpen (cubicGrading a) (cubicCoord a 2) :=
      (cubicTwoChart_cover a).symm ▸ (show x ∈ (⊤ : (cubicScheme a).Opens) from trivial)
    rcases hx with hy | hz
    · refine ⟨true, ?_⟩
      change x ∈ (cubicChartι a 1).opensRange
      rwa [cubicChart_range]
    · refine ⟨false, ?_⟩
      change x ∈ (cubicChartι a 2).opensRange
      rwa [cubicChart_range]

private theorem cubicSmooth {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    Smooth (cubicStructure a) := by
  let P : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Smooth.{u}
  letI : HasRingHomProperty P RingHom.Smooth :=
    inferInstanceAs (HasRingHomProperty (@AlgebraicGeometry.Smooth.{u}) RingHom.Smooth)
  letI : IsZariskiLocalAtSource P := inferInstance
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := P)
    (f := cubicStructure a) (cubicCover a)).mpr fun i => ?_
  change Smooth (cubicChartι a (chartIndex i) ≫ cubicStructure a)
  rw [cubicChart_structure, HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth.{u})]
  change Algebra.Smooth R (cubicChartRing a (chartIndex i))
  cases i
  · letI := zSmooth a
    exact Algebra.Smooth.of_equiv (zChartEquiv a).symm
  · letI := ySmooth a
    exact Algebra.Smooth.of_equiv (yChartEquiv a).symm

open CategoryTheory.Limits

private theorem cubic_map {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) : MvPolynomial.map f (cubic a) = cubic (f a) := by
  simp [cubic]

private def cubicRingMap {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) : cubicRing a →+* cubicRing (f a) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPolynomial.map f)) (by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    simp [cubic_map])

private def cubicGradedMap {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) : cubicGrading a →+*ᵍ cubicGrading (f a) where
  __ := cubicRingMap f a
  map_mem {i} := by
    rintro x ⟨p, hp, rfl⟩
    exact ⟨MvPolynomial.map f p, (show p.IsHomogeneous i from hp).map f, rfl⟩

private theorem cubicGradedMap_coord {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (i : Fin 3) :
    cubicGradedMap f a (cubicCoord a i) = cubicCoord (f a) i := by
  change Ideal.Quotient.mk _ (MvPolynomial.map f (MvPolynomial.X i)) = _
  rw [MvPolynomial.map_X]
  rfl

private theorem cubicGradedMap_const {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a x : R) :
    cubicGradedMap f a (algebraMap R (cubicRing a) x) = algebraMap T (cubicRing (f a)) (f x) := by
  change Ideal.Quotient.mk _ (MvPolynomial.map f (MvPolynomial.C x)) = _
  rw [MvPolynomial.map_C]
  rfl

private theorem cubicGradedMap_irrelevant {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) :
    HomogeneousIdeal.irrelevant (cubicGrading (f a)) ≤
      (HomogeneousIdeal.irrelevant (cubicGrading a)).map (cubicGradedMap f a) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn x hx
  rcases hx with ⟨p, hp, rfl⟩
  let q : MvPolynomial (Fin 3) T →+* cubicRing (f a) := Ideal.Quotient.mk _
  let I := (HomogeneousIdeal.irrelevant (cubicGrading a)).map (cubicGradedMap f a)
  change p ∈ I.toIdeal.comap q
  have hgen : MvPolynomial.idealOfVars (Fin 3) T ≤ I.toIdeal.comap q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change cubicCoord (f a) i ∈ I.toIdeal
    rw [← cubicGradedMap_coord f a i]
    apply Ideal.mem_map_of_mem
    exact HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < 1) (cubicCoord_mem a i)
  apply hgen
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 3) T), MvPolynomial.mem_pow_idealOfVars_iff]
  intro d hd
  have he := (show p.IsHomogeneous n from hp) (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.degree_eq_weight_one]
  change 1 ≤ d.weight 1
  rw [he]
  exact hn

private def cubicMap {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) : cubicScheme (f a) ⟶ cubicScheme a :=
  Proj.map (cubicGradedMap f a) (cubicGradedMap_irrelevant f a)

private theorem cubicMap_preimage_chart {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (k : Fin 3) :
    cubicMap f a ⁻¹ᵁ (cubicChartι a k).opensRange = (cubicChartι (f a) k).opensRange := by
  rw [cubicChart_range, cubicChart_range]
  change Proj.map (cubicGradedMap f a) (cubicGradedMap_irrelevant f a) ⁻¹ᵁ
    Proj.basicOpen (cubicGrading a) (cubicCoord a k) = _
  rw [Proj.map_preimage_basicOpen, cubicGradedMap_coord]

private def cubicChartMap {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (k : Fin 3) : cubicChartRing a k →+* cubicChartRing (f a) k :=
  HomogeneousLocalization.map (cubicGradedMap f a) (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp [cubicGradedMap_coord]⟩)

private theorem cubicChartMap_ratio {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (k i : Fin 3) :
    cubicChartMap f a k (cubicRatio a k i) = cubicRatio (f a) k i := by
  unfold cubicChartMap cubicRatio Away.isLocalizationElem Away.mk
  rw [HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mk, map_pow, cubicGradedMap_coord]

private theorem cubicChartMap_constant {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (k : Fin 3) (x : R) :
    cubicChartMap f a k (chartAlgebraMap a k x) = chartAlgebraMap (f a) k (f x) := by
  unfold cubicChartMap chartAlgebraMap fromZeroRingHom
  rw [RingHom.comp_apply, RingHom.comp_apply]
  change HomogeneousLocalization.map (cubicGradedMap f a) _
    (HomogeneousLocalization.mk _) = HomogeneousLocalization.mk _
  rw [HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mk, cubicConstants]
  congr 1
  · exact cubicGradedMap_const f a x
  · apply Subtype.ext
    exact map_one (cubicGradedMap f a)

private theorem cubicChartMap_comm {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (k : Fin 3) :
    cubicChartι (f a) k ≫ cubicMap f a =
      Spec.map (CommRingCat.ofHom (cubicChartMap f a k)) ≫ cubicChartι a k := by
  let q := cubicGradedMap f a
  have aux (t : cubicRing (f a)) (ht : q (cubicCoord a k) = t)
      (hdeg : t ∈ cubicGrading (f a) 1)
      (hpow : Submonoid.powers (cubicCoord a k) ≤ (Submonoid.powers t).comap q) :
      Proj.awayι (cubicGrading (f a)) t hdeg (by decide) ≫ cubicMap f a =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map q hpow)) ≫ cubicChartι a k := by
    subst t
    exact Proj.awayι_comp_map q (cubicGradedMap_irrelevant f a)
      (by decide : 0 < 1) (cubicCoord a k) (cubicCoord_mem a k)
  exact aux _ (cubicGradedMap_coord f a k) (cubicCoord_mem (f a) k) _

private theorem cubicChartMap_pushout {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) (k : Fin 3) :
    IsPushout (CommRingCat.ofHom (chartAlgebraMap a k)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (cubicChartMap f a k)) (CommRingCat.ofHom (chartAlgebraMap (f a) k)) := by
  let l := CommRingCat.ofHom (chartAlgebraMap a k)
  let r := CommRingCat.ofHom f
  let l' := CommRingCat.ofHom (cubicChartMap f a k)
  let r' := CommRingCat.ofHom (chartAlgebraMap (f a) k)
  have he : l ≫ l' = r ≫ r' := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (cubicChartMap_constant f a k)
  let desc (s : PushoutCocone l r) :
      { m : CommRingCat.of (cubicChartRing (f a) k) ⟶ s.pt //
        (∀ x, m.hom (chartAlgebraMap (f a) k x) = s.inr.hom x) ∧
        (∀ i, m.hom (cubicRatio (f a) k i) = s.inl.hom (cubicRatio a k i)) } := by
    letI : Algebra T s.pt := s.inr.hom.toAlgebra
    let v (i : Fin 3) : s.pt := s.inl.hom (cubicRatio a k i)
    have hk : v k = 1 := by simp [v, cubicRatio_self]
    have hv : MvPolynomial.aeval v (cubic (f a)) = 0 := by
      rw [cubicEval_equation]
      have hc : algebraMap T s.pt (f a) = s.inl.hom (chartAlgebraMap a k a) :=
        (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) a).symm
      rw [hc]
      change v 1 ^ 2 * v 2 + v 1 * v 2 ^ 2 - v 0 ^ 3 -
        s.inl.hom (algebraMap R (cubicChartRing a k) a) * (v 0 * v 2 ^ 2) = 0
      have h := congrArg s.inl.hom (cubicRatio_relation a k)
      simpa only [v, map_add, map_sub, map_mul, map_pow, map_zero] using h
    exact ⟨CommRingCat.ofHom (cubicChartEval k v hk hv),
      cubicChartEval_constants k v hk hv, cubicChartEval_ratio k v hk hv⟩
  apply IsPushout.of_isColimit' (w := ⟨he⟩)
  refine PushoutCocone.IsColimit.mk he (fun s => (desc s).1) ?_ ?_ ?_
  · intro s
    apply CommRingCat.hom_ext
    apply cubicChart_ext
    · intro x
      change (desc s).1.hom (cubicChartMap f a k (chartAlgebraMap a k x)) =
        s.inl.hom (chartAlgebraMap a k x)
      rw [cubicChartMap_constant]
      exact ((desc s).2.1 (f x)).trans
        (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) x).symm
    · intro i
      change (desc s).1.hom (cubicChartMap f a k (cubicRatio a k i)) =
        s.inl.hom (cubicRatio a k i)
      rw [cubicChartMap_ratio]
      exact (desc s).2.2 i
  · intro s
    apply CommRingCat.hom_ext
    exact RingHom.ext (desc s).2.1
  · intro s m hl hr
    apply CommRingCat.hom_ext
    apply cubicChart_ext
    · intro x
      exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) x).trans
        ((desc s).2.1 x).symm
    · intro i
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) (cubicRatio a k i)
      change m.hom (cubicChartMap f a k (cubicRatio a k i)) = _ at h
      rw [cubicChartMap_ratio] at h
      exact h.trans ((desc s).2.2 i).symm

private theorem isPullback_of_chartSquares {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (w : W ⟶ Y) (x : X ⟶ Z) (b : Y ⟶ Z)
    (𝒰 : X.OpenCover) (V : 𝒰.I₀ → Scheme.{u})
    (j : ∀ i, V i ⟶ W) [∀ i, IsOpenImmersion (j i)]
    (g : ∀ i, V i ⟶ 𝒰.X i)
    (hcomm : ∀ i, j i ≫ f = g i ≫ 𝒰.f i)
    (hrange : ∀ i, (j i).opensRange = f ⁻¹ᵁ (𝒰.f i).opensRange)
    (hsq : ∀ i, IsPullback (g i) (j i ≫ w) (𝒰.f i ≫ x) b) :
    IsPullback f w x b := by
  apply Scheme.isPullback_of_openCover f w x b 𝒰
  intro i
  change IsPullback (pullback.snd f (𝒰.f i)) (pullback.fst f (𝒰.f i) ≫ w) (𝒰.f i ≫ x) b
  let e : V i ≅ pullback f (𝒰.f i) :=
    IsOpenImmersion.isoOfRangeEq (j i) (pullback.fst f (𝒰.f i)) (by
      rw [IsOpenImmersion.range_pullbackFst, ← hrange i]
      rfl)
  have hj : e.hom ≫ pullback.fst f (𝒰.f i) = j i :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hg : e.hom ≫ pullback.snd f (𝒰.f i) = g i := by
    rw [← cancel_mono (𝒰.f i), Category.assoc, ← pullback.condition, ← Category.assoc, hj, hcomm]
  exact (hsq i).of_iso e (.refl _) (.refl _) (.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using hg.symm)
    (by simp only [Iso.refl_hom, Category.comp_id, ← Category.assoc, hj])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])

private theorem cubicMap_isPullback {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) :
    IsPullback (cubicMap f a) (cubicStructure (f a)) (cubicStructure a)
      (Spec.map (CommRingCat.ofHom f)) := by
  let 𝒰 := cubicCover a
  let V (i : 𝒰.I₀) := Spec (.of (cubicChartRing (f a) (chartIndex i)))
  let j (i : 𝒰.I₀) : V i ⟶ cubicScheme (f a) := cubicChartι (f a) (chartIndex i)
  letI (i : 𝒰.I₀) : IsOpenImmersion (j i) := inferInstanceAs
    (IsOpenImmersion (cubicChartι (f a) (chartIndex i)))
  let g (i : 𝒰.I₀) : V i ⟶ 𝒰.X i := Spec.map (CommRingCat.ofHom (cubicChartMap f a (chartIndex i)))
  refine isPullback_of_chartSquares _ _ _ _ 𝒰 V j g ?_ ?_ ?_
  · exact fun i => cubicChartMap_comm f a (chartIndex i)
  · exact fun i => (cubicMap_preimage_chart f a (chartIndex i)).symm
  · intro i
    let k := chartIndex i
    change IsPullback (Spec.map (CommRingCat.ofHom (cubicChartMap f a k)))
      (cubicChartι (f a) k ≫ cubicStructure (f a)) (cubicChartι a k ≫ cubicStructure a) _
    rw [cubicChart_structure, cubicChart_structure]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (cubicChartMap_pushout f a k)


section

open Polynomial

private theorem noRationalPointAboveX {F : Type u} [Field F] (a : F) (y : RatFunc F) :
    y ^ 2 + y ≠ RatFunc.X ^ 3 + RatFunc.C a * RatFunc.X := by
  classical
  intro h
  let v := RatFunc.inftyValuation F
  have hx (n : ℕ) : v (RatFunc.X ^ n) = exp (n : ℤ) := by
    simpa only [zpow_natCast] using RatFunc.inftyValuation.X_zpow F (n : ℤ)
  have hcoef : v (RatFunc.C a) ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha, v]
    · exact (RatFunc.inftyValuation.C F ha).le
  have hlt : v (RatFunc.C a * RatFunc.X) < v (RatFunc.X ^ 3) := by
    have hx₁ : v (RatFunc.X : RatFunc F) = exp (1 : ℤ) := by simpa using hx 1
    rw [map_mul, hx₁, hx]
    exact (mul_le_of_le_one_left' hcoef).trans_lt (by rw [exp_lt_exp]; decide)
  have hval : v (y ^ 2 + y) = exp (3 : ℤ) := by
    rw [h, add_comm, v.map_add_eq_of_lt_right hlt, hx]
    rfl
  have hpos : 1 < v (y ^ 2 + y) := by
    rw [hval, ← exp_zero, exp_lt_exp]
    decide
  have hy : 1 < v y := by
    by_contra! hle
    exact (not_le_of_gt hpos) ((v.map_add _ _).trans
      (max_le (by rw [map_pow]; exact pow_le_one' hle 2) hle))
  have hnon : y ≠ 0 := by
    intro e
    simp [e] at hy
  have hdom : v (y ^ 2 + y) = (v y) ^ 2 := by
    rw [v.map_add_eq_of_lt_left, map_pow]
    rw [map_pow]
    exact lt_self_pow₀ hy (by decide)
  have hm : v y = exp y.intDegree := RatFunc.inftyValuation_of_nonzero F hnon
  rw [hdom, hm, ← exp_nsmul, exp_inj] at hval
  change (2 : ℕ) • y.intDegree = (3 : ℤ) at hval
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hval
  omega

private theorem cubicQuadraticIrreducible {F : Type u} [Field F] (a : F) :
    Irreducible (X ^ 2 + X - C (RatFunc.X ^ 3 + RatFunc.C a * RatFunc.X)
      : (RatFunc F)[X]) := by
  let b := RatFunc.X ^ 3 + RatFunc.C a * RatFunc.X
  apply irreducible_of_degree_le_three_of_not_isRoot
  · change (X ^ 2 + X - C b).natDegree ∈ Finset.Icc 1 3
    have hdeg : (X ^ 2 + X - C b).natDegree = 2 := by
      rw [sub_eq_add_neg, add_assoc, natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · have hl : (X + -C b).natDegree ≤ 1 :=
          natDegree_add_le_of_degree_le (by simp) (by simpa using (natDegree_C_le (a := b)).trans (by decide))
        simpa using hl.trans_lt (show 1 < 2 by decide)
    simp [hdeg]
  · intro y e
    exact noRationalPointAboveX a y (sub_eq_zero.mp (by simpa [IsRoot] using e))

private theorem zEquation_monic {F : Type u} [Field F] (a : F) :
    (zEquation a).Monic := by
  unfold zEquation
  rw [sub_eq_add_neg, add_assoc]
  apply monic_X_pow_add
  apply (degree_add_le _ _).trans_lt
  rw [degree_neg, max_lt_iff, degree_X]
  exact ⟨by decide, degree_C_le.trans_lt (by decide)⟩

private theorem zEquation_irreducible {F : Type u} [Field F] (a : F) :
    Irreducible (zEquation a) := by
  apply ((zEquation_monic a).irreducible_iff_irreducible_map_fraction_map (K := RatFunc F)).mpr
  simpa [zEquation, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    using cubicQuadraticIrreducible a

private theorem yEquation_constant {F : Type u} [Field F] (a : F) :
    (yEquation a).coeff 0 = -((X : F[X]) ^ 3) := by
  simp [yEquation, coeff_zero_eq_eval_zero]

private theorem yEquation_root_regular {F : Type u} [Field F] (a : F) :
    AdjoinRoot.root (yEquation a) ∈ nonZeroDivisors (AdjoinRoot (yEquation a)) := by
  let p := yEquation a
  rw [mem_nonZeroDivisors_iff_left]
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih q =>
    intro hz
    change AdjoinRoot.mk p X * AdjoinRoot.mk p q = 0 at hz
    rw [← map_mul, AdjoinRoot.mk_eq_zero] at hz
    obtain ⟨r, hr⟩ := hz
    have hXp : ¬ X ∣ p := by
      rw [X_dvd_iff]
      change (yEquation a).coeff 0 ≠ 0
      rw [yEquation_constant]
      exact neg_ne_zero.mpr (pow_ne_zero _ X_ne_zero)
    have hXpr : X ∣ p * r := ⟨q, hr.symm⟩
    obtain ⟨b, rfl⟩ := (prime_X.dvd_mul.mp hXpr).resolve_left hXp
    exact AdjoinRoot.mk_eq_zero.mpr ⟨b, mul_left_cancel₀ X_ne_zero
      (hr.trans (by ring))⟩

end

section

open Polynomial

private theorem zChart_isDomain {F : Type u} [Field F] (a : F) :
    IsDomain (cubicChartRing a 2) := by
  letI := AdjoinRoot.isDomain_of_prime (zEquation_irreducible a).prime
  exact (zChartEquiv a).toRingEquiv.isDomain_iff.mpr inferInstance

private theorem yChart_z_regular {F : Type u} [Field F] (a : F) :
    cubicRatio a 1 2 ∈ nonZeroDivisors (cubicChartRing a 1) := by
  let e := yChartEquiv a
  have he : e (cubicRatio a 1 2) = AdjoinRoot.root (yEquation a) := by
    unfold e yChartEquiv chartEquiv
    simp only [AlgEquiv.ofAlgHom_apply]
    have aux (hk : chartVariables (yEquation a) 2 1 = 1)
        (hv : MvPolynomial.aeval (chartVariables (yEquation a) 2) (cubic a) = 0) :
        cubicChartEval 1 (chartVariables (yEquation a) 2) hk hv (cubicRatio a 1 2) =
          AdjoinRoot.root (yEquation a) :=
      (cubicChartEval_ratio 1 (chartVariables (yEquation a) 2) hk hv 2).trans
        (by simp [chartVariables, show (2 : Fin 3) ≠ 0 by decide])
    exact aux (by simp [chartVariables, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide]) _
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  apply (map_eq_zero_iff e e.injective).mp
  apply (mem_nonZeroDivisors_iff_left.mp (yEquation_root_regular a))
  simpa only [map_mul, map_zero, he] using congrArg e hx

private theorem dense_basicOpen_of_regular {R : Type u} [CommRing R] (r : R)
    (h : r ∈ nonZeroDivisors R) : Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) := by
  rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  intro x hx
  have hi : Function.Injective (algebraMap R (Localization.Away r)) :=
    IsLocalization.injective (M := Submonoid.powers r) (Localization.Away r) (by
      rintro _ ⟨n, rfl⟩
      exact pow_mem h n)
  rw [(map_eq_zero_iff _ hi).mp (RingHom.mem_ker.mp hx)]
  exact Ideal.zero_mem _

private theorem cubic_irreducibleSpace {F : Type u} [Field F] (a : F) :
    IrreducibleSpace (cubicScheme a) := by
  let Z : (cubicScheme a).Opens := Proj.basicOpen (cubicGrading a) (cubicCoord a 2)
  let Y : (cubicScheme a).Opens := Proj.basicOpen (cubicGrading a) (cubicCoord a 1)
  letI := zChart_isDomain a
  have hZ : IsIrreducible (Z : Set (cubicScheme a)) := by
    rw [show Z = Proj.basicOpen (cubicGrading a) (cubicCoord a 2) from rfl, ← cubicChart_range a 2]
    change IsIrreducible (Set.range (cubicChartι a 2))
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (cubicChartι a 2).continuous.continuousOn
  have hopen : cubicChartι a 1 ⁻¹ᵁ Z = PrimeSpectrum.basicOpen (cubicRatio a 1 2) :=
    Proj.awayι_preimage_basicOpen (cubicGrading a) (cubicCoord_mem a 1) (by decide)
      (cubicCoord_mem a 2) (by decide)
  have hopen' : (cubicChartι a 1) ⁻¹' (Z : Set (cubicScheme a)) =
      (PrimeSpectrum.basicOpen (cubicRatio a 1 2) : Set (PrimeSpectrum (cubicChartRing a 1))) :=
    congrArg (fun U : (Spec (.of (cubicChartRing a 1))).Opens => U.1) hopen
  have hd : Dense ((cubicChartι a 1) ⁻¹' (Z : Set (cubicScheme a))) := by
    rw [hopen']
    exact dense_basicOpen_of_regular _ (yChart_z_regular a)
  have hY : (Y : Set (cubicScheme a)) ⊆ closure (Z : Set (cubicScheme a)) := by
    rw [show Y = (cubicChartι a 1).opensRange from (cubicChart_range a 1).symm]
    change Set.range (cubicChartι a 1) ⊆ _
    rintro _ ⟨x, rfl⟩
    change x ∈ (cubicChartι a 1) ⁻¹' closure (Z : Set (cubicScheme a))
    rw [(cubicChartι a 1).isOpenMap.preimage_closure_eq_closure_preimage
      (cubicChartι a 1).continuous]
    exact hd x
  have htop : closure (Z : Set (cubicScheme a)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ Y ⊔ Z := (cubicTwoChart_cover a).symm ▸ (show x ∈ (⊤ : (cubicScheme a).Opens) from trivial)
    exact hx.elim (fun hy => hY hy) (fun hz => subset_closure hz)
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set (cubicScheme a))
  rw [← htop]
  exact hZ.closure

end

section

open Polynomial

private theorem zEquation_natDegree {F : Type u} [Field F] (a : F) :
    (zEquation a).natDegree = 2 := by
  unfold zEquation
  rw [sub_eq_add_neg, add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · have h : (X + -C ((X : F[X]) ^ 3 + C a * X)).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp)
        (by rw [natDegree_neg, natDegree_C]; decide)
    simpa using h.trans_lt (show 1 < 2 by decide)

private theorem adjoinRoot_dim_le {F : Type u} [Field F] (p : F[X][X]) (hp : p ≠ 0) :
    ringKrullDim (AdjoinRoot p) ≤ 1 := by
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_iff_ne_zero.mpr hp)
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add] at h
  exact ENat.WithBot.add_le_add_one_right_iff.mp h

private theorem zChart_dim_ge {F : Type u} [Field F] (a : F) :
    1 ≤ topologicalKrullDim (Spec (.of (cubicChartRing a 2))) := by
  change 1 ≤ topologicalKrullDim (PrimeSpectrum (cubicChartRing a 2))
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, (zChartEquiv a).toRingEquiv.ringKrullDim]
  let p := zEquation a
  letI := AdjoinRoot.isDomain_of_prime (zEquation_irreducible a).prime
  let ev : AdjoinRoot p →+* F := AdjoinRoot.lift (constantCoeff : F[X] →+* F) 0 (by
    change (zEquation a).eval₂ (constantCoeff : F[X] →+* F) 0 = 0
    simp [zEquation, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C])
  have hdeg : p.degree ≠ 0 := by
    rw [degree_eq_natDegree (zEquation_monic a).ne_zero, zEquation_natDegree]
    decide
  let q : PrimeSpectrum (AdjoinRoot p) := ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩
  change 1 ≤ Order.krullDim (PrimeSpectrum (AdjoinRoot p))
  refine Order.one_le_krullDim_iff.mpr ⟨⟨⊥, Ideal.isPrime_bot⟩, q, lt_of_le_of_ne bot_le ?_⟩
  intro hq
  have hx : AdjoinRoot.of p X ∈ RingHom.ker ev := by
    rw [RingHom.mem_ker]
    simp [ev, AdjoinRoot.lift_of]
  have hz : AdjoinRoot.of p X = 0 := by
    have hb : (⊥ : Ideal (AdjoinRoot p)) = RingHom.ker ev := congrArg PrimeSpectrum.asIdeal hq
    exact Ideal.mem_bot.mp (by rw [hb]; exact hx)
  exact X_ne_zero ((map_eq_zero_iff _ (AdjoinRoot.of.injective_of_degree_ne_zero hdeg)).mp hz)

private theorem cubicChart_dim_le {F : Type u} [Field F] (a : F) (i : Bool) :
    topologicalKrullDim (Spec (.of (cubicChartRing a (chartIndex i)))) ≤ 1 := by
  change topologicalKrullDim (PrimeSpectrum (cubicChartRing a (chartIndex i))) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  cases i
  · change ringKrullDim (cubicChartRing a 2) ≤ 1
    rw [(zChartEquiv a).toRingEquiv.ringKrullDim]
    exact adjoinRoot_dim_le _ (zEquation_monic a).ne_zero
  · change ringKrullDim (cubicChartRing a 1) ≤ 1
    rw [(yChartEquiv a).toRingEquiv.ringKrullDim]
    apply adjoinRoot_dim_le
    intro h
    have h' := congrArg (fun q : F[X][X] => q.coeff 0) h
    rw [yEquation_constant, coeff_zero, neg_eq_zero] at h'
    exact pow_ne_zero _ X_ne_zero h'

private theorem cubic_dimension {F : Type u} [Field F] (a : F) :
    topologicalKrullDim (cubicScheme a) = 1 := by
  apply le_antisymm
  · change Order.krullDim (TopologicalSpace.IrreducibleCloseds (cubicScheme a)) ≤ 1
    rw [Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro W
    obtain ⟨x, hx⟩ := W.isIrreducible.nonempty
    let i := (cubicCover a).idx x
    let j := cubicChartι a (chartIndex i)
    have hin : x ∈ Set.range j := (cubicCover a).covers x
    have hj : Topology.IsOpenEmbedding j := j.isOpenEmbedding
    have hne : (j ⁻¹' (W : Set (cubicScheme a))).Nonempty := by
      obtain ⟨y, hy⟩ := hin
      refine ⟨y, ?_⟩
      change j y ∈ (W : Set _)
      rwa [hy]
    let e := TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding j hj
    let Z := e.symm ⟨W, hne⟩
    have he : TopologicalSpace.IrreducibleCloseds.map j hj.continuous Z = W :=
      congrArg Subtype.val (e.apply_symm_apply ⟨W, hne⟩)
    rw [← he, hj.coheight_map Z]
    exact (Order.coheight_le_krullDim Z).trans (cubicChart_dim_le a i)
  · exact (zChart_dim_ge a).trans (cubicChartι a 2).isOpenEmbedding.isInducing.topologicalKrullDim_le

end

private theorem cubic_geometricallyConnected {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    GeometricallyConnected (cubicStructure a) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  let f : R →+* K := φ.hom
  letI := cubic_irreducibleSpace (f a)
  exact (cubicMap_isPullback f a).isoPullback.hom.homeomorph.connectedSpace_iff.mp inferInstance


private def cubicEvalSections {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {a : R}
    (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) :
    cubicRing a →+* Γ(Spec (.of B), ⊤) :=
  (Scheme.ΓSpecIso (.of B)).inv.hom.comp (cubicEval v hv)

private theorem cubicEval_coord {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {a : R}
    (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) (i : Fin 3) :
    cubicEval v hv (cubicCoord a i) = v i :=
  MvPolynomial.aeval_X v i

private theorem cubicEval_map_irrelevant {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0)
    (hgen : Ideal.span (Set.range v) = ⊤) :
    (HomogeneousIdeal.irrelevant (cubicGrading a)).toIdeal.map (cubicEvalSections v hv) = ⊤ := by
  have h : (HomogeneousIdeal.irrelevant (cubicGrading a)).toIdeal.map (cubicEval v hv) = ⊤ := by
    apply top_unique
    rw [← hgen, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← cubicEval_coord v hv i]
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < 1) (cubicCoord_mem a i))
  rw [cubicEvalSections, ← Ideal.map_map, h, Ideal.map_top]

private def cubicPoint {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {a : R}
    (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0)
    (hgen : Ideal.span (Set.range v) = ⊤) : Spec (.of B) ⟶ cubicScheme a :=
  Proj.fromOfGlobalSections (cubicGrading a) (cubicEvalSections v hv)
    (cubicEval_map_irrelevant v hv hgen)

private theorem cubicPoint_preimage_chart {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0)
    (hgen : Ideal.span (Set.range v) = ⊤) (k : Fin 3) :
    cubicPoint v hv hgen ⁻¹ᵁ (cubicChartι a k).opensRange = PrimeSpectrum.basicOpen (v k) := by
  rw [cubicChart_range]
  change (Proj.fromOfGlobalSections (cubicGrading a) (cubicEvalSections v hv)
    (cubicEval_map_irrelevant v hv hgen)) ⁻¹ᵁ
      Proj.basicOpen (cubicGrading a) (cubicCoord a k) = _
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _
    (by decide : 0 < 1) (cubicCoord_mem a k)]
  change (Spec (.of B)).basicOpen ((Scheme.ΓSpecIso (.of B)).inv.hom
    (cubicEval v hv (cubicCoord a k))) = _
  rw [cubicEval_coord]
  exact basicOpen_eq_of_affine (R := CommRingCat.of B) (v k)

private theorem cubicPoint_structure {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0)
    (hgen : Ideal.span (Set.range v) = ⊤) :
    cubicPoint v hv hgen ≫ cubicStructure a =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  change Proj.fromOfGlobalSections (cubicGrading a) (cubicEvalSections v hv) _ ≫
    (Proj.toSpecZero (cubicGrading a) ≫ Spec.map (CommRingCat.ofHom (cubicConstants a))) = _
  rw [← Category.assoc, Proj.fromOfGlobalSections_toSpecZero, Category.assoc, ← Spec.map_comp]
  have h : (CommRingCat.ofHom (cubicConstants a)) ≫
      CommRingCat.ofHom ((cubicEvalSections v hv).comp (algebraMap _ _)) =
      CommRingCat.ofHom (algebraMap R B) ≫ (Scheme.ΓSpecIso (.of B)).inv := by
    apply CommRingCat.hom_ext
    ext x
    change (Scheme.ΓSpecIso (.of B)).inv.hom (MvPolynomial.aeval v (MvPolynomial.C x)) =
      (Scheme.ΓSpecIso (.of B)).inv.hom (algebraMap R B x)
    rw [MvPolynomial.aeval_C]
  rw [h, Spec.map_comp, ← Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.id_comp]

private theorem cubicInfinityChart_eq {R : Type u} [CommRing R] (a : R) :
    cubicInfinityChart a =
      cubicChartEval 1 (fun i => if i = 1 then 1 else 0) (by simp)
        (show MvPolynomial.aeval (fun i => if i = 1 then 1 else 0 : Fin 3 → R) (cubic a) = 0
          by simp [cubic]) := by
  unfold cubicInfinityChart cubicChartEval
  congr 1

private theorem cubicInfinity_structure {R : Type u} [CommRing R] (a : R) :
    cubicInfinity a ≫ cubicStructure a = 𝟙 (Spec (.of R)) := by
  change (Spec.map (CommRingCat.ofHom (cubicInfinityChart a)) ≫ cubicChartι a 1) ≫
    cubicStructure a = _
  rw [Category.assoc, cubicChart_structure, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  ext z
  change cubicInfinityChart a (chartAlgebraMap a 1 z) = z
  rw [cubicInfinityChart_eq]
  exact cubicChartEval_constants _ _ _ _ z

private theorem cubicInfinity_constants {R : Type u} [CommRing R] (a x : R) :
    cubicInfinityChart a (chartAlgebraMap a 1 x) = x := by
  rw [cubicInfinityChart_eq]
  exact cubicChartEval_constants _ _ _ _ x

private theorem cubicInfinity_ratio {R : Type u} [CommRing R] (a : R) (i : Fin 3) :
    cubicInfinityChart a (cubicRatio a 1 i) = if i = 1 then 1 else 0 := by
  rw [cubicInfinityChart_eq]
  exact cubicChartEval_ratio _ _ _ _ i

private theorem cubicInfinity_map {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R) :
    cubicInfinity (f a) ≫ cubicMap f a =
      Spec.map (CommRingCat.ofHom f) ≫ cubicInfinity a := by
  change (Spec.map (CommRingCat.ofHom (cubicInfinityChart (f a))) ≫ cubicChartι (f a) 1) ≫
    cubicMap f a = Spec.map (CommRingCat.ofHom f) ≫
      Spec.map (CommRingCat.ofHom (cubicInfinityChart a)) ≫ cubicChartι a 1
  rw [Category.assoc, cubicChartMap_comm, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply cubicChart_ext
  · intro x
    change cubicInfinityChart (f a) (cubicChartMap f a 1 (chartAlgebraMap a 1 x)) =
      f (cubicInfinityChart a (chartAlgebraMap a 1 x))
    rw [cubicChartMap_constant, cubicInfinity_constants, cubicInfinity_constants]
  · intro i
    change cubicInfinityChart (f a) (cubicChartMap f a 1 (cubicRatio a 1 i)) =
      f (cubicInfinityChart a (cubicRatio a 1 i))
    rw [cubicChartMap_ratio, cubicInfinity_ratio, cubicInfinity_ratio]
    split <;> simp


namespace Addition

open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective

private theorem triple_ext {A : Type u} {P Q : Fin 3 → A}
    (h₀ : P 0 = Q 0) (h₁ : P 1 = Q 1) (h₂ : P 2 = Q 2) : P = Q := by
  rw [← fin3_def P, ← fin3_def Q, h₀, h₁, h₂]

private theorem triple_two {A : Type u} (x y z : A) : ![x,y,z] (2 : Fin 3) = z := rfl

private def equation {R : Type u} [CommRing R] (a : R) : WeierstrassCurve.Projective R :=
  ⟨0, 0, 1, a, 0⟩

private def cubicAddSecond {R : Type u} [CommRing R] (a : R) (P Q : Fin 3 → R) :
    Fin 3 → R :=
  let x := P 0
  let y := P 1
  let z := P 2
  let b := Q 0
  let c := Q 1
  let e := Q 2
  ![(a ^ 2 * c * e * z ^ 2 + a ^ 2 * e ^ 2 * y * z + a ^ 2 * e ^ 2 * z ^ 2 + a * b ^ 2 * y * z + a * b ^ 2 * z ^ 2 + a * c * e * x ^ 2 + b * c * y ^ 2 + b * e * y ^ 2 + b * e * z ^ 2 + c ^ 2 * x * y + e ^ 2 * x * y + e ^ 2 * x * z),
    (a ^ 3 * e ^ 2 * z ^ 2 + a ^ 2 * b ^ 2 * z ^ 2 + a ^ 2 * e ^ 2 * x ^ 2 + a * b ^ 2 * x ^ 2 + a * e ^ 2 * x * y + a * e ^ 2 * x * z + b ^ 2 * x * y + b * e * x ^ 2 + c ^ 2 * y ^ 2 + c * e * y ^ 2 + e ^ 2 * y * z + e ^ 2 * z ^ 2),
    (a * b * c * z ^ 2 + a * e ^ 2 * x * y + a * e ^ 2 * x * z + b ^ 2 * x * y + b ^ 2 * x * z + b * c * x ^ 2 + c ^ 2 * y * z + c * e * y ^ 2 + c * e * z ^ 2 + e ^ 2 * y ^ 2 + e ^ 2 * z ^ 2)]

private def cubicAddFirst {R : Type u} [CommRing R] (a : R) (P Q : Fin 3 → R) :
    Fin 3 → R :=
  let x := P 0
  let y := P 1
  let z := P 2
  let b := Q 0
  let c := Q 1
  let e := Q 2
  let d := x * e + b * z
  let h := y * e + c * z
  let k := x * c + b * y
  ![k * (h + z * e) + d * (y * c + h) + a * d ^ 2,
    x * b * (k + d) + y * c * h + a * (k * z * e + d * h) + h * z * e + a * d * z * e,
    x * b * d + h ^ 2 + h * z * e + a * d * z * e]

private theorem cubicAddFirst_eq {R : Type u} [CommRing R] [CharP R 2] (a : R)
    (P Q : Fin 3 → R) : cubicAddFirst a P Q = (equation a).addXYZ P Q := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero _ 2
  have h₃ : (3 : R) = 1 := by linear_combination h₂
  have hn (r : R) : -r = r := by linear_combination -r * h₂
  have h₄ : (4 : R) = 0 := by linear_combination 2 * h₂
  apply triple_ext <;>
    simp only [cubicAddFirst, addXYZ_X, addXYZ_Y, addXYZ_Z, addX, addY, addZ, negY_eq,
      negAddY, equation, zero_mul, mul_zero, add_zero, sub_zero, zero_add, zero_sub, mul_one,
      one_mul, h₂, h₃, hn, Matrix.cons_val_zero, Matrix.cons_val_one, triple_two]
  all_goals ring_nf
  all_goals simp only [h₂, h₄, mul_zero, zero_mul, add_zero, zero_add, sub_eq_add_neg, hn]
  all_goals ring

private theorem cubicAddSecond_smul_right {R : Type u} [CommRing R] (a : R)
    (P Q : Fin 3 → R) (v : R) :
    cubicAddSecond a P (v • Q) = v ^ 2 • cubicAddSecond a P Q := by
  apply triple_ext <;> simp [cubicAddSecond, Pi.smul_apply, smul_eq_mul, triple_two] <;> ring

private theorem cubicAddSecond_smul_left {R : Type u} [CommRing R] (a : R)
    (P Q : Fin 3 → R) (v : R) :
    cubicAddSecond a (v • P) Q = v ^ 2 • cubicAddSecond a P Q := by
  apply triple_ext <;> simp [cubicAddSecond, Pi.smul_apply, smul_eq_mul, triple_two] <;> ring

private theorem cubicAddSecond_diagonal_explicit {R : Type u} [CommRing R] [CharP R 2]
    (a x y z : R) (hP : y ^ 2 * z + y * z ^ 2 = x ^ 3 + a * x * z ^ 2) :
    cubicAddSecond a ![x,y,z] ![x,y,z] =
      ![x ^ 4 + a ^ 2 * z ^ 4, y ^ 4 + a * x ^ 4 + a ^ 3 * z ^ 4 + z ^ 4, z ^ 4] := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero _ 2
  apply triple_ext <;> simp only [cubicAddSecond, Matrix.cons_val_zero, Matrix.cons_val_one,
    triple_two]
  · linear_combination x * hP + (a ^ 2 * y * z ^ 3 + a * x ^ 2 * y * z + a * x ^ 2 * z ^ 2 + x * y ^ 3 + x * z ^ 3) * h₂
  · linear_combination (y + z) * hP + (a ^ 2 * x ^ 2 * z ^ 2 + a * x * y * z ^ 2 + a * x * z ^ 3 + x ^ 3 * y + x ^ 3 * z - y ^ 2 * z ^ 2) * h₂
  · linear_combination z * hP + (a * x * y * z ^ 2 + a * x * z ^ 3 + x ^ 3 * y + x ^ 3 * z + y ^ 3 * z) * h₂

private theorem cubicAddSecond_diagonal {R : Type u} [CommRing R] [CharP R 2]
    (a : R) (P : Fin 3 → R) (hP : (equation a).Equation P) :
    cubicAddSecond a P P = (equation a).dblXYZ P := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero _ 2
  have h₃ : (3 : R) = 1 := by linear_combination h₂
  have h₄ : (4 : R) = 0 := by linear_combination 2 * h₂
  have h₆ : (6 : R) = 0 := by linear_combination 3 * h₂
  have h₈ : (8 : R) = 0 := by linear_combination 4 * h₂
  have h₉ : (9 : R) = 1 := by linear_combination 4 * h₂
  have h₁₂ : (12 : R) = 0 := by linear_combination 6 * h₂
  have hn (r : R) : -r = r := by linear_combination -r * h₂
  have hp : P 1 ^ 2 * P 2 + P 1 * P 2 ^ 2 = P 0 ^ 3 + a * P 0 * P 2 ^ 2 := by
    simpa [equation_iff, equation, sub_eq_zero] using hP
  nth_rw 1 2 [← fin3_def P]
  rw [cubicAddSecond_diagonal_explicit a _ _ _ hp]
  apply triple_ext <;>
    simp only [dblXYZ_X, dblXYZ_Y, dblXYZ_Z, dblY, dblX, dblZ, negY_eq, negY, negDblY,
      equation, zero_mul, mul_zero, add_zero, sub_zero, zero_add, zero_sub, mul_one,
      one_mul, zero_pow (by decide : 2 ≠ 0), one_pow, h₂, h₃, h₄, h₆, h₈, h₉, h₁₂, hn,
      Matrix.cons_val_zero, Matrix.cons_val_one, triple_two]
  all_goals try ring
  all_goals linear_combination (norm := (ring_nf; simp [h₂, h₄, h₆, h₈, h₁₂, sub_eq_add_neg, hn]; try ring)) (P 1 + P 2 + a * P 0) * hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cubicAdd_cross_01 {R : Type u} [CommRing R] [CharP R 2]
    (a x y z b c e : R)
    (hP : y ^ 2 * z + y * z ^ 2 = x ^ 3 + a * x * z ^ 2)
    (hQ : c ^ 2 * e + c * e ^ 2 = b ^ 3 + a * b * e ^ 2) :
    cubicAddFirst a ![x,y,z] ![b,c,e] 0 * cubicAddSecond a ![x,y,z] ![b,c,e] 1 =
      cubicAddFirst a ![x,y,z] ![b,c,e] 1 * cubicAddSecond a ![x,y,z] ![b,c,e] 0 := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero _ 2
  simp only [cubicAddFirst, cubicAddSecond, Matrix.cons_val_zero, Matrix.cons_val_one,
    triple_two]
  linear_combination (a ^ 3 * e ^ 4 * x + a ^ 2 * b ^ 2 * e ^ 2 * x + a ^ 2 * c ^ 2 * e ^ 2 * z + a ^ 2 * c * e ^ 3 * y + a ^ 2 * c * e ^ 3 * z + a ^ 2 * e ^ 4 * z + a * b ^ 2 * c ^ 2 * z + a * b ^ 2 * c * e * y + a * b ^ 2 * c * e * z + a * b * c ^ 2 * e * x + a * b * c * e ^ 2 * x + a * b * e ^ 3 * x + b * c ^ 3 * y + b * c ^ 2 * e * y + b * c ^ 2 * e * z + b * c * e ^ 2 * y + b * c * e ^ 2 * z + b * e ^ 3 * z) * hP + (a ^ 3 * b * z ^ 4 + a ^ 2 * b * x ^ 2 * z ^ 2 + a ^ 2 * c * y * z ^ 3 + a ^ 2 * e * y ^ 2 * z ^ 2 + a ^ 2 * e * y * z ^ 3 + a ^ 2 * e * z ^ 4 + a * b * x * y ^ 2 * z + a * b * x * y * z ^ 2 + a * b * x * z ^ 3 + a * c * x ^ 2 * y * z + a * e * x ^ 2 * y ^ 2 + a * e * x ^ 2 * y * z + c * x * y ^ 3 + c * x * y ^ 2 * z + c * x * y * z ^ 2 + e * x * y ^ 2 * z + e * x * y * z ^ 2 + e * x * z ^ 3) * hQ + (a ^ 4 * b ^ 2 * e ^ 2 * z ^ 4 + a ^ 4 * b * e ^ 3 * x * z ^ 3 + a ^ 4 * e ^ 4 * x ^ 2 * z ^ 2 + a ^ 3 * b ^ 4 * z ^ 4 + a ^ 3 * b ^ 3 * e * x * z ^ 3 + 2 * a ^ 3 * b ^ 2 * e ^ 2 * x ^ 2 * z ^ 2 - a ^ 3 * b * c ^ 2 * e * z ^ 4 - a ^ 3 * b * c * e ^ 2 * z ^ 4 + a ^ 3 * b * e ^ 3 * x ^ 3 * z + a ^ 3 * e ^ 4 * x ^ 4 - a ^ 3 * e ^ 4 * x * y ^ 2 * z - a ^ 3 * e ^ 4 * x * y * z ^ 2 + a ^ 2 * b ^ 4 * x ^ 2 * z ^ 2 + a ^ 2 * b ^ 3 * c * y * z ^ 3 + a ^ 2 * b ^ 3 * e * x ^ 3 * z + a ^ 2 * b ^ 2 * c ^ 2 * x * z ^ 3 + a ^ 2 * b ^ 2 * e ^ 2 * x ^ 4 - a ^ 2 * b ^ 2 * e ^ 2 * x * y ^ 2 * z - a ^ 2 * b ^ 2 * e ^ 2 * x * y * z ^ 2 - a ^ 2 * b * c ^ 2 * e * x ^ 2 * z ^ 2 - a ^ 2 * b * c * e ^ 2 * x ^ 2 * z ^ 2 + a ^ 2 * b * e ^ 3 * x ^ 2 * y ^ 2 + 2 * a ^ 2 * b * e ^ 3 * x ^ 2 * y * z + a ^ 2 * b * e ^ 3 * x ^ 2 * z ^ 2 - a ^ 2 * c ^ 3 * e * y * z ^ 3 - 2 * a ^ 2 * c ^ 2 * e ^ 2 * y ^ 2 * z ^ 2 - 2 * a ^ 2 * c ^ 2 * e ^ 2 * y * z ^ 3 - a ^ 2 * c ^ 2 * e ^ 2 * z ^ 4 + a ^ 2 * c * e ^ 3 * x ^ 3 * y + a ^ 2 * c * e ^ 3 * x ^ 3 * z - a ^ 2 * c * e ^ 3 * y ^ 3 * z - 2 * a ^ 2 * c * e ^ 3 * y ^ 2 * z ^ 2 - 2 * a ^ 2 * c * e ^ 3 * y * z ^ 3 - a ^ 2 * c * e ^ 3 * z ^ 4 + a ^ 2 * e ^ 4 * x ^ 3 * y + a ^ 2 * e ^ 4 * x ^ 3 * z - a ^ 2 * e ^ 4 * y ^ 2 * z ^ 2 - a ^ 2 * e ^ 4 * y * z ^ 3 + a * b ^ 3 * c * x ^ 2 * y * z + a * b ^ 3 * e * x ^ 2 * y ^ 2 + 2 * a * b ^ 3 * e * x ^ 2 * y * z + a * b ^ 2 * c ^ 2 * x ^ 3 * z - a * b ^ 2 * c ^ 2 * y ^ 2 * z ^ 2 - a * b ^ 2 * c ^ 2 * y * z ^ 3 + a * b ^ 2 * c * e * x ^ 3 * y + a * b ^ 2 * c * e * x ^ 3 * z - 2 * a * b ^ 2 * c * e * y ^ 3 * z - 2 * a * b ^ 2 * c * e * y ^ 2 * z ^ 2 - a * b ^ 2 * c * e * y * z ^ 3 - a * b ^ 2 * c * e * z ^ 4 + a * b ^ 2 * e ^ 2 * x ^ 3 * y + a * b ^ 2 * e ^ 2 * x ^ 3 * z - a * b ^ 2 * e ^ 2 * y ^ 3 * z - a * b ^ 2 * e ^ 2 * y ^ 2 * z ^ 2 - a * b ^ 2 * e ^ 2 * y * z ^ 3 - 2 * a * b * c ^ 2 * e * x * y ^ 2 * z - a * b * c ^ 2 * e * x * y * z ^ 2 + a * b * c * e ^ 2 * x * y * z ^ 2 - a * b * c * e ^ 2 * x * z ^ 3 + a * b * e ^ 3 * x ^ 4 + a * b * e ^ 3 * x * z ^ 3 - 2 * a * c ^ 3 * e * x ^ 2 * y * z - a * c ^ 2 * e ^ 2 * x ^ 2 * y ^ 2 - a * c ^ 2 * e ^ 2 * x ^ 2 * y * z + a * c * e ^ 3 * x ^ 2 * y ^ 2 + b ^ 3 * c * x * y ^ 2 * z + b ^ 3 * c * x * y * z ^ 2 + b ^ 3 * e * x * y ^ 2 * z - b ^ 2 * c ^ 2 * x ^ 2 * y ^ 2 + 2 * b ^ 2 * c * e * x ^ 2 * y * z - b ^ 2 * e ^ 2 * x ^ 2 * z ^ 2 + b * c ^ 2 * e * x ^ 3 * z + b * c ^ 2 * e * y ^ 3 * z - b * c ^ 2 * e * y ^ 2 * z ^ 2 - b * c ^ 2 * e * y * z ^ 3 + b * c * e ^ 2 * x ^ 3 * y + b * c * e ^ 2 * x ^ 3 * z - b * c * e ^ 2 * y ^ 2 * z ^ 2 + b * c * e ^ 2 * y * z ^ 3 + b * e ^ 3 * y ^ 2 * z ^ 2 + c ^ 3 * e * x * y ^ 2 * z - c ^ 3 * e * x * y * z ^ 2 + c ^ 2 * e ^ 2 * x * y ^ 3 - c ^ 2 * e ^ 2 * x * y ^ 2 * z - c ^ 2 * e ^ 2 * x * y * z ^ 2 + c * e ^ 3 * x * y * z ^ 2) * h₂

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cubicAdd_cross_02 {R : Type u} [CommRing R] [CharP R 2]
    (a x y z b c e : R)
    (hP : y ^ 2 * z + y * z ^ 2 = x ^ 3 + a * x * z ^ 2)
    (hQ : c ^ 2 * e + c * e ^ 2 = b ^ 3 + a * b * e ^ 2) :
    cubicAddFirst a ![x,y,z] ![b,c,e] 0 * cubicAddSecond a ![x,y,z] ![b,c,e] 2 =
      cubicAddFirst a ![x,y,z] ![b,c,e] 2 * cubicAddSecond a ![x,y,z] ![b,c,e] 0 := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero _ 2
  simp only [cubicAddFirst, cubicAddSecond, Matrix.cons_val_zero, Matrix.cons_val_one,
    triple_two]
  linear_combination (a ^ 2 * c * e ^ 3 * z + a ^ 2 * e ^ 4 * y + a ^ 2 * e ^ 4 * z + a * b ^ 2 * c * e * z + a * b ^ 2 * e ^ 2 * y + a * b ^ 2 * e ^ 2 * z + b * c ^ 3 * z + b * c ^ 2 * e * y + b * c * e ^ 2 * y + b * e ^ 3 * y + b * e ^ 3 * z) * hP + (a ^ 2 * c * z ^ 4 + a ^ 2 * e * y * z ^ 3 + a ^ 2 * e * z ^ 4 + a * c * x ^ 2 * z ^ 2 + a * e * x ^ 2 * y * z + a * e * x ^ 2 * z ^ 2 + c * x * y ^ 2 * z + c * x * y * z ^ 2 + c * x * z ^ 3 + e * x * y ^ 3 + e * x * z ^ 3) * hQ + (a ^ 2 * b ^ 3 * c * z ^ 4 + a ^ 2 * b ^ 2 * c * e * x * z ^ 3 + a ^ 2 * b * e ^ 3 * x ^ 2 * y * z + a ^ 2 * b * e ^ 3 * x ^ 2 * z ^ 2 - a ^ 2 * c ^ 3 * e * z ^ 4 - 2 * a ^ 2 * c ^ 2 * e ^ 2 * y * z ^ 3 - 2 * a ^ 2 * c ^ 2 * e ^ 2 * z ^ 4 - 2 * a ^ 2 * c * e ^ 3 * y ^ 2 * z ^ 2 - 3 * a ^ 2 * c * e ^ 3 * y * z ^ 3 - a ^ 2 * c * e ^ 3 * z ^ 4 + a ^ 2 * e ^ 4 * x ^ 3 * y + a ^ 2 * e ^ 4 * x ^ 3 * z - a ^ 2 * e ^ 4 * y ^ 3 * z - 2 * a ^ 2 * e ^ 4 * y ^ 2 * z ^ 2 - a ^ 2 * e ^ 4 * y * z ^ 3 + a * b ^ 3 * c * x ^ 2 * z ^ 2 + a * b ^ 3 * e * x ^ 2 * y * z + a * b ^ 3 * e * x ^ 2 * z ^ 2 + a * b ^ 2 * c ^ 2 * y * z ^ 3 + a * b ^ 2 * c * e * x ^ 3 * z - a * b ^ 2 * c * e * y ^ 2 * z ^ 2 - a * b ^ 2 * c * e * y * z ^ 3 + a * b ^ 2 * e ^ 2 * x ^ 3 * y + a * b ^ 2 * e ^ 2 * x ^ 3 * z - a * b ^ 2 * e ^ 2 * y ^ 3 * z - 2 * a * b ^ 2 * e ^ 2 * y ^ 2 * z ^ 2 - a * b ^ 2 * e ^ 2 * y * z ^ 3 + a * b * c ^ 3 * x * z ^ 3 + 2 * a * b * c ^ 2 * e * x * y * z ^ 2 + a * b * c ^ 2 * e * x * z ^ 3 + 2 * a * b * c * e ^ 2 * x * y ^ 2 * z + 3 * a * b * c * e ^ 2 * x * y * z ^ 2 + 2 * a * b * c * e ^ 2 * x * z ^ 3 + a * b * e ^ 3 * x * y ^ 3 + 2 * a * b * e ^ 3 * x * y ^ 2 * z + a * b * e ^ 3 * x * y * z ^ 2 + a * b * e ^ 3 * x * z ^ 3 - a * c ^ 3 * e * x ^ 2 * z ^ 2 - a * c ^ 2 * e ^ 2 * x ^ 2 * y * z - a * c ^ 2 * e ^ 2 * x ^ 2 * z ^ 2 + a * c * e ^ 3 * x ^ 2 * y ^ 2 + a * c * e ^ 3 * x ^ 2 * y * z + a * c * e ^ 3 * x ^ 2 * z ^ 2 + a * e ^ 4 * x ^ 2 * y ^ 2 + b ^ 3 * c * x * y ^ 2 * z + 2 * b ^ 3 * c * x * y * z ^ 2 + b ^ 3 * c * x * z ^ 3 + b ^ 3 * e * x * y ^ 3 + b ^ 3 * e * x * y ^ 2 * z + b ^ 3 * e * x * y * z ^ 2 + b ^ 2 * c ^ 2 * x ^ 2 * y * z + b ^ 2 * c ^ 2 * x ^ 2 * z ^ 2 + b ^ 2 * c * e * x ^ 2 * y ^ 2 + 3 * b ^ 2 * c * e * x ^ 2 * y * z + b ^ 2 * c * e * x ^ 2 * z ^ 2 - b ^ 2 * e ^ 2 * x ^ 2 * z ^ 2 + b * c ^ 3 * x ^ 3 * z + b * c ^ 2 * e * x ^ 3 * y + b * c ^ 2 * e * x ^ 3 * z + b * c ^ 2 * e * y * z ^ 3 + b * c * e ^ 2 * x ^ 3 * y + b * c * e ^ 2 * y * z ^ 3 - b * e ^ 3 * y ^ 2 * z ^ 2 + c ^ 2 * e ^ 2 * x * y ^ 2 * z + c * e ^ 3 * x * y ^ 3 - e ^ 4 * x * y ^ 2 * z) * h₂

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cubicAdd_cross_12 {R : Type u} [CommRing R] [CharP R 2]
    (a x y z b c e : R)
    (hP : y ^ 2 * z + y * z ^ 2 = x ^ 3 + a * x * z ^ 2)
    (hQ : c ^ 2 * e + c * e ^ 2 = b ^ 3 + a * b * e ^ 2) :
    cubicAddFirst a ![x,y,z] ![b,c,e] 1 * cubicAddSecond a ![x,y,z] ![b,c,e] 2 =
      cubicAddFirst a ![x,y,z] ![b,c,e] 2 * cubicAddSecond a ![x,y,z] ![b,c,e] 1 := by
  have h₂ : (2 : R) = 0 := CharP.cast_eq_zero _ 2
  simp only [cubicAddFirst, cubicAddSecond, Matrix.cons_val_zero, Matrix.cons_val_one,
    triple_two]
  linear_combination (a ^ 3 * e ^ 4 * z + a ^ 2 * b * e ^ 3 * x + a * b ^ 4 * z + a * b ^ 3 * e * x + a * b * e ^ 3 * z + b ^ 2 * c ^ 2 * x + b ^ 2 * c * e * x + b ^ 2 * e ^ 2 * x) * hP + (a ^ 3 * e * z ^ 4 + a ^ 2 * e * x ^ 2 * z ^ 2 + a * b * y ^ 2 * z ^ 2 + a * b * y * z ^ 3 + a * e * x * y ^ 2 * z + a * e * x * y * z ^ 2 + a * e * x * z ^ 3 + b * x ^ 2 * y ^ 2 + b * x ^ 2 * y * z + b * x ^ 2 * z ^ 2) * hQ + (-a ^ 3 * b ^ 2 * e ^ 2 * x * z ^ 3 - a ^ 3 * c ^ 2 * e ^ 2 * z ^ 4 - a ^ 3 * c * e ^ 3 * y * z ^ 3 - a ^ 3 * c * e ^ 3 * z ^ 4 - a ^ 3 * e ^ 4 * y ^ 2 * z ^ 2 - a ^ 3 * e ^ 4 * y * z ^ 3 - a ^ 2 * b ^ 2 * e ^ 2 * x ^ 3 * z + a ^ 2 * b * c ^ 2 * e * x * z ^ 3 + a ^ 2 * b * c * e ^ 2 * x * y * z ^ 2 + a ^ 2 * b * c * e ^ 2 * x * z ^ 3 + a ^ 2 * b * e ^ 3 * x * y ^ 2 * z + a ^ 2 * b * e ^ 3 * x * y * z ^ 2 + a ^ 2 * b * e ^ 3 * x * z ^ 3 - a ^ 2 * c ^ 2 * e ^ 2 * x ^ 2 * z ^ 2 + a * b ^ 3 * c * x * y * z ^ 2 + a * b ^ 3 * c * x * z ^ 3 + a * b ^ 3 * e * x * y ^ 2 * z + a * b ^ 3 * e * x * y * z ^ 2 + a * b ^ 3 * e * x * z ^ 3 + a * b ^ 2 * c ^ 2 * x ^ 2 * z ^ 2 + a * b ^ 2 * c * e * x ^ 2 * y * z + 2 * a * b ^ 2 * c * e * x ^ 2 * z ^ 2 + a * b ^ 2 * e ^ 2 * x ^ 2 * y ^ 2 + a * b ^ 2 * e ^ 2 * x ^ 2 * y * z + a * b ^ 2 * e ^ 2 * x ^ 2 * z ^ 2 + a * b * c ^ 3 * y * z ^ 3 + a * b * c ^ 2 * e * x ^ 3 * z + a * b * c ^ 2 * e * y ^ 2 * z ^ 2 + a * b * c ^ 2 * e * z ^ 4 + a * b * c * e ^ 2 * x ^ 3 * y + a * b * c * e ^ 2 * x ^ 3 * z + a * b * c * e ^ 2 * y ^ 3 * z + a * b * c * e ^ 2 * y * z ^ 3 + a * b * c * e ^ 2 * z ^ 4 + a * b * e ^ 3 * y ^ 3 * z + a * c ^ 3 * e * x * y * z ^ 2 + a * c ^ 2 * e ^ 2 * x * y ^ 2 * z + a * c * e ^ 3 * x * y ^ 3 - a * c * e ^ 3 * x * y * z ^ 2 + a * c * e ^ 3 * x * z ^ 3 + b ^ 4 * x ^ 2 * y ^ 2 + b ^ 4 * x ^ 2 * y * z + b ^ 4 * x ^ 2 * z ^ 2 + b ^ 3 * c * x ^ 3 * y + b ^ 3 * c * x ^ 3 * z + b ^ 2 * c ^ 2 * x ^ 4 + b ^ 2 * c * e * x ^ 4 + b ^ 2 * c * e * x * y ^ 3 - b ^ 2 * c * e * x * y ^ 2 * z + b ^ 2 * c * e * x * z ^ 3 + b * c ^ 3 * x ^ 2 * y * z - b * c * e ^ 2 * x ^ 2 * y * z - b * e ^ 3 * x ^ 2 * y * z - c ^ 3 * e * y ^ 2 * z ^ 2 + c ^ 3 * e * y * z ^ 3 - c ^ 2 * e ^ 2 * y ^ 3 * z + c ^ 2 * e ^ 2 * y ^ 2 * z ^ 2 - c * e ^ 3 * y * z ^ 3 - e ^ 4 * y ^ 2 * z ^ 2) * h₂


private theorem cubicAdd_equation_iff {R : Type u} [CommRing R] (a : R) (P : Fin 3 → R) :
    (equation a).Equation P ↔ P 1 ^ 2 * P 2 + P 1 * P 2 ^ 2 =
      P 0 ^ 3 + a * P 0 * P 2 ^ 2 := by
  simp only [equation_iff, equation, zero_mul, add_zero, zero_add, one_mul, sub_eq_zero]

private theorem cubicAdd_nonsingular {F : Type u} [Field F] [CharP F 2] (a : F)
    {P : Fin 3 → F} (hP : (equation a).Equation P) (hne : P ≠ 0) :
    (equation a).Nonsingular P := by
  have h₂ : (2 : F) = 0 := CharP.cast_eq_zero _ 2
  refine (nonsingular_iff P).mpr ⟨hP, ?_⟩
  by_cases hz : P 2 = 0
  · have hx := X_eq_zero_of_Z_eq_zero hP hz
    have hy : P 1 ≠ 0 := fun he => hne (triple_ext hx he hz)
    right
    right
    simpa only [equation, zero_mul, mul_zero, add_zero, sub_zero, h₂] using
      pow_ne_zero 2 hy
  · right
    left
    simpa only [equation, h₂, zero_mul, zero_add, one_mul] using pow_ne_zero 2 hz

private theorem cubicAdd_nonzero {F : Type u} [Field F] (a : F) {P : Fin 3 → F}
    (h : (equation a).Nonsingular P) : P ≠ 0 := by
  rintro rfl
  simpa [nonsingular_iff, Pi.zero_apply] using h

private theorem cubicAdd_cross {R : Type u} [CommRing R] [CharP R 2] (a : R)
    {P Q : Fin 3 → R} (hP : (equation a).Equation P) (hQ : (equation a).Equation Q)
    (i j : Fin 3) :
    cubicAddFirst a P Q i * cubicAddSecond a P Q j =
      cubicAddFirst a P Q j * cubicAddSecond a P Q i := by
  have hP' := (cubicAdd_equation_iff a P).mp hP
  have hQ' := (cubicAdd_equation_iff a Q).mp hQ
  have h01 := cubicAdd_cross_01 a _ _ _ _ _ _ hP' hQ'
  have h02 := cubicAdd_cross_02 a _ _ _ _ _ _ hP' hQ'
  have h12 := cubicAdd_cross_12 a _ _ _ _ _ _ hP' hQ'
  rw [fin3_def, fin3_def] at h01 h02 h12
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact h01
    | exact h02
    | exact h12
    | exact h01.symm
    | exact h02.symm
    | exact h12.symm

private theorem cubicAdd_equiv_from_cross {F : Type u} [Field F] {P Q : Fin 3 → F}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : ∀ i j, P i * Q j = P j * Q i) : P ≈ Q := by
  obtain ⟨i, hi⟩ : ∃ i, P i ≠ 0 := by
    by_contra! e
    exact hP (funext e)
  have hqi : Q i ≠ 0 := by
    intro hq
    apply hQ
    funext j
    have hj := h i j
    rw [hq, mul_zero] at hj
    exact (mul_eq_zero.mp hj).resolve_left hi
  refine ⟨Units.mk0 (P i / Q i) (div_ne_zero hi hqi), ?_⟩
  funext j
  change P i / Q i * Q j = P j
  rw [div_mul_eq_mul_div, div_eq_iff hqi, h i j]

private def cubicAddFormula {R : Type u} [CommRing R] (a : R) (P Q : Fin 3 → R) :
    Bool → Fin 3 → R
  | false => cubicAddFirst a P Q
  | true => cubicAddSecond a P Q

private theorem cubicAddFormula_map {R B : Type u} [CommRing R] [CommRing B]
    (f : R →+* B) (a : R) (P Q : Fin 3 → R) (b : Bool) (k : Fin 3) :
    f (cubicAddFormula a P Q b k) = cubicAddFormula (f a) (f ∘ P) (f ∘ Q) b k := by
  cases b <;> fin_cases k <;>
    simp [cubicAddFormula, cubicAddFirst, cubicAddSecond, triple_two, Function.comp_def]

private theorem cubicAddFormula_complete {F : Type u} [Field F] [CharP F 2] (a : F)
    {P Q : Fin 3 → F} (hP : (equation a).Nonsingular P) (hQ : (equation a).Nonsingular Q) :
    (∃ b, cubicAddFormula a P Q b ≠ 0) ∧
    ∀ b, cubicAddFormula a P Q b ≠ 0 →
      cubicAddFormula a P Q b ≈ (equation a).add P Q := by
  have h := nonsingular_add hP hQ
  by_cases he : P ≈ Q
  · rcases he with ⟨v, rfl⟩
    have hP' : (equation a).Equation (v • Q) := hP.1
    have hA : cubicAddFormula a (v • Q) Q false = 0 := by
      change cubicAddFirst a ((v : F) • Q) Q = 0
      have hs := addXYZ_smul (W' := equation a) Q Q (v : F) 1
      rw [one_smul, addXYZ_self] at hs
      rw [cubicAddFirst_eq, hs]
      ext i
      fin_cases i <;> simp [Pi.smul_apply, triple_two]
    have hD : (equation a).add (v • Q) Q = (v : F) ^ 4 • (equation a).dblXYZ Q := by
      change (equation a).add ((v : F) • Q) Q = _
      rw [add_of_equiv (smul_equiv Q v.isUnit), dblXYZ_smul]
    have hB : cubicAddFormula a (v • Q) Q true = (v : F) ^ 2 • (equation a).dblXYZ Q := by
      change cubicAddSecond a ((v : F) • Q) Q = _
      rw [cubicAddSecond_smul_left, cubicAddSecond_diagonal a Q hQ.1]
    have e : cubicAddFormula a (v • Q) Q true ≈ (equation a).add (v • Q) Q := by
      rw [hB, hD, smul_equiv_smul _ _ (v.isUnit.pow 2) (v.isUnit.pow 4)]
    refine ⟨⟨true, cubicAdd_nonzero a ((nonsingular_of_equiv e).mpr h)⟩, ?_⟩
    intro b hb
    cases b
    · exact (hb hA).elim
    · exact e
  · have hA : cubicAddFormula a P Q false = (equation a).add P Q := by
      change cubicAddFirst a P Q = _
      rw [cubicAddFirst_eq, add_of_not_equiv he]
    refine ⟨⟨false, hA ▸ cubicAdd_nonzero a h⟩, ?_⟩
    intro b hb
    cases b
    · rw [hA]
    · apply cubicAdd_equiv_from_cross hb (cubicAdd_nonzero a h)
      intro i j
      rw [← hA]
      change cubicAddSecond a P Q i * cubicAddFirst a P Q j =
        cubicAddSecond a P Q j * cubicAddFirst a P Q i
      simpa only [mul_comm] using cubicAdd_cross a hP.1 hQ.1 j i

end Addition

private theorem cubic_reduced {F : Type u} [Field F] (a : F) :
    IsReduced (cubicScheme a) := by
  refine @IsReduced.of_openCover _ (cubicCover a) ?_
  intro i
  change IsReduced (Spec (.of (cubicChartRing a (chartIndex i))))
  cases i
  · letI := zChart_isDomain a
    change IsReduced (Spec (.of (cubicChartRing a 2)))
    infer_instance
  · change IsReduced (Spec (.of (cubicChartRing a 1)))
    let A := cubicChartRing a 1
    let r : A := cubicRatio a 1 2
    let B := Localization.Away r
    let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
    have hpre : cubicChartι a 1 ⁻¹ᵁ (cubicChartι a 2).opensRange =
        PrimeSpectrum.basicOpen r := by
      rw [cubicChart_range]
      exact Proj.awayι_preimage_basicOpen (cubicGrading a) (cubicCoord_mem a 1) (by decide)
        (cubicCoord_mem a 2) (by decide)
    let g := f ≫ cubicChartι a 1
    have h : Set.range g ⊆ Set.range (cubicChartι a 2) := by
      rintro _ ⟨x, rfl⟩
      change cubicChartι a 1 (f x) ∈ (cubicChartι a 2).opensRange
      change f x ∈ cubicChartι a 1 ⁻¹ᵁ (cubicChartι a 2).opensRange
      rw [hpre]
      change PrimeSpectrum.comap (algebraMap A B) x ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A))
      rw [← PrimeSpectrum.localization_away_comap_range B r]
      exact ⟨x, rfl⟩
    let l := IsOpenImmersion.lift (cubicChartι a 2) g h
    have hl : l ≫ cubicChartι a 2 = g := IsOpenImmersion.lift_fac _ _ h
    haveI : IsOpenImmersion f := by
      dsimp only [f]
      infer_instance
    haveI : IsOpenImmersion l := by
      dsimp only [l, g]
      infer_instance
    letI := zChart_isDomain a
    haveI : IsReduced (Spec (.of (cubicChartRing a 2))) := inferInstance
    haveI : IsReduced (Spec (.of B)) := isReduced_of_isOpenImmersion l
    haveI : _root_.IsReduced B := (affine_isReduced_iff (.of B)).mp inferInstance
    have hreg : Function.Injective (algebraMap A B) :=
      IsLocalization.injective (M := Submonoid.powers r) B (by
        rintro _ ⟨n, rfl⟩
        exact pow_mem (yChart_z_regular a) n)
    letI : _root_.IsReduced A := isReduced_of_injective (algebraMap A B) hreg
    exact (affine_isReduced_iff (.of A)).mpr inferInstance

private theorem cubic_geometricallyReduced {R : Type u} [CommRing R] (a : R) :
    GeometricallyReduced (cubicStructure a) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  letI := cubic_reduced (φ.hom a)
  exact isReduced_of_isOpenImmersion (cubicMap_isPullback φ.hom a).isoPullback.inv

private theorem cubic_reduced_over_domain {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharP R 2] (a : R) :
    IsReduced (cubicScheme a) := by
  letI := cubic_geometricallyReduced a
  letI := cubicSmooth a
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (cubicStructure a)

private theorem cubicInfinityChart_ker {R : Type u} [CommRing R] (a : R) :
    RingHom.ker (cubicInfinityChart a) =
      Ideal.span {cubicRatio a 1 0, cubicRatio a 1 2} := by
  let J : Ideal (cubicChartRing a 1) := Ideal.span {cubicRatio a 1 0, cubicRatio a 1 2}
  change RingHom.ker (cubicInfinityChart a) = J
  have h₀ : cubicRatio a 1 0 ∈ J := Ideal.subset_span (by simp)
  have h₂ : cubicRatio a 1 2 ∈ J := Ideal.subset_span (by simp)
  apply le_antisymm
  · let q := Ideal.Quotient.mk J
    have he : q = (q.comp (chartAlgebraMap a 1)).comp (cubicInfinityChart a) := by
      apply cubicChart_ext
      · intro x
        change q (chartAlgebraMap a 1 x) =
          q (chartAlgebraMap a 1 (cubicInfinityChart a (chartAlgebraMap a 1 x)))
        rw [cubicInfinity_constants]
      · intro i
        change q (cubicRatio a 1 i) = q (chartAlgebraMap a 1 (cubicInfinityChart a (cubicRatio a 1 i)))
        rw [cubicInfinity_ratio]
        fin_cases i
        · simpa using Ideal.Quotient.eq_zero_iff_mem.mpr h₀
        · simp [cubicRatio_self]
        · simpa using Ideal.Quotient.eq_zero_iff_mem.mpr h₂
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    nth_rw 1 [he]
    simp only [RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [RingHom.mem_ker, cubicInfinity_ratio]

private theorem cubicInfinityChart_surjective {R : Type u} [CommRing R] (a : R) :
    Function.Surjective (cubicInfinityChart a) :=
  fun r => ⟨chartAlgebraMap a 1 r, cubicInfinity_constants a r⟩

private theorem cubicInfinityChart_maximal {F : Type u} [Field F] (a : F) :
    (RingHom.ker (cubicInfinityChart a)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (cubicInfinityChart_surjective a)

private theorem cubicInfinityChart_local_maximal_principal {F : Type u} [Field F] (a : F) :
    let m := RingHom.ker (cubicInfinityChart a)
    letI : m.IsPrime := RingHom.ker_isPrime _
    let A := Localization.AtPrime m
    IsLocalRing.maximalIdeal A =
      Ideal.span {algebraMap (cubicChartRing a 1) A (cubicRatio a 1 0)} := by
  let m := RingHom.ker (cubicInfinityChart a)
  letI : m.IsPrime := RingHom.ker_isPrime _
  let A := Localization.AtPrime m
  let f := algebraMap (cubicChartRing a 1) A
  let u := f (cubicRatio a 1 0)
  let z := f (cubicRatio a 1 2)
  let w := 1 + z - f (chartAlgebraMap a 1 a) * u * z
  have he := congrArg f (cubicRatio_relation a 1)
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, cubicRatio_self, map_one,
    one_pow, one_mul] at he
  have hwz : w * z = u ^ 3 := by
    dsimp only [w, u, z]
    linear_combination he
  have hm : IsLocalRing.maximalIdeal A = m.map f := by
    exact (IsLocalization.AtPrime.map_eq_maximalIdeal m A).symm
  have hz : z ∈ IsLocalRing.maximalIdeal A := by
    rw [hm]
    apply Ideal.mem_map_of_mem
    change cubicRatio a 1 2 ∈ RingHom.ker (cubicInfinityChart a)
    rw [cubicInfinityChart_ker]
    exact Ideal.subset_span (by simp)
  have hw : IsUnit w := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro h
    have hr : z - f (chartAlgebraMap a 1 a) * u * z ∈ IsLocalRing.maximalIdeal A :=
      Ideal.sub_mem _ hz (Ideal.mul_mem_left _ _ hz)
    have H := Ideal.sub_mem _ h hr
    exact Ideal.one_notMem (IsLocalRing.maximalIdeal A) (by simpa [w, add_sub_assoc] using H)
  have hz' : z ∈ Ideal.span {u} := by
    rw [Ideal.mem_span_singleton]
    use (↑hw.unit⁻¹ : A) * u ^ 2
    calc
      z = (↑hw.unit⁻¹ : A) * (w * z) := by rw [← mul_assoc, hw.val_inv_mul, one_mul]
      _ = u * ((↑hw.unit⁻¹ : A) * u ^ 2) := by rw [hwz]; ring
  change IsLocalRing.maximalIdeal A = Ideal.span {u}
  rw [hm]
  change Ideal.map f (RingHom.ker (cubicInfinityChart a)) = Ideal.span {u}
  rw [cubicInfinityChart_ker, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  exact le_antisymm (Ideal.span_le.mpr (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (Set.mem_singleton _)
    · exact hz'))
    (Ideal.span_mono (by simp [u]))

section

open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective

private abbrev cubicSquare {R : Type u} [CommRing R] (a : R) : Scheme :=
  pullback (cubicStructure a) (cubicStructure a)

private abbrev cubicSquareCover {R : Type u} [CommRing R] (a : R) :
    (cubicSquare a).OpenCover :=
  Scheme.Pullback.openCoverOfLeftRight (cubicCover a) (cubicCover a) (cubicStructure a) (cubicStructure a)

private abbrev cubicSquareChart {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) : Scheme :=
  pullback (cubicChartι a (chartIndex i.1) ≫ cubicStructure a)
    (cubicChartι a (chartIndex i.2) ≫ cubicStructure a)

private abbrev cubicSquareRing {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) :=
  Γ(cubicSquareChart a i, ⊤)

private instance cubicSquareChart_affine {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) :
    IsAffine (cubicSquareChart a i) :=
  inferInstanceAs (IsAffine (pullback (cubicChartι a (chartIndex i.1) ≫ cubicStructure a)
    (cubicChartι a (chartIndex i.2) ≫ cubicStructure a)))

private def cubicSquareProj {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) (b : Bool) :
    Spec (.of (cubicSquareRing a i)) ⟶
      Spec (.of (cubicChartRing a (chartIndex (if b then i.2 else i.1)))) :=
  (cubicSquareChart a i).isoSpec.inv ≫
    (by
      cases b
      · exact pullback.fst (cubicChartι a (chartIndex i.1) ≫ cubicStructure a)
          (cubicChartι a (chartIndex i.2) ≫ cubicStructure a)
      · exact pullback.snd (cubicChartι a (chartIndex i.1) ≫ cubicStructure a)
          (cubicChartι a (chartIndex i.2) ≫ cubicStructure a))

private def cubicSquareProjRing {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) (b : Bool) :
    cubicChartRing a (chartIndex (if b then i.2 else i.1)) →+* cubicSquareRing a i :=
  (Spec.preimage (cubicSquareProj a i b)).hom

private theorem cubicSquareProj_spec {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) (b : Bool) :
    Spec.map (CommRingCat.ofHom (cubicSquareProjRing a i b)) = cubicSquareProj a i b :=
  Spec.map_preimage _

private def cubicSquareCoeff {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) :
    R →+* cubicSquareRing a i :=
  (cubicSquareProjRing a i false).comp (chartAlgebraMap a (chartIndex i.1))

private theorem cubicSquareCoeff_eq {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) (b : Bool) :
    (cubicSquareProjRing a i b).comp (chartAlgebraMap a _) = cubicSquareCoeff a i := by
  cases b
  · rfl
  · change (CommRingCat.ofHom ((cubicSquareProjRing a i true).comp
        (chartAlgebraMap a (chartIndex i.2)))).hom = (CommRingCat.ofHom (cubicSquareCoeff a i)).hom
    apply congrArg CommRingCat.Hom.hom
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp, cubicSquareProj_spec, cubicSquareCoeff,
      CommRingCat.ofHom_comp, Spec.map_comp, cubicSquareProj_spec, ← cubicChart_structure,
      ← cubicChart_structure]
    simp only [cubicSquareProj]
    rw [Category.assoc, Category.assoc, pullback.condition]

private def cubicSquareCoords {R : Type u} [CommRing R] (a : R) (i : Bool × Bool)
    (b : Bool) (k : Fin 3) : cubicSquareRing a i :=
  cubicSquareProjRing a i b (cubicRatio a _ k)

private theorem cubicSquareCoords_one {R : Type u} [CommRing R] (a : R)
    (i : Bool × Bool) (b : Bool) :
    cubicSquareCoords a i b (chartIndex (if b then i.2 else i.1)) = 1 := by
  simp [cubicSquareCoords, cubicRatio_self]

private theorem cubicSquareCoords_equation {R : Type u} [CommRing R] (a : R)
    (i : Bool × Bool) (b : Bool) :
    (Addition.equation (cubicSquareCoeff a i a)).Equation (cubicSquareCoords a i b) := by
  apply (Addition.cubicAdd_equation_iff _ _).mpr
  have h := congrArg (cubicSquareProjRing a i b) (cubicRatio_relation a
    (chartIndex (if b then i.2 else i.1)))
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at h
  have hc := RingHom.congr_fun (cubicSquareCoeff_eq a i b) a
  change cubicSquareProjRing a i b (chartAlgebraMap a _ a) = _ at hc
  change _ - _ - cubicSquareProjRing a i b (chartAlgebraMap a _ a) * _ = 0 at h
  rw [hc] at h
  unfold cubicSquareCoords
  linear_combination h

private def cubicSquareFormula {R : Type u} [CommRing R] (a : R) (i : Bool × Bool)
    (j : Bool × Fin 3) : cubicSquareRing a i :=
  Addition.cubicAddFormula (cubicSquareCoeff a i a)
    (cubicSquareCoords a i false) (cubicSquareCoords a i true) j.1 j.2

private theorem cubicSquare_eval {R : Type u} [CommRing R] [CharP R 2]
    (a : R) (i : Bool × Bool) {F : Type u} [Field F] (f : cubicSquareRing a i →+* F) :
    letI : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
      simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
        congrArg (f.comp (cubicSquareCoeff a i)) (CharP.cast_eq_zero R 2))
    ((∃ j, f (cubicSquareFormula a i j) ≠ 0) ∧
      ∀ j, f (cubicSquareFormula a i j) ≠ 0 →
        (Addition.equation (f (cubicSquareCoeff a i a))).Nonsingular
          (fun k => f (cubicSquareFormula a i (j.1,k)))) := by
  letI : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (f.comp (cubicSquareCoeff a i)) (CharP.cast_eq_zero R 2))
  have hs (b : Bool) :
      (Addition.equation (f (cubicSquareCoeff a i a))).Nonsingular
        (f ∘ cubicSquareCoords a i b) := by
    apply Addition.cubicAdd_nonsingular
    · apply (Addition.cubicAdd_equation_iff _ _).mpr
      have he := congrArg f ((Addition.cubicAdd_equation_iff _ _).mp
        (cubicSquareCoords_equation a i b))
      simpa [Function.comp_def, mul_assoc] using he
    · intro h
      have h' := congrFun h (chartIndex (if b then i.2 else i.1))
      simp [Function.comp_def, cubicSquareCoords_one] at h'
  obtain ⟨⟨b, hb⟩, hgood⟩ := Addition.cubicAddFormula_complete _ (hs false) (hs true)
  have hmap (b : Bool) :
      (fun k => f (cubicSquareFormula a i (b,k))) =
        Addition.cubicAddFormula (f (cubicSquareCoeff a i a))
          (f ∘ cubicSquareCoords a i false) (f ∘ cubicSquareCoords a i true) b :=
    funext fun k => Addition.cubicAddFormula_map f _ _ _ b k
  constructor
  · obtain ⟨k,hk⟩ : ∃ k, f (cubicSquareFormula a i (b,k)) ≠ 0 := by
      by_contra! he
      exact hb ((hmap b).symm.trans (funext he))
    exact ⟨(b,k), hk⟩
  · intro j hj
    have hn : (fun k => f (cubicSquareFormula a i (j.1,k))) ≠ 0 := fun h =>
      hj (congrFun h j.2)
    rw [hmap] at hn ⊢
    exact (nonsingular_of_equiv (hgood j.1 hn)).mpr (nonsingular_add (hs false) (hs true))

private theorem cubicSquareFormula_span {R : Type u} [CommRing R] [CharP R 2]
    (a : R) (i : Bool × Bool) : Ideal.span (Set.range (cubicSquareFormula a i)) = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ h
  letI : m.IsMaximal := hm
  letI := Ideal.Quotient.field m
  obtain ⟨j,hj⟩ := (cubicSquare_eval a i (Ideal.Quotient.mk m)).1
  exact hj (Ideal.Quotient.eq_zero_iff_mem.mpr (hsm (Ideal.subset_span ⟨j,rfl⟩)))

end

open scoped MonoidalCategory

section

open Limits WeierstrassCurve.Projective CartesianMonoidalCategory
open scoped WeierstrassCurve.Projective

theorem cubicPoint_comp_chart {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0)
    (hgen : Ideal.span (Set.range v) = ⊤) (k : Fin 3) (hk : IsUnit (v k)) :
    cubicPoint v hv hgen =
      Spec.map (CommRingCat.ofHom
        ((IsLocalization.Away.lift (S := Localization.Away (cubicCoord a k))
          (g := cubicEval v hv) (cubicCoord a k)
          (by rwa [cubicEval_coord])).comp
          (algebraMap (cubicChartRing a k) (Localization.Away (cubicCoord a k))))) ≫ cubicChartι a k := by
  let X := Spec (.of B)
  let t := cubicCoord a k
  let f := cubicEvalSections v hv
  let r := f t
  let G := Γ(X, ⊤)
  let j : G →+* B := (Scheme.ΓSpecIso (.of B)).hom.hom
  have hj : IsUnit (j r) := by
    change IsUnit ((Scheme.ΓSpecIso (.of B)).hom.hom
      ((Scheme.ΓSpecIso (.of B)).inv.hom (cubicEval v hv t)))
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, cubicEval_coord]
    exact hk
  let L : Localization.Away r →+* B := IsLocalization.Away.lift r (g := j) hj
  let m : cubicChartRing a k →+* Localization.Away r :=
    (IsLocalization.map (M := Submonoid.powers t) (T := Submonoid.powers r)
      (Localization.Away r) f (by
        rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])).comp (algebraMap (cubicChartRing a k) (Localization.Away t))
  have hm : L.comp m =
      (IsLocalization.Away.lift (S := Localization.Away t) (g := cubicEval v hv) t
        (by rwa [cubicEval_coord])).comp (algebraMap (cubicChartRing a k) (Localization.Away (cubicCoord a k))) := by
    dsimp only [m]
    rw [← RingHom.comp_assoc]
    congr 1
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    refine RingHom.ext fun (x : cubicRing a) => ?_
    change L (IsLocalization.map (T := Submonoid.powers r) _ f _ (algebraMap _ _ x)) = _
    rw [IsLocalization.map_eq, IsLocalization.Away.lift_eq, RingHom.comp_apply,
      IsLocalization.Away.lift_eq]
    change (Scheme.ΓSpecIso (.of B)).hom.hom
      ((Scheme.ΓSpecIso (.of B)).inv.hom (cubicEval v hv x)) = _
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  let specL := Spec.map (CommRingCat.ofHom L)
  have hl : specL ≫ Spec.map (CommRingCat.ofHom (algebraMap G (Localization.Away r))) =
      X.toSpecΓ := by
    have hcomp : (CommRingCat.ofHom (algebraMap G (Localization.Away r))) ≫
        CommRingCat.ofHom L = (Scheme.ΓSpecIso (.of B)).hom := by
      apply CommRingCat.hom_ext
      ext x
      exact IsLocalization.Away.lift_eq r hj x
    dsimp only [specL]
    rw [← Spec.map_comp, hcomp]
    exact SpecMap_ΓSpecIso_hom (.of B)
  have hlocal := Proj.fromOfGlobalSections_resLE (cubicGrading a) f
    (cubicEval_map_irrelevant v hv hgen) (by decide : 0 < 1) (cubicCoord_mem a k)
  let U : (Spec G).Opens := PrimeSpectrum.basicOpen r
  letI : IsIso X.toSpecΓ := by
    change IsIso (Spec (.of B)).toSpecΓ
    rw [← SpecMap_ΓSpecIso_hom]
    infer_instance
  let c : (X.basicOpen r).toScheme ⟶ Spec (.of (Localization.Away r)) :=
    (X.isoOfEq (X.toSpecΓ_preimage_basicOpen r)).inv ≫
      X.toSpecΓ ∣_ U ≫ (basicOpenIsoSpecAway r).hom
  letI : IsIso c := by
    dsimp only [c]
    infer_instance
  let b : X ⟶ (X.basicOpen r).toScheme := specL ≫ inv c
  have hc : c ≫ Spec.map (CommRingCat.ofHom (algebraMap G (Localization.Away r))) =
      (X.basicOpen r).ι ≫ X.toSpecΓ := by
    dsimp only [c]
    rw [Category.assoc, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap,
      ]
    erw [morphismRestrict_ι X.toSpecΓ U, Scheme.isoOfEq_inv, Scheme.homOfLE_ι_assoc]
  have hb : b ≫ (X.basicOpen r).ι = 𝟙 X := by
    apply (cancel_mono X.toSpecΓ).mp
    rw [Category.assoc, Category.id_comp, ← hc]
    dsimp only [b]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, hl]
  rw [← hm, CommRingCat.ofHom_comp, Spec.map_comp]
  have h := congrArg (fun z => z ≫ (Proj.basicOpen (cubicGrading a) t).ι) hlocal
  rw [Scheme.Hom.resLE_comp_ι] at h
  calc
    cubicPoint v hv hgen = b ≫ ((X.basicOpen r).ι ≫ cubicPoint v hv hgen) := by
      rw [← Category.assoc, hb, Category.id_comp]
    _ = b ≫ (c ≫ Spec.map (CommRingCat.ofHom m) ≫ cubicChartι a k) := by
      trans b ≫ (Proj.toBasicOpenOfGlobalSections (cubicGrading a) f rfl
          (by decide : 0 < 1) (cubicCoord_mem a k) ≫ (Proj.basicOpen (cubicGrading a) t).ι)
      · exact congrArg (fun z => b ≫ z) h
      unfold Proj.toBasicOpenOfGlobalSections
      simp only [c, m, cubicChartι, Proj.awayι, Category.assoc]
      rfl
    _ = _ := by
      simp only [b, specL, Category.assoc, IsIso.inv_hom_id_assoc]

open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective

def projectiveEquation {R : Type u} [CommRing R] (a : R) :
    WeierstrassCurve.Projective R := equation a

theorem cubicPoint_equation {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (a : R) (v : Fin 3 → B) :
    MvPolynomial.aeval v (cubic a) = 0 ↔
      (projectiveEquation (algebraMap R B a)).Equation v := by
  rw [equation_iff]
  simp only [cubic, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, projectiveEquation, equation, zero_mul, zero_add, add_zero, one_mul]
  constructor <;> intro h <;> linear_combination h

theorem cubicPoint_span {B : Type u} [CommRing B] (v : Fin 3 → B)
    (k : Fin 3) (hk : IsUnit (v k)) : Ideal.span (Set.range v) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨k, rfl⟩) hk

noncomputable def cubicUnitChart {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) (k : Fin 3)
    (hk : IsUnit (v k)) : cubicChartRing a k →+* B :=
  ((IsLocalization.Away.lift (S := Localization.Away (cubicCoord a k))
    (g := cubicEval v hv) (cubicCoord a k) (by rwa [cubicEval_coord])).comp
    (algebraMap (cubicChartRing a k) (Localization.Away (cubicCoord a k))))

theorem cubicUnitChart_constants {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) (k : Fin 3)
    (hk : IsUnit (v k)) (x : R) :
    cubicUnitChart v hv k hk (chartAlgebraMap a k x) = algebraMap R B x := by
  unfold cubicUnitChart
  rw [RingHom.comp_apply]
  change (IsLocalization.Away.lift _ _) (Localization.mk
      (cubicConstants a x : cubicRing a) 1) = algebraMap R B x
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
  exact MvPolynomial.aeval_C v x

theorem cubicUnitChart_ratio {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) (k : Fin 3)
    (hk : IsUnit (v k)) (i : Fin 3) :
    cubicUnitChart v hv k hk (cubicRatio a k i) = (↑hk.unit⁻¹ : B) * v i := by
  unfold cubicUnitChart
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  unfold cubicRatio HomogeneousLocalization.Away.isLocalizationElem
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec]
  simp only [pow_one]
  rw [cubicEval_coord, cubicEval_coord, ← mul_assoc, hk.mul_val_inv, one_mul]

theorem cubicPoint_normalized {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) (k : Fin 3)
    (hk : v k = 1) (hgen : Ideal.span (Set.range v) = ⊤) :
    cubicPoint v hv hgen =
      Spec.map (CommRingCat.ofHom (cubicChartEval k v hk hv)) ≫ cubicChartι a k :=
  cubicPoint_comp_chart v hv hgen k (hk.symm ▸ isUnit_one)

theorem cubicPoint_unitChart {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0) (k : Fin 3)
    (hk : IsUnit (v k)) (hgen : Ideal.span (Set.range v) = ⊤) :
    cubicPoint v hv hgen =
      Spec.map (CommRingCat.ofHom (cubicUnitChart v hv k hk)) ≫ cubicChartι a k :=
  cubicPoint_comp_chart v hv hgen k hk

theorem cubicPoint_map {R B C : Type u}
    [CommRing R] [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    (f : B →+* C) (hf : f.comp (algebraMap R B) = algebraMap R C)
    {a : R} (v : Fin 3 → B) (hv : MvPolynomial.aeval v (cubic a) = 0)
    (k : Fin 3) (hk : IsUnit (v k)) :
    ∃ hfv : MvPolynomial.aeval (f ∘ v) (cubic a) = 0,
      Spec.map (CommRingCat.ofHom f) ≫ cubicPoint v hv (cubicPoint_span v k hk) =
        cubicPoint (f ∘ v) hfv (cubicPoint_span _ k (hk.map f)) := by
  have hm : f.comp (MvPolynomial.aeval (R := R) v).toRingHom =
      (MvPolynomial.aeval (R := R) (f ∘ v)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_C]
      exact RingHom.congr_fun hf x
    · intro i
      simp
  have hfv : MvPolynomial.aeval (f ∘ v) (cubic a) = 0 :=
    (RingHom.congr_fun hm (cubic a)).symm.trans (by simp [hv])
  refine ⟨hfv, ?_⟩
  rw [cubicPoint_unitChart v hv k hk, cubicPoint_unitChart (f ∘ v) hfv k (hk.map f),
    ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply cubicChart_ext
  · intro x
    change f (cubicUnitChart v hv k hk (chartAlgebraMap a k x)) =
      cubicUnitChart (f ∘ v) hfv k (hk.map f) (chartAlgebraMap a k x)
    rw [cubicUnitChart_constants, cubicUnitChart_constants]
    exact RingHom.congr_fun hf x
  · intro i
    change f (cubicUnitChart v hv k hk (cubicRatio a k i)) =
      cubicUnitChart (f ∘ v) hfv k (hk.map f) (cubicRatio a k i)
    rw [cubicUnitChart_ratio, cubicUnitChart_ratio, map_mul]
    congr 1
    have hu : (hk.map f).unit = Units.map f hk.unit := Units.ext (by
      simp only [IsUnit.unit_spec, Units.coe_map, MonoidHom.coe_coe, Function.comp_apply])
    rw [hu]
    rfl

theorem cubicPoint_from_chart {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (a : R) (k : Fin 3) (f : cubicChartRing a k →+* B)
    (hf : f.comp (chartAlgebraMap a k) = algebraMap R B) :
    ∃ hv : MvPolynomial.aeval (fun i => f (cubicRatio a k i)) (cubic a) = 0,
      ∃ hk : f (cubicRatio a k k) = 1,
      Spec.map (CommRingCat.ofHom f) ≫ cubicChartι a k =
        cubicPoint (fun i => f (cubicRatio a k i)) hv
          (cubicPoint_span _ k (hk.symm ▸ isUnit_one)) := by
  letI := (chartAlgebraMap a k).toAlgebra
  have heval : f.comp (MvPolynomial.aeval (R := R) (cubicRatio a k)).toRingHom =
      (MvPolynomial.aeval (R := R) (fun i => f (cubicRatio a k i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_C]
      exact RingHom.congr_fun hf x
    · intro i
      simp
  have hv : MvPolynomial.aeval (fun i => f (cubicRatio a k i)) (cubic a) = 0 := by
    change (MvPolynomial.aeval (R := R) (fun i => f (cubicRatio a k i))).toRingHom (cubic a) = 0
    rw [← RingHom.congr_fun heval (cubic a)]
    change f (MvPolynomial.aeval (cubicRatio a k) (cubic a)) = 0
    have hr : MvPolynomial.aeval (cubicRatio a k) (cubic a) = 0 := by
      simpa only [cubic, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C] using cubicRatio_relation a k
    rw [hr, map_zero]
  have hk : f (cubicRatio a k k) = 1 := by rw [cubicRatio_self, map_one]
  refine ⟨hv, hk, ?_⟩
  rw [cubicPoint_normalized _ hv k hk]
  congr 2
  apply CommRingCat.hom_ext
  apply cubicChart_ext
  · intro x
    change f (chartAlgebraMap a k x) = cubicChartEval k _ hk hv (chartAlgebraMap a k x)
    exact (RingHom.congr_fun hf x).trans (cubicChartEval_constants k _ hk hv x).symm
  · intro i
    change f (cubicRatio a k i) = cubicChartEval k _ hk hv (cubicRatio a k i)
    rw [cubicChartEval_ratio]

theorem cubicPoint_field_repr {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    (a : R) (p : Spec (.of F) ⟶ cubicScheme a)
    (hp : p ≫ cubicStructure a = Spec.map (CommRingCat.ofHom (algebraMap R F))) :
    ∃ (v : Fin 3 → F) (hv : MvPolynomial.aeval v (cubic a) = 0)
      (hgen : Ideal.span (Set.range v) = ⊤), p = cubicPoint v hv hgen := by
  let x : Spec (.of F) := default
  let i := (cubicCover a).idx (p x)
  let k := chartIndex i
  have h : Set.range p ⊆ Set.range (cubicChartι a k) := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z x]
    exact (cubicCover a).covers (p x)
  let q := IsOpenImmersion.lift (cubicChartι a k) p h
  have hq : q ≫ cubicChartι a k = p := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨f, hf⟩ := Spec.map_surjective q
  have hh : f.hom.comp (chartAlgebraMap a k) = algebraMap R F := by
    have hs := congrArg (fun t => t ≫ cubicStructure a) hq
    rw [Category.assoc, ← hf, cubicChart_structure, ← Spec.map_comp, hp] at hs
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)
  obtain ⟨hv, hk, hrep⟩ := cubicPoint_from_chart a k f.hom hh
  rw [← hf] at hq
  exact ⟨_, hv, _, hq.symm.trans hrep⟩

theorem cubicPoint_field_equiv {R F : Type u} [CommRing R] [Field F] [Algebra R F]
    {a : R} {v w : Fin 3 → F} (hv : MvPolynomial.aeval v (cubic a) = 0)
    (hw : MvPolynomial.aeval w (cubic a) = 0) (vg wg)
    : cubicPoint v hv vg = cubicPoint w hw wg ↔ v ≈ w := by
  have hne : ∃ k, v k ≠ 0 := by
    by_contra! h
    have e : v = 0 := funext h
    subst v
    have hr : Set.range (0 : Fin 3 → F) = {0} := by
      ext x
      simp [Set.mem_range, Pi.zero_apply]
    rw [hr, Ideal.span_singleton_zero] at vg
    exact bot_ne_top vg
  obtain ⟨k, hk⟩ := hne
  have invCoord (p : Fin 3 → F) (hp : IsUnit (p k)) :
      (↑hp.unit⁻¹ : F) = (p k)⁻¹ := by
    simpa only [IsUnit.unit_spec] using Units.val_inv_eq_inv_val hp.unit
  constructor
  · intro e
    have hwk : w k ≠ 0 := by
      have hp := congrArg (fun g => g ⁻¹ᵁ (cubicChartι a k).opensRange) e
      rw [cubicPoint_preimage_chart, cubicPoint_preimage_chart] at hp
      intro hz
      have htop : PrimeSpectrum.basicOpen (v k) = ⊤ := by
        ext p
        change v k ∉ p.asIdeal ↔ True
        exact iff_true_intro (fun h => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hk.isUnit))
      rw [hz, PrimeSpectrum.basicOpen_zero, htop] at hp
      exact top_ne_bot hp
    rw [cubicPoint_unitChart v hv k hk.isUnit, cubicPoint_unitChart w hw k hwk.isUnit,
      cancel_mono] at e
    have he := congrArg CommRingCat.Hom.hom (Spec.map_injective e)
    apply (smul_equiv_smul v w hk.isUnit.unit⁻¹.isUnit hwk.isUnit.unit⁻¹.isUnit).mp
    refine Quotient.exact (congrArg Quotient.mk' (funext fun i => ?_))
    have hh := RingHom.congr_fun he (cubicRatio a k i)
    change cubicUnitChart v hv k hk.isUnit (cubicRatio a k i) =
      cubicUnitChart w hw k hwk.isUnit (cubicRatio a k i) at hh
    change (↑hk.isUnit.unit⁻¹ : F) * v i = (↑hwk.isUnit.unit⁻¹ : F) * w i
    simpa only [cubicUnitChart_ratio] using hh
  · rintro ⟨u, rfl⟩
    have hwk : w k ≠ 0 := by
      intro h
      apply hk
      change (↑u : F) * w k = 0
      rw [h, mul_zero]
    rw [cubicPoint_unitChart _ hv k hk.isUnit, cubicPoint_unitChart w hw k hwk.isUnit]
    congr 2
    apply CommRingCat.hom_ext
    apply cubicChart_ext
    · intro x
      change cubicUnitChart (u • w) hv k hk.isUnit (chartAlgebraMap a k x) =
        cubicUnitChart w hw k hwk.isUnit (chartAlgebraMap a k x)
      rw [cubicUnitChart_constants, cubicUnitChart_constants]
    · intro i
      change cubicUnitChart (u • w) hv k hk.isUnit (cubicRatio a k i) =
        cubicUnitChart w hw k hwk.isUnit (cubicRatio a k i)
      rw [cubicUnitChart_ratio, cubicUnitChart_ratio, invCoord, invCoord]
      change ((↑u : F) * w k)⁻¹ * ((↑u : F) * w i) = (w k)⁻¹ * w i
      rw [mul_inv_rev]
      calc
        (w k)⁻¹ * (↑u : F)⁻¹ * (↑u * w i) =
            (w k)⁻¹ * ((↑u : F)⁻¹ * ↑u) * w i := by ring
        _ = _ := by rw [inv_mul_cancel₀ (Units.ne_zero u), mul_one]

theorem schemeGlue_of_fieldPoints {X Y S : Scheme.{u}} [IsReduced X]
    (s : X ⟶ S) (t : Y ⟶ S) [IsSeparated t]
    (cover : X.OpenCover) (localMap : ∀ i, cover.X i ⟶ Y)
    (preservesBase : ∀ i, localMap i ≫ t = cover.f i ≫ s)
    (agree : ∀ {F : Type u} [Field F] {i j}
      (p : Spec (.of F) ⟶ cover.X i) (q : Spec (.of F) ⟶ cover.X j),
      p ≫ cover.f i = q ≫ cover.f j → p ≫ localMap i = q ≫ localMap j) :
    ∃ M : X ⟶ Y, M ≫ t = s ∧ ∀ i, cover.f i ≫ M = localMap i := by
  have compat (i j : cover.I₀) :
      pullback.fst (cover.f i) (cover.f j) ≫ localMap i =
        pullback.snd (cover.f i) (cover.f j) ≫ localMap j := by
    let P := pullback (cover.f i) (cover.f j)
    let a : P ⟶ cover.X i := pullback.fst _ _
    let b : P ⟶ cover.X j := pullback.snd _ _
    have hab : a ≫ cover.f i = b ≫ cover.f j := pullback.condition
    letI : IsReduced (cover.X i) := isReduced_of_isOpenImmersion (cover.f i)
    haveI : IsOpenImmersion a := by dsimp only [a]; infer_instance
    letI : IsReduced P := isReduced_of_isOpenImmersion a
    change a ≫ localMap i = b ≫ localMap j
    apply ext_of_fromSpecResidueField_eq _ _ t Set.univ dense_univ
    · intro x _
      let z : Spec (.of (P.residueField x)) ⟶ P := P.fromSpecResidueField x
      have H : (z ≫ a) ≫ cover.f i = (z ≫ b) ≫ cover.f j := by
        rw [Category.assoc, hab, Category.assoc]
      exact (Category.assoc z a _).symm.trans
        ((agree (F := P.residueField x) (z ≫ a) (z ≫ b) H).trans
          (Category.assoc z b _))
    · simp only [Category.assoc, preservesBase]
      rw [← Category.assoc, hab, Category.assoc]
  let M := cover.glueMorphisms localMap compat
  have hM (i : cover.I₀) : cover.f i ≫ M = localMap i :=
    cover.ι_glueMorphisms localMap compat i
  refine ⟨M, ?_, hM⟩
  apply cover.hom_ext
  intro i
  rw [← Category.assoc, hM, preservesBase]

theorem schemeFieldPoint_lift {X : Scheme.{u}} (cover : X.OpenCover)
    {F : Type u} [Field F] (p : Spec (.of F) ⟶ X) :
    ∃ i : cover.I₀, ∃ q : Spec (.of F) ⟶ cover.X i, q ≫ cover.f i = p := by
  let x : Spec (.of F) := default
  let i := cover.idx (p x)
  have H : Set.range p ⊆ Set.range (cover.f i) := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y x]
    exact cover.covers (p x)
  exact ⟨i, IsOpenImmersion.lift _ _ H, IsOpenImmersion.lift_fac _ _ H⟩

theorem cubicSquare_reduced {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) : IsReduced (cubicSquare a) := by
  letI := cubic_geometricallyReduced a
  letI := cubicSmooth a
  letI := cubic_reduced_over_domain a
  letI := LocallyOfFiniteType.isLocallyNoetherian (cubicStructure a)
  change IsReduced (pullback (cubicStructure a) (cubicStructure a))
  infer_instance

abbrev cubicPatchRing {R : Type u} [CommRing R] (a : R) (i : Bool × Bool)
    (j : Bool × Fin 3) := Localization.Away (cubicSquareFormula a i j)

abbrev cubicPatchLoc {R : Type u} [CommRing R] (a : R) (i : Bool × Bool)
    (j : Bool × Fin 3) : cubicSquareRing a i →+* cubicPatchRing a i j := algebraMap _ _

def cubicPatchCoeff {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) (j : Bool × Fin 3) :
    R →+* cubicPatchRing a i j :=
  (cubicPatchLoc a i j).comp (cubicSquareCoeff a i)

def cubicPatchVector {R : Type u} [CommRing R] (a : R) (i : Bool × Bool)
    (j : Bool × Fin 3) (k : Fin 3) : cubicPatchRing a i j :=
  cubicPatchLoc a i j (cubicSquareFormula a i (j.1, k))

theorem cubicPatchVector_unit {R : Type u} [CommRing R] (a : R) (i : Bool × Bool)
    (j : Bool × Fin 3) : IsUnit (cubicPatchVector a i j j.2) :=
  IsLocalization.Away.algebraMap_isUnit (cubicSquareFormula a i j)

theorem eq_zero_of_residueFields {A : Type u} [CommRing A] [_root_.IsReduced A] (x : A)
    (h : ∀ p : PrimeSpectrum A, algebraMap A p.asIdeal.ResidueField x = 0) : x = 0 := by
  apply Ideal.mem_bot.mp
  rw [← (nilradical_eq_bot_iff.mpr (inferInstance : _root_.IsReduced A)), PrimeSpectrum.nilradical_eq_iInf,
    Ideal.mem_iInf]
  intro p
  rw [← Ideal.ker_algebraMap_residueField p.asIdeal, RingHom.mem_ker]
  exact h p

theorem cubicPatchVector_equation {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CharP R 2] (a : R) (i : Bool × Bool) (j : Bool × Fin 3) :
    letI := (cubicPatchCoeff a i j).toAlgebra
    MvPolynomial.aeval (cubicPatchVector a i j) (cubic a) = 0 := by
  letI := (cubicPatchCoeff a i j).toAlgebra
  letI := cubicSquare_reduced a
  let k : (cubicSquareCover a).I₀ := i
  letI : IsOpenImmersion ((cubicSquareCover a).f k) := (cubicSquareCover a).map_prop k
  have hred : IsReduced ((cubicSquareCover a).X k) :=
    isReduced_of_isOpenImmersion ((cubicSquareCover a).f k)
  haveI : IsReduced (cubicSquareChart a i) := hred
  haveI : _root_.IsReduced (cubicSquareRing a i) :=
    (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion (cubicSquareChart a i).isoSpec.inv)
  haveI : _root_.IsReduced (cubicPatchRing a i j) := inferInstance
  simp only [cubic, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C]
  apply eq_zero_of_residueFields
  intro p
  let f : cubicPatchRing a i j →+* p.asIdeal.ResidueField := algebraMap _ _
  let g := f.comp (cubicPatchLoc a i j)
  have hu : g (cubicSquareFormula a i j) ≠ 0 :=
    ((cubicPatchVector_unit a i j).map f).ne_zero
  have hsol := (cubicSquare_eval a i g).2 j hu
  have he := (Addition.cubicAdd_equation_iff _ _).mp hsol.1
  change f _ = _
  simp only [map_add, map_sub, map_mul, map_pow]
  change g (cubicSquareFormula a i (j.1, 1)) ^ 2 * g (cubicSquareFormula a i (j.1, 2)) +
    g (cubicSquareFormula a i (j.1, 1)) * g (cubicSquareFormula a i (j.1, 2)) ^ 2 -
      g (cubicSquareFormula a i (j.1, 0)) ^ 3 -
        g (cubicSquareCoeff a i a) *
          (g (cubicSquareFormula a i (j.1, 0)) * g (cubicSquareFormula a i (j.1, 2)) ^ 2) = 0
  linear_combination he

theorem cubicPatch_span {R : Type u} [CommRing R] (a : R) (i : Bool × Bool) (j : Bool × Fin 3) :
    Ideal.span (Set.range (cubicPatchVector a i j)) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j.2, rfl⟩) (cubicPatchVector_unit a i j)

def cubicPatchPoint {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) (i : Bool × Bool) (j : Bool × Fin 3) :
    Spec (.of (cubicPatchRing a i j)) ⟶ cubicScheme a :=
  letI := (cubicPatchCoeff a i j).toAlgebra
  cubicPoint (cubicPatchVector a i j) (cubicPatchVector_equation a i j)
    (cubicPatch_span a i j)

def cubicPatchCover {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    (cubicSquare a).OpenCover :=
  (cubicSquareCover a).bind fun i => by
    let ij : Bool × Bool := i
    letI : IsAffine ((cubicSquareCover a).X i) :=
      (inferInstance : IsAffine (cubicSquareChart a ij))
    let e := (cubicSquareChart a ij).isoSpec
    let E : Spec (.of (cubicSquareRing a ij)) ≅ (cubicSquareCover a).X i := e.symm
    letI : IsIso E.hom := E.isIso_hom
    exact ((Scheme.affineOpenCoverOfSpanRangeEqTop (cubicSquareFormula a ij)
      (cubicSquareFormula_span a ij)).openCover).pushforwardIso (f := E.hom)

theorem charTwo_of_hom {R F : Type u} [CommRing R] [CommRing F] [CharP R 2]
    (f : R →+* F) [Nontrivial F] : CharP F 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg f (CharP.cast_eq_zero R 2))

abbrev cubicOver {R : Type u} [CommRing R] (a : R) : Over (Spec (.of R)) :=
  Over.mk (cubicStructure a)

abbrev fieldOver {R F : Type u} [CommRing R] [Field F] (f : R →+* F) :
    Over (Spec (.of R)) := Over.mk (Spec.map (CommRingCat.ofHom f))

theorem cubicNonsingular_ne_zero {F : Type u} [Field F] {a : F} {v : Fin 3 → F}
    (h : (projectiveEquation a).Nonsingular v) : v ≠ 0 := by
  rintro rfl
  exact (Y_ne_zero_of_Z_eq_zero h rfl) rfl

theorem cubicField_span {F : Type u} [Field F] (a : F) {v : Fin 3 → F}
    (h : (projectiveEquation a).Nonsingular v) : Ideal.span (Set.range v) = ⊤ := by
  have hn : v ≠ 0 := cubicNonsingular_ne_zero h
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! H
    exact hn (funext H)
  exact cubicPoint_span _ i hi.isUnit

def cubicFieldVec {R F : Type u} [CommRing R] [Field F] (f : R →+* F) (a : R)
    (v : Fin 3 → F) (h : (projectiveEquation (f a)).Nonsingular v) :
    fieldOver f ⟶ cubicOver a :=
  letI := f.toAlgebra
  Over.homMk (cubicPoint v ((cubicPoint_equation a v).mpr h.1) (cubicField_span _ h))
    (cubicPoint_structure _ _ _)

def cubicFieldToHom {R F : Type u} [CommRing R] [Field F] (f : R →+* F) (a : R)
    (P : (projectiveEquation (f a)).Point) : fieldOver f ⟶ cubicOver a :=
  Quotient.hrecOn P.point
    (motive := fun q => (projectiveEquation (f a)).NonsingularLift q → (fieldOver f ⟶ cubicOver a))
    (fun v h => cubicFieldVec f a v h)
    (by
      intro v w e
      apply Function.hfunext (propext (nonsingular_of_equiv e))
      intro h h' _
      apply heq_of_eq
      apply Over.OverMorphism.ext
      letI := f.toAlgebra
      exact (cubicPoint_field_equiv (a := a)
        ((cubicPoint_equation a v).mpr h.1) ((cubicPoint_equation a w).mpr h'.1)
        (cubicField_span _ h) (cubicField_span _ h')).mpr e)
    P.nonsingular

theorem cubicFieldToHom_mk {R F : Type u} [CommRing R] [Field F] (f : R →+* F) (a : R)
    (v : Fin 3 → F) (h : (projectiveEquation (f a)).Nonsingular v) :
    cubicFieldToHom f a (Point.mk (point := ⟦v⟧) h) = cubicFieldVec f a v h := rfl

theorem cubicFieldToHom_inj {R F : Type u} [CommRing R] [Field F] (f : R →+* F) (a : R) :
    Function.Injective (cubicFieldToHom f a) := by
  rintro @⟨p, hp⟩ @⟨q, hq⟩ e
  revert e hp hq
  refine Quotient.inductionOn₂ p q ?_
  intro v w h k e
  apply Point.ext
  apply Quotient.sound
  letI := f.toAlgebra
  exact (cubicPoint_field_equiv (a := a)
    ((cubicPoint_equation a v).mpr h.1) ((cubicPoint_equation a w).mpr k.1)
    (cubicField_span _ h) (cubicField_span _ k)).mp (congrArg CommaMorphism.left e)

theorem cubicFieldToHom_surj {R F : Type u} [CommRing R] [CharP R 2] [Field F]
    (f : R →+* F) (a : R) : Function.Surjective (cubicFieldToHom f a) := by
  letI := f.toAlgebra
  letI := charTwo_of_hom f
  intro q
  obtain ⟨v, hv, hg, hq⟩ := cubicPoint_field_repr a q.left (Over.w q)
  have hc : (projectiveEquation (f a)).Equation v := (cubicPoint_equation a v).mp hv
  have hn : v ≠ 0 := by
    intro H
    subst v
    have hr : Set.range (0 : Fin 3 → F) = {0} := by ext x; simp
    rw [hr, Ideal.span_singleton_zero] at hg
    exact bot_ne_top hg
  have hs : (projectiveEquation (f a)).Nonsingular v :=
    Addition.cubicAdd_nonsingular (f a) hc hn
  refine ⟨Point.mk (point := ⟦v⟧) hs, ?_⟩
  apply Over.OverMorphism.ext
  exact hq.symm

def cubicFieldEquiv {R F : Type u} [CommRing R] [CharP R 2] [Field F]
    (f : R →+* F) (a : R) :
    (projectiveEquation (f a)).Point ≃ (fieldOver f ⟶ cubicOver a) :=
  Equiv.ofBijective (cubicFieldToHom f a) ⟨cubicFieldToHom_inj f a, cubicFieldToHom_surj f a⟩

theorem cubicField_ext {S X Y : Scheme.{u}} [IsReduced X] (Y' : Over S)
    [IsSeparated Y'.hom] (X' : Over S) (e : X'.left = X) (m n : X' ⟶ Y')
    (h : ∀ {F : Type u} [Field F] (f : Spec (.of F) ⟶ S)
      (p : Over.mk f ⟶ X'), p ≫ m = p ≫ n) : m = n := by
  subst X
  apply Over.OverMorphism.ext
  apply ext_of_fromSpecResidueField_eq _ _ Y'.hom Set.univ dense_univ
  · intro p _
    let q := X'.left.fromSpecResidueField p
    exact congrArg CommaMorphism.left (h (q ≫ X'.hom) (Over.homMk q rfl))
  · rw [Over.w, Over.w]

theorem cubicFieldToHom_zero {R F : Type u} [CommRing R] [Field F]
    (f : R →+* F) (a : R) :
    (cubicFieldToHom f a 0).left = Spec.map (CommRingCat.ofHom f) ≫ cubicInfinity a := by
  letI := f.toAlgebra
  let v : Fin 3 → F := ![0, 1, 0]
  have hk : v 1 = 1 := rfl
  have hv : MvPolynomial.aeval v (cubic a) = 0 :=
    (cubicPoint_equation a v).mpr ((nonsingularLift_zero (W' := projectiveEquation (f a))).1)
  change cubicPoint v hv (cubicPoint_span v 1 (hk.symm ▸ isUnit_one)) = _
  rw [cubicPoint_normalized v hv 1 hk]
  change _ = Spec.map (CommRingCat.ofHom f) ≫
    Spec.map (CommRingCat.ofHom (cubicInfinityChart a)) ≫ cubicChartι a 1
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply cubicChart_ext
  · intro x
    exact (cubicChartEval_constants 1 v hk hv x).trans (congrArg f (cubicInfinity_constants a x)).symm
  · intro i
    change cubicChartEval 1 v hk hv (cubicRatio a 1 i) = f (cubicInfinityChart a (cubicRatio a 1 i))
    rw [cubicChartEval_ratio, cubicInfinity_ratio]
    fin_cases i <;> simp [v]

theorem cubicPoint_change {R T F : Type u} [CommRing R] [CommRing T] [Field F]
    (f : R →+* T) (g : T →+* F) (a : R) (v : Fin 3 → F)
    (h : (projectiveEquation (g (f a))).Nonsingular v) :
    (cubicFieldVec g (f a) v h).left ≫ cubicMap f a =
      (cubicFieldVec (g.comp f) a v h).left := by
  letI := g.toAlgebra
  letI := (g.comp f).toAlgebra
  obtain ⟨k,hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! H
    exact (cubicNonsingular_ne_zero h) (funext H)
  change @cubicPoint T F _ _ g.toAlgebra (f a) v ((@cubicPoint_equation T F _ _ g.toAlgebra (f a) v).mpr h.1) (cubicField_span _ h) ≫ cubicMap f a =
    @cubicPoint R F _ _ (g.comp f).toAlgebra a v ((@cubicPoint_equation R F _ _ (g.comp f).toAlgebra a v).mpr h.1) (cubicField_span _ h)
  rw [cubicPoint_unitChart _ _ k hk.isUnit, cubicPoint_unitChart _ _ k hk.isUnit,
    Category.assoc, cubicChartMap_comm, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply cubicChart_ext
  · intro x
    change (@cubicUnitChart T F _ _ g.toAlgebra (f a) v _ k hk.isUnit)
      (cubicChartMap f a k (chartAlgebraMap a k x)) =
      (@cubicUnitChart R F _ _ (g.comp f).toAlgebra a v _ k hk.isUnit) (chartAlgebraMap a k x)
    rw [cubicChartMap_constant, cubicUnitChart_constants, cubicUnitChart_constants]
    rfl
  · intro i
    change (@cubicUnitChart T F _ _ g.toAlgebra (f a) v _ k hk.isUnit)
      (cubicChartMap f a k (cubicRatio a k i)) =
      (@cubicUnitChart R F _ _ (g.comp f).toAlgebra a v _ k hk.isUnit) (cubicRatio a k i)
    rw [cubicChartMap_ratio, cubicUnitChart_ratio, cubicUnitChart_ratio]

theorem cubicFieldToHom_change {R T F : Type u} [CommRing R] [CommRing T] [Field F]
    (f : R →+* T) (g : T →+* F) (a : R) (P : (projectiveEquation (g (f a))).Point) :
    (cubicFieldToHom g (f a) P).left ≫ cubicMap f a =
      (cubicFieldToHom (g.comp f) a P).left := by
  rcases P with @⟨P, h⟩
  revert h
  refine Quotient.inductionOn P ?_
  intro v h
  exact cubicPoint_change f g a v h

def cubicSquareπ {R : Type u} [CommRing R] (a : R) : Bool → (cubicSquare a ⟶ cubicScheme a)
  | false => pullback.fst _ _
  | true => pullback.snd _ _

theorem cubicSquareπ_base {R : Type u} [CommRing R] (a : R) (b : Bool) :
    cubicSquareπ a b ≫ cubicStructure a = cubicSquareπ a false ≫ cubicStructure a := by
  cases b
  · rfl
  · exact pullback.condition.symm

theorem cubicPatchCover_f_proj {R : Type u} [CommRing R] [CharP R 2]
    (a : R) (i : Bool × Bool) (j : Bool × Fin 3) (b : Bool) :
    (cubicPatchCover a).f ⟨i, j⟩ ≫ cubicSquareπ a b =
      Spec.map (CommRingCat.ofHom ((cubicPatchLoc a i j).comp (cubicSquareProjRing a i b))) ≫
        cubicChartι a (chartIndex (if b then i.2 else i.1)) := by
  change (Spec.map (CommRingCat.ofHom (cubicPatchLoc a i j)) ≫
    (cubicSquareChart a i).isoSpec.inv ≫ (cubicSquareCover a).f i) ≫ cubicSquareπ a b = _
  have hproj : (cubicSquareChart a i).isoSpec.inv ≫
      (cubicSquareCover a).f i ≫ cubicSquareπ a b =
      cubicSquareProj a i b ≫ cubicChartι a (chartIndex (if b then i.2 else i.1)) := by
    cases b <;>
      simp only [cubicSquareCover, Scheme.Pullback.openCoverOfLeftRight_f,
        cubicSquareπ, cubicSquareProj, Category.assoc] <;>
      erw [Scheme.Pullback.openCoverOfLeftRight_f] <;>
      simp only [pullback.map] <;>
      (first | erw [pullback.lift_fst] | erw [pullback.lift_snd]) <;> rfl
  have hc : Spec.map (CommRingCat.ofHom
      ((cubicPatchLoc a i j).comp (cubicSquareProjRing a i b))) =
      Spec.map (CommRingCat.ofHom (cubicPatchLoc a i j)) ≫
        Spec.map (CommRingCat.ofHom (cubicSquareProjRing a i b)) :=
    Spec.map_comp (CommRingCat.ofHom (cubicSquareProjRing a i b)) _
  rw [hc, cubicSquareProj_spec a i b]
  calc
    _ = Spec.map (CommRingCat.ofHom (cubicPatchLoc a i j)) ≫
      ((cubicSquareChart a i).isoSpec.inv ≫ (cubicSquareCover a).f i ≫ cubicSquareπ a b) :=
        Category.assoc _ _ _
    _ = _ := by rw [hproj, Category.assoc]

theorem cubicPatchCover_base {R : Type u} [CommRing R] [CharP R 2]
    (a : R) (i : Bool × Bool) (j : Bool × Fin 3) :
    (cubicPatchCover a).f ⟨i,j⟩ ≫ cubicSquareπ a false ≫ cubicStructure a =
      Spec.map (CommRingCat.ofHom (cubicPatchCoeff a i j)) := by
  let A := Spec (.of (cubicPatchRing a i j))
  let d : A ⟶ cubicScheme a := (cubicPatchCover a).f ⟨i,j⟩ ≫ cubicSquareπ a false
  let r : A ⟶ Spec (.of (cubicChartRing a (chartIndex i.1))) :=
    Spec.map (CommRingCat.ofHom ((cubicPatchLoc a i j).comp (cubicSquareProjRing a i false)))
  let k := chartIndex i.1
  have h : d = r ≫ cubicChartι a k := cubicPatchCover_f_proj a i j false
  have h' : r ≫ Spec.map (CommRingCat.ofHom (chartAlgebraMap a k)) =
      Spec.map (CommRingCat.ofHom (cubicPatchCoeff a i j)) :=
    (Spec.map_comp (CommRingCat.ofHom (chartAlgebraMap a k)) _).symm
  change _ = _
  exact (Category.assoc ((cubicPatchCover a).f ⟨i,j⟩) _ _).symm.trans
    ((congrArg (fun (x : A ⟶ cubicScheme a) => x ≫ cubicStructure a) h).trans
      ((Category.assoc r _ _).trans
        ((congrArg (fun (x : Spec (.of (cubicChartRing a k)) ⟶ Spec (.of R)) => r ≫ x)
          (cubicChart_structure a k)).trans h')))

theorem cubicPatch_input {R F : Type u} [CommRing R] [CharP R 2] [Field F]
    (a : R) (i : Bool × Bool) (j : Bool × Fin 3) (b : Bool)
    (g : cubicPatchRing a i j →+* F) :
    let f := g.comp (cubicPatchCoeff a i j)
    ∃ h : (projectiveEquation (f a)).Nonsingular
        (g ∘ cubicPatchLoc a i j ∘ cubicSquareCoords a i b),
      (cubicFieldVec f a _ h).left =
        Spec.map (CommRingCat.ofHom g) ≫ (cubicPatchCover a).f ⟨i,j⟩ ≫ cubicSquareπ a b := by
  let f := g.comp (cubicPatchCoeff a i j)
  letI := f.toAlgebra
  letI := charTwo_of_hom f
  let k := chartIndex (if b then i.2 else i.1)
  let G := (g.comp (cubicPatchLoc a i j)).comp (cubicSquareProjRing a i b)
  have hG : G.comp (chartAlgebraMap a k) = f := by
    dsimp only [G, f, cubicPatchCoeff, k]
    rw [RingHom.comp_assoc, cubicSquareCoeff_eq, ← RingHom.comp_assoc]
  obtain ⟨hv, hk, hrep⟩ := cubicPoint_from_chart a k G hG
  have hs : (projectiveEquation (f a)).Nonsingular (fun l => G (cubicRatio a k l)) := by
    apply Addition.cubicAdd_nonsingular
    · exact (cubicPoint_equation a _).mp hv
    · intro h
      have := congrFun h k
      change G (cubicRatio a k k) = 0 at this
      rw [hk] at this
      exact one_ne_zero this
  refine ⟨hs, ?_⟩
  change cubicPoint _ hv (cubicField_span _ hs) = _
  erw [cubicPatchCover_f_proj, ← Category.assoc, ← Spec.map_comp]
  exact hrep.symm

theorem cubicPatch_output {R F : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] [Field F] (a : R) (i : Bool × Bool) (j : Bool × Fin 3)
    (g : cubicPatchRing a i j →+* F) :
    let f := g.comp (cubicPatchCoeff a i j)
    letI := charTwo_of_hom f
    ∃ (P Q : (projectiveEquation (f a)).Point),
      (cubicFieldToHom f a P).left =
        Spec.map (CommRingCat.ofHom g) ≫ (cubicPatchCover a).f ⟨i,j⟩ ≫ cubicSquareπ a false ∧
      (cubicFieldToHom f a Q).left =
        Spec.map (CommRingCat.ofHom g) ≫ (cubicPatchCover a).f ⟨i,j⟩ ≫ cubicSquareπ a true ∧
      (cubicFieldToHom f a (P + Q)).left =
        Spec.map (CommRingCat.ofHom g) ≫ cubicPatchPoint a i j := by
  let f := g.comp (cubicPatchCoeff a i j)
  letI := charTwo_of_hom f
  let v := g ∘ cubicPatchLoc a i j ∘ cubicSquareCoords a i false
  let w := g ∘ cubicPatchLoc a i j ∘ cubicSquareCoords a i true
  obtain ⟨hv,hP⟩ := cubicPatch_input a i j false g
  obtain ⟨hw,hQ⟩ := cubicPatch_input a i j true g
  let P : (projectiveEquation (f a)).Point := Point.mk (point := ⟦v⟧) hv
  let Q : (projectiveEquation (f a)).Point := Point.mk (point := ⟦w⟧) hw
  refine ⟨P,Q,hP,hQ,?_⟩
  let G := g.comp (cubicPatchLoc a i j)
  let z := g ∘ cubicPatchVector a i j
  have hFormula : z = Addition.cubicAddFormula (f a) v w j.1 := by
    funext k
    exact Addition.cubicAddFormula_map G _ _ _ j.1 k
  have hu : IsUnit (z j.2) := (cubicPatchVector_unit a i j).map g
  have hn : z ≠ 0 := fun h => hu.ne_zero (congrFun h j.2)
  have he : z ≈ (projectiveEquation (f a)).add v w := by
    rw [hFormula]
    exact (Addition.cubicAddFormula_complete _ hv hw).2 _ (hFormula ▸ hn)
  have hz : (projectiveEquation (f a)).Nonsingular z :=
    (nonsingular_of_equiv he).mpr (nonsingular_add hv hw)
  have hsum : Point.mk (point := ⟦z⟧) hz = P + Q :=
    Point.ext (Quotient.sound he)
  rw [← hsum]
  letI : Algebra R (cubicPatchRing a i j) := (cubicPatchCoeff a i j).toAlgebra
  letI : Algebra R F := f.toAlgebra
  obtain ⟨_, hmap⟩ := cubicPoint_map g (show g.comp (cubicPatchCoeff a i j) = f from rfl)
    (cubicPatchVector a i j) (cubicPatchVector_equation a i j) j.2
    (cubicPatchVector_unit a i j)
  exact hmap.symm

theorem cubicPatch_at {R F : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] [Field F] (a : R) (i : (cubicPatchCover a).I₀)
    (p : Spec (.of F) ⟶ (cubicPatchCover a).X i) (f : R →+* F)
    (hp : p ≫ (cubicPatchCover a).f i ≫ cubicSquareπ a false ≫ cubicStructure a =
      Spec.map (CommRingCat.ofHom f)) :
    letI := charTwo_of_hom f
    ∃ (P Q : (projectiveEquation (f a)).Point),
      (cubicFieldToHom f a P).left = p ≫ (cubicPatchCover a).f i ≫ cubicSquareπ a false ∧
      (cubicFieldToHom f a Q).left = p ≫ (cubicPatchCover a).f i ≫ cubicSquareπ a true ∧
      (cubicFieldToHom f a (P + Q)).left = p ≫ cubicPatchPoint a i.1 i.2 := by
  rcases i with ⟨i,j⟩
  change Spec (.of F) ⟶ Spec (.of (cubicPatchRing a i j)) at p
  obtain ⟨g, rfl⟩ := Spec.map_surjective p
  have hf : g.hom.comp (cubicPatchCoeff a i j) = f := by
    have hbase := cubicPatchCover_base a i j
    have hmaps : Spec.map (CommRingCat.ofHom ((g.hom).comp (cubicPatchCoeff a i j))) =
        Spec.map (CommRingCat.ofHom f) :=
      (Spec.map_comp (CommRingCat.ofHom (cubicPatchCoeff a i j)) g).trans
        ((congrArg (fun m => Spec.map g ≫ m) hbase).symm.trans hp)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hmaps)
  subst f
  exact cubicPatch_output a i j g.hom

theorem cubicMul_exists {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) :
    ∃ M : cubicSquare a ⟶ cubicScheme a,
      M ≫ cubicStructure a = cubicSquareπ a false ≫ cubicStructure a ∧
      ∀ i : (cubicPatchCover a).I₀, (cubicPatchCover a).f i ≫ M = cubicPatchPoint a i.1 i.2 := by
  letI := cubicSquare_reduced a
  letI := cubicProper a
  apply schemeGlue_of_fieldPoints _ _ (cubicPatchCover a) (fun i => cubicPatchPoint a i.1 i.2)
  · rintro ⟨i,j⟩
    exact (@cubicPoint_structure R (cubicPatchRing a i j) _ _ (cubicPatchCoeff a i j).toAlgebra
      a _ _ _).trans (cubicPatchCover_base a i j).symm
  · intro F _ i j p q hpq
    let s := cubicSquareπ a false ≫ cubicStructure a
    obtain ⟨f, hf⟩ := Spec.map_surjective ((p ≫ (cubicPatchCover a).f i) ≫ s)
    have hp : p ≫ (cubicPatchCover a).f i ≫ s = Spec.map f := by
      rw [hf, Category.assoc]
    have hq : q ≫ (cubicPatchCover a).f j ≫ s = Spec.map f := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun m => m ≫ s) hpq.symm).trans hf.symm)
    obtain ⟨P,Q,hP,hQ,hPQ⟩ := cubicPatch_at a i p f.hom hp
    obtain ⟨P',Q',hP',hQ',hPQ'⟩ := cubicPatch_at a j q f.hom hq
    have eq (b : Bool) :
        p ≫ (cubicPatchCover a).f i ≫ cubicSquareπ a b =
          q ≫ (cubicPatchCover a).f j ≫ cubicSquareπ a b := by
      rw [← Category.assoc, hpq, Category.assoc]
    have eP : P = P' := cubicFieldToHom_inj _ _ (Over.OverMorphism.ext
      (hP.trans ((eq false).trans hP'.symm)))
    have eQ : Q = Q' := cubicFieldToHom_inj _ _ (Over.OverMorphism.ext
      (hQ.trans ((eq true).trans hQ'.symm)))
    rw [← hPQ, ← hPQ', eP, eQ]

def cubicMul {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) :
    cubicOver a ⊗ cubicOver a ⟶ cubicOver a :=
  Over.homMk (cubicMul_exists a).choose (cubicMul_exists a).choose_spec.1

theorem cubicMul_field {R F : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] [Field F] (a : R) (f : R →+* F)
    (P Q : (projectiveEquation (f a)).Point) :
    letI := charTwo_of_hom f
    lift (cubicFieldToHom f a P) (cubicFieldToHom f a Q) ≫ cubicMul a =
      cubicFieldToHom f a (P + Q) := by
  letI := charTwo_of_hom f
  let t := lift (cubicFieldToHom f a P) (cubicFieldToHom f a Q)
  obtain ⟨i,q,hq⟩ := schemeFieldPoint_lift (cubicPatchCover a) t.left
  have hbase : q ≫ (cubicPatchCover a).f i ≫ cubicSquareπ a false ≫ cubicStructure a =
      Spec.map (CommRingCat.ofHom f) := by
    rw [← Category.assoc, hq]
    exact Over.w t
  obtain ⟨P',Q',hP',hQ',hPQ'⟩ := cubicPatch_at a i q f hbase
  have eP : P' = P := cubicFieldToHom_inj _ _ (Over.OverMorphism.ext (by
    rw [hP', ← Category.assoc, hq]
    exact congrArg CommaMorphism.left (lift_fst (cubicFieldToHom f a P) (cubicFieldToHom f a Q))))
  have eQ : Q' = Q := cubicFieldToHom_inj _ _ (Over.OverMorphism.ext (by
    rw [hQ', ← Category.assoc, hq]
    exact congrArg CommaMorphism.left (lift_snd (cubicFieldToHom f a P) (cubicFieldToHom f a Q))))
  subst P'
  subst Q'
  apply Over.OverMorphism.ext
  change t.left ≫ (cubicMul_exists a).choose = _
  rw [← hq, Category.assoc, (cubicMul_exists a).choose_spec.2, ← hPQ']

def cubicNegPoly {R : Type u} [CommRing R] :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval fun i => if i = 1 then MvPolynomial.X 1 + MvPolynomial.X 2 else MvPolynomial.X i

theorem cubicNegPoly_eq {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    cubicNegPoly (cubic a) = cubic a := by
  have h₂ : (2 : MvPolynomial (Fin 3) R) = 0 := by
    simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
      congrArg (MvPolynomial.C (σ := Fin 3)) (CharP.cast_eq_zero R 2)
  simp only [cubic, cubicNegPoly, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, Fin.zero_ne_one, ↓reduceIte]
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h21, ↓reduceIte, if_true]
  rw [show algebraMap R (MvPolynomial (Fin 3) R) a = MvPolynomial.C a from rfl]
  linear_combination (MvPolynomial.X (R := R) 1 * MvPolynomial.X 2 ^ 2 +
    MvPolynomial.X 2 ^ 3) * h₂

def cubicNegRing {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    cubicGrading a →+*ᵍ cubicGrading a where
  __ := Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp cubicNegPoly.toRingHom) (by
    intro p hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp [cubicNegPoly_eq])
  map_mem {i} := by
    rintro x ⟨p,hp,rfl⟩
    refine ⟨cubicNegPoly p, ?_, rfl⟩
    have h := (show p.IsHomogeneous i from hp).aeval
      (n := 1) (g := fun j => if j = (1 : Fin 3) then
        MvPolynomial.X (R := R) 1 + MvPolynomial.X 2 else MvPolynomial.X j) (by
          intro j
          split
          · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)
          · exact MvPolynomial.isHomogeneous_X _ _)
    change (cubicNegPoly p).IsHomogeneous i
    simpa only [cubicNegPoly, one_mul] using h

theorem cubicNegRing_coord {R : Type u} [CommRing R] [CharP R 2] (a : R) (i : Fin 3) :
    cubicNegRing a (cubicCoord a i) =
      if i = 1 then cubicCoord a 1 + cubicCoord a 2 else cubicCoord a i := by
  change Ideal.Quotient.mk _ (cubicNegPoly (MvPolynomial.X i)) = _
  rw [cubicNegPoly, MvPolynomial.aeval_X]
  split <;> simp [cubicCoord]

theorem cubicNegRing_const {R : Type u} [CommRing R] [CharP R 2] (a x : R) :
    cubicNegRing a (cubicConstants a x) = cubicConstants a x := by
  change Ideal.Quotient.mk _ (cubicNegPoly (MvPolynomial.C x)) = _
  rw [cubicNegPoly, MvPolynomial.aeval_C]
  rfl

theorem cubicNegRing_irrelevant {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    HomogeneousIdeal.irrelevant (cubicGrading a) ≤
      (HomogeneousIdeal.irrelevant (cubicGrading a)).map (cubicNegRing a) := by
  let I := (HomogeneousIdeal.irrelevant (cubicGrading a)).map (cubicNegRing a)
  have hc (i : Fin 3) : cubicNegRing a (cubicCoord a i) ∈ I.toIdeal :=
    Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < 1) (cubicCoord_mem a i))
  have hc0 : cubicCoord a 0 ∈ I.toIdeal := by simpa [cubicNegRing_coord] using hc 0
  have hc2 : cubicCoord a 2 ∈ I.toIdeal := by simpa [cubicNegRing_coord] using hc 2
  have hc1 : cubicCoord a 1 ∈ I.toIdeal := by
    have h := hc 1
    rw [cubicNegRing_coord, if_pos rfl] at h
    simpa only [add_sub_cancel_right] using I.toIdeal.sub_mem h hc2
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  rintro n hn x ⟨p,hp,rfl⟩
  let q : MvPolynomial (Fin 3) R →+* cubicRing a := Ideal.Quotient.mk _
  change p ∈ I.toIdeal.comap q
  have hgen : MvPolynomial.idealOfVars (Fin 3) R ≤ I.toIdeal.comap q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change cubicCoord a i ∈ I.toIdeal
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  apply hgen
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 3) R), MvPolynomial.mem_pow_idealOfVars_iff]
  intro d hd
  have he := (show p.IsHomogeneous n from hp) (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.degree_eq_weight_one]
  change 1 ≤ d.weight 1
  rw [he]
  exact hn

def cubicNegScheme {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    cubicScheme a ⟶ cubicScheme a :=
  Proj.map (cubicNegRing a) (cubicNegRing_irrelevant a)

theorem cubicNeg_base {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    cubicNegScheme a ≫ cubicStructure a = cubicStructure a := by
  let f := cubicNegRing a
  let h := cubicNegRing_irrelevant a
  apply (Proj.mapAffineOpenCover f h).openCover.hom_ext
  intro s
  change (i : ℕ+) × ↥(cubicGrading a i) at s
  let t : cubicRing a := s.2.1
  have ht : t ∈ cubicGrading a s.1 := s.2.2
  have hn : 0 < (s.1 : ℕ) := s.1.2
  let U := Proj.awayι (cubicGrading a) (f t) (f.2 ht) hn
  let V := Proj.awayι (cubicGrading a) t ht hn
  let l := Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f t))
  let p := Proj.toSpecZero (cubicGrading a)
  let q := Spec.map (CommRingCat.ofHom (cubicConstants a))
  change U ≫ Proj.map f h ≫ p ≫ q = U ≫ p ≫ q
  have hv : U ≫ Proj.map f h = l ≫ V := Proj.awayι_comp_map f h hn t ht
  have hu : U ≫ p = Spec.map (CommRingCat.ofHom (fromZeroRingHom (cubicGrading a) _)) :=
    Proj.awayι_toSpecZero _ _ _ hn
  have hv' : V ≫ p = Spec.map (CommRingCat.ofHom (fromZeroRingHom (cubicGrading a) _)) :=
    Proj.awayι_toSpecZero _ _ _ hn
  rw [← Category.assoc U, hv, Category.assoc l, ← Category.assoc V, hv',
    ← Category.assoc U, hu, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (HomogeneousLocalization.Away.map f t)
    (fromZeroRingHom _ _ (cubicConstants a x)) =
    fromZeroRingHom _ _ (cubicConstants a x)
  apply HomogeneousLocalization.val_injective
  change (HomogeneousLocalization.Away.map f t (HomogeneousLocalization.mk _)).val =
    (HomogeneousLocalization.mk _).val
  unfold HomogeneousLocalization.Away.map
  rw [HomogeneousLocalization.map_mk]
  simp only [HomogeneousLocalization.val_mk]
  congr 1
  · exact cubicNegRing_const a x
  · apply Subtype.ext
    exact map_one f

def cubicNeg {R : Type u} [CommRing R] [CharP R 2] (a : R) : cubicOver a ⟶ cubicOver a :=
  Over.homMk (cubicNegScheme a) (cubicNeg_base a)

theorem cubicNeg_chart {R : Type u} [CommRing R] [CharP R 2] (a : R) :
    ∃ h : Submonoid.powers (cubicCoord a 2) ≤
        (Submonoid.powers (cubicCoord a 2)).comap (cubicNegRing a),
      cubicChartι a 2 ≫ cubicNegScheme a =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (cubicNegRing a) h)) ≫ cubicChartι a 2 := by
  let f := cubicNegRing a
  have hf : f (cubicCoord a 2) = cubicCoord a 2 := by
    simp [f, cubicNegRing_coord]
  have aux (t : cubicRing a) (ht : f (cubicCoord a 2) = t)
      (hdeg : t ∈ cubicGrading a 1)
      (hpow : Submonoid.powers (cubicCoord a 2) ≤ (Submonoid.powers t).comap f) :
      Proj.awayι (cubicGrading a) t hdeg (by decide) ≫ cubicNegScheme a =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map f hpow)) ≫ cubicChartι a 2 := by
    subst t
    exact Proj.awayι_comp_map f (cubicNegRing_irrelevant a)
      (by decide : 0 < 1) (cubicCoord a 2) (cubicCoord_mem a 2)
  have hpow : Submonoid.powers (cubicCoord a 2) ≤ (Submonoid.powers (cubicCoord a 2)).comap f := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n, by rw [map_pow, hf]⟩
  exact ⟨hpow, aux _ hf (cubicCoord_mem a 2) hpow⟩

theorem cubicNeg_chart_const {R : Type u} [CommRing R] [CharP R 2] (a x : R)
    (h : Submonoid.powers (cubicCoord a 2) ≤
      (Submonoid.powers (cubicCoord a 2)).comap (cubicNegRing a)) :
    HomogeneousLocalization.map (cubicNegRing a) h (chartAlgebraMap a 2 x) =
      chartAlgebraMap a 2 x := by
  unfold chartAlgebraMap HomogeneousLocalization.fromZeroRingHom
  change HomogeneousLocalization.map (cubicNegRing a) h
    (HomogeneousLocalization.mk _) = HomogeneousLocalization.mk _
  rw [HomogeneousLocalization.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mk, cubicNegRing_const]
  congr 1
  apply Subtype.ext
  exact map_one (cubicNegRing a)

theorem cubicNeg_chart_ratio {R : Type u} [CommRing R] [CharP R 2] (a : R)
    (h : Submonoid.powers (cubicCoord a 2) ≤
      (Submonoid.powers (cubicCoord a 2)).comap (cubicNegRing a)) (i : Fin 3) :
    HomogeneousLocalization.map (cubicNegRing a) h (cubicRatio a 2 i) =
      if i = 1 then cubicRatio a 2 1 + cubicRatio a 2 2 else cubicRatio a 2 i := by
  apply HomogeneousLocalization.val_injective
  split <;> rename_i hi
  · subst i
    unfold cubicRatio Away.isLocalizationElem Away.mk
    rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_add]
    simp only [HomogeneousLocalization.val_mk, Localization.add_mk_self, pow_one,
      map_pow, cubicNegRing_coord, if_pos rfl, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
  · unfold cubicRatio Away.isLocalizationElem Away.mk
    rw [HomogeneousLocalization.map_mk]
    simp only [HomogeneousLocalization.val_mk, map_pow, cubicNegRing_coord, hi,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]

theorem cubicNeg_field {R F : Type u} [CommRing R] [CharP R 2] [Field F]
    (f : R →+* F) (a : R) (P : (projectiveEquation (f a)).Point) :
    cubicFieldToHom f a P ≫ cubicNeg a = cubicFieldToHom f a (-P) := by
  letI := charTwo_of_hom f
  letI := f.toAlgebra
  rcases P with @⟨p,h⟩
  revert h
  refine Quotient.inductionOn p ?_
  intro v hv
  let W := projectiveEquation (f a)
  let w := W.neg v
  have hw : W.Nonsingular w := nonsingular_neg hv
  have negcoords (i : Fin 3) :
      w i = if i = 1 then v 1 + v 2 else v i := by
    have hn (x : F) : -x = x := by
      have h₂ : (2 : F) = 0 := CharP.cast_eq_zero F 2
      linear_combination -x * h₂
    fin_cases i <;>
      simp [w, W, WeierstrassCurve.Projective.neg, negY, projectiveEquation, equation,
        hn, sub_eq_add_neg]
  by_cases hz : v 2 = 0
  · let q : fieldOver f ⟶ cubicOver a := cubicFieldVec f a v hv ≫ cubicNeg a
    obtain ⟨@⟨p',hp'⟩, hq⟩ := cubicFieldToHom_surj f a q
    revert hp' hq
    refine Quotient.inductionOn p' ?_
    intro v' hv' hq
    have e : (cubicFieldVec f a v' hv').left = q.left := by
      exact congrArg CommaMorphism.left hq
    have he := congrArg (fun g => g ⁻¹ᵁ (cubicChartι a 2).opensRange) e
    change (cubicPoint v' ((cubicPoint_equation a _).mpr hv'.1) (cubicField_span _ hv')) ⁻¹ᵁ
        (cubicChartι a 2).opensRange =
      (cubicPoint v ((cubicPoint_equation a _).mpr hv.1) (cubicField_span _ hv) ≫
        cubicNegScheme a) ⁻¹ᵁ (cubicChartι a 2).opensRange at he
    have hn : cubicNegScheme a ⁻¹ᵁ (cubicChartι a 2).opensRange =
        (cubicChartι a 2).opensRange := by
      change Proj.map _ _ ⁻¹ᵁ (Proj.awayι _ _ _ _).opensRange =
        (Proj.awayι _ _ _ _).opensRange
      rw [Proj.opensRange_awayι, Proj.map_preimage_basicOpen, cubicNegRing_coord]
      rfl
    rw [Scheme.Hom.comp_preimage, hn, cubicPoint_preimage_chart, cubicPoint_preimage_chart, hz,
      PrimeSpectrum.basicOpen_zero] at he
    have hz' : v' 2 = 0 := by
      by_contra hne
      have hm : (default : PrimeSpectrum F) ∈ PrimeSpectrum.basicOpen (v' 2) := by
        change v' 2 ∉ (default : PrimeSpectrum F).asIdeal
        intro hmem
        exact (default : PrimeSpectrum F).isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ hmem (show v' 2 ≠ 0 from hne).isUnit)
      rw [he] at hm
      exact hm
    have hzero : Point.mk (point := ⟦v'⟧) hv' = (0 : W.Point) :=
      Point.ext (Quotient.sound (equiv_zero_of_Z_eq_zero hv' hz'))
    have hzero' : Point.mk (point := ⟦v⟧) hv = (0 : W.Point) :=
      Point.ext (Quotient.sound (equiv_zero_of_Z_eq_zero hv hz))
    change q = cubicFieldToHom f a (-Point.mk (point := ⟦v⟧) hv)
    rw [← hq, hzero, hzero', neg_zero]
  · have hzw : w 2 = v 2 := by rw [negcoords]; rfl
    have hu : IsUnit (v 2) := (show v 2 ≠ 0 from hz).isUnit
    have huw : IsUnit (w 2) := hzw.symm ▸ hu
    apply Over.OverMorphism.ext
    change cubicPoint v ((cubicPoint_equation a _).mpr hv.1) (cubicField_span _ hv) ≫
        cubicNegScheme a =
      cubicPoint w ((cubicPoint_equation a _).mpr hw.1) (cubicField_span _ hw)
    obtain ⟨h,he⟩ := cubicNeg_chart a
    rw [cubicPoint_unitChart _ _ 2 hu, cubicPoint_unitChart _ _ 2 huw,
      Category.assoc, he, ← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply cubicChart_ext
    · intro x
      change cubicUnitChart v _ 2 hu
        (HomogeneousLocalization.map (cubicNegRing a) h (chartAlgebraMap a 2 x)) =
        cubicUnitChart w _ 2 huw (chartAlgebraMap a 2 x)
      rw [cubicNeg_chart_const, cubicUnitChart_constants, cubicUnitChart_constants]
    · intro i
      change cubicUnitChart v _ 2 hu
        (HomogeneousLocalization.map (cubicNegRing a) h (cubicRatio a 2 i)) =
        cubicUnitChart w _ 2 huw (cubicRatio a 2 i)
      have hinv : (↑hu.unit⁻¹ : F) = (↑huw.unit⁻¹ : F) := by
        rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, IsUnit.unit_spec,
          IsUnit.unit_spec, hzw]
      rw [cubicNeg_chart_ratio, cubicUnitChart_ratio, ← hinv, negcoords]
      split
      · rw [map_add, cubicUnitChart_ratio, cubicUnitChart_ratio, mul_add]
      · rw [cubicUnitChart_ratio]

def cubicOne {R : Type u} [CommRing R] (a : R) : 𝟙_ (Over (Spec (.of R))) ⟶ cubicOver a :=
  Over.homMk (cubicInfinity a) (cubicInfinity_structure a)

theorem cubicOne_field {R F : Type u} [CommRing R] [Field F] (a : R) (f : R →+* F) :
    toUnit (fieldOver f) ≫ cubicOne a = cubicFieldToHom f a 0 := by
  apply Over.OverMorphism.ext
  exact (cubicFieldToHom_zero f a).symm

theorem cubicGroup_ext {R : Type u} [CommRing R] (a : R)
    {X : Over (Spec (.of R))} [IsReduced X.left] (p q : X ⟶ cubicOver a)
    (h : ∀ {F : Type u} [Field F] (f : R →+* F) (s : fieldOver f ⟶ X),
      s ≫ p = s ≫ q) : p = q := by
  letI : IsProper (cubicOver a).hom := cubicProper a
  refine cubicField_ext (Y := cubicScheme a) (cubicOver a) X rfl p q ?_
  intro F _ b s
  obtain ⟨f,rfl⟩ := Spec.map_surjective b
  exact h f.hom s

theorem cubicSquare_noetherian {R : Type u} [CommRing R] [IsNoetherianRing R] [CharP R 2] (a : R) :
    IsLocallyNoetherian (cubicSquare a) := by
  letI := cubicSmooth a
  letI := LocallyOfFiniteType.isLocallyNoetherian (cubicStructure a)
  exact LocallyOfFiniteType.isLocallyNoetherian (pullback.fst (cubicStructure a) (cubicStructure a))

theorem cubicTriple_reduced {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) : IsReduced (((cubicOver a ⊗ cubicOver a) ⊗ cubicOver a).left) := by
  letI := cubic_geometricallyReduced a
  letI := cubicSmooth a
  letI : IsReduced (cubicSquare a) := cubicSquare_reduced a
  letI : IsLocallyNoetherian (cubicSquare a) := cubicSquare_noetherian a
  change IsReduced (pullback (pullback.fst (cubicStructure a) (cubicStructure a) ≫ cubicStructure a) (cubicStructure a))
  infer_instance

theorem cubicMul_one_mul {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) :
    cubicOne a ▷ cubicOver a ≫ cubicMul a = (λ_ (cubicOver a)).hom := by
  letI := cubic_reduced_over_domain a
  let e := (Over.forget _).mapIso (λ_ (cubicOver a))
  letI : IsIso e.hom := e.isIso_hom
  haveI : IsReduced ((𝟙_ (Over (Spec (.of R))) ⊗ cubicOver a).left) :=
    @isReduced_of_isOpenImmersion _ _ e.hom (IsOpenImmersion.of_isIso e.hom) (cubic_reduced_over_domain a)
  apply cubicGroup_ext
  intro F _ f s
  obtain ⟨P,hP⟩ := cubicFieldToHom_surj f a (s ≫ snd _ _)
  have E : s = lift (toUnit (fieldOver f)) (cubicFieldToHom f a P) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      exact toUnit_unique _ _
    · rw [lift_snd, hP]
  rw [E]
  simp only [lift_whiskerRight_assoc, cubicOne_field, cubicMul_field, zero_add,
    lift_leftUnitor_hom]

theorem cubicMul_mul_one {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) :
    cubicOver a ◁ cubicOne a ≫ cubicMul a = (ρ_ (cubicOver a)).hom := by
  letI := cubic_reduced_over_domain a
  let e := (Over.forget _).mapIso (ρ_ (cubicOver a))
  letI : IsIso e.hom := e.isIso_hom
  haveI : IsReduced ((cubicOver a ⊗ 𝟙_ (Over (Spec (.of R)))).left) :=
    @isReduced_of_isOpenImmersion _ _ e.hom (IsOpenImmersion.of_isIso e.hom) (cubic_reduced_over_domain a)
  apply cubicGroup_ext
  intro F _ f s
  obtain ⟨P,hP⟩ := cubicFieldToHom_surj f a (s ≫ fst _ _)
  have E : s = lift (cubicFieldToHom f a P) (toUnit (fieldOver f)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, hP]
    · rw [lift_snd]
      exact toUnit_unique _ _
  rw [E]
  simp only [lift_whiskerLeft_assoc, cubicOne_field, cubicMul_field, add_zero,
    lift_rightUnitor_hom]

theorem cubicMul_assoc {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) :
    cubicMul a ▷ cubicOver a ≫ cubicMul a =
      (α_ (cubicOver a) (cubicOver a) (cubicOver a)).hom ≫ cubicOver a ◁ cubicMul a ≫ cubicMul a := by
  letI := cubicTriple_reduced a
  apply cubicGroup_ext
  intro F _ f s
  obtain ⟨P,hP⟩ := cubicFieldToHom_surj f a (s ≫ fst _ _ ≫ fst _ _)
  obtain ⟨Q,hQ⟩ := cubicFieldToHom_surj f a (s ≫ fst _ _ ≫ snd _ _)
  obtain ⟨U,hU⟩ := cubicFieldToHom_surj f a (s ≫ snd _ _)
  have E : s = lift (lift (cubicFieldToHom f a P) (cubicFieldToHom f a Q)) (cubicFieldToHom f a U) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, hP, Category.assoc]
      · rw [lift_snd, hQ, Category.assoc]
    · rw [lift_snd, hU]
  rw [E]
  simp only [lift_whiskerRight_assoc, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc,
    cubicMul_field, add_assoc]

theorem cubicMul_comm {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CharP R 2] (a : R) :
    (β_ (cubicOver a) (cubicOver a)).hom ≫ cubicMul a = cubicMul a := by
  letI := cubicSquare_reduced a
  haveI : IsReduced ((cubicOver a ⊗ cubicOver a).left) := ‹IsReduced (cubicSquare a)›
  apply cubicGroup_ext
  intro F _ f s
  obtain ⟨P,hP⟩ := cubicFieldToHom_surj f a (s ≫ fst _ _)
  obtain ⟨Q,hQ⟩ := cubicFieldToHom_surj f a (s ≫ snd _ _)
  have E : s = lift (cubicFieldToHom f a P) (cubicFieldToHom f a Q) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, hP]
    · rw [lift_snd, hQ]
  rw [E]
  simp only [lift_braiding_hom_assoc, cubicMul_field, add_comm]

def cubicGroup {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharP R 2] (a : R) :
    GrpObj (cubicOver a) where
  one := cubicOne a
  mul := cubicMul a
  one_mul := cubicMul_one_mul a
  mul_one := cubicMul_mul_one a
  mul_assoc := cubicMul_assoc a
  inv := cubicNeg a
  left_inv := by
    letI := cubic_reduced_over_domain a
    haveI : IsReduced (cubicOver a).left := ‹IsReduced (cubicScheme a)›
    apply cubicGroup_ext
    intro F _ f s
    obtain ⟨P,hP⟩ := cubicFieldToHom_surj f a s
    rw [← hP]
    simp only [comp_lift_assoc, Category.comp_id, cubicNeg_field, cubicMul_field,
      neg_add_cancel, comp_toUnit_assoc, cubicOne_field]
  right_inv := by
    letI := cubic_reduced_over_domain a
    haveI : IsReduced (cubicOver a).left := ‹IsReduced (cubicScheme a)›
    apply cubicGroup_ext
    intro F _ f s
    obtain ⟨P,hP⟩ := cubicFieldToHom_surj f a s
    rw [← hP]
    simp only [comp_lift_assoc, Category.comp_id, cubicNeg_field, cubicMul_field,
      add_neg_cancel, comp_toUnit_assoc, cubicOne_field]

def cubicCommGrp {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharP R 2]
    (a : R) : CommGrp (Over (Spec (.of R))) :=
  letI := cubicGroup a
  letI : IsCommMonObj (cubicOver a) := ⟨cubicMul_comm a⟩
  ⟨cubicOver a⟩

theorem cubicTorsion_affine {F : Type u} [Field F] [CharP F 2] (a x y : F)
    (h : (projectiveEquation a).Nonsingular ![x,y,1]) :
    let P : (projectiveEquation a).Point := Point.mk (point := ⟦![x,y,1]⟧) h
    P + P = -P ↔ x ^ 4 + x = a ^ 2 := by
  intro P
  let W := projectiveEquation a
  have h₂ : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hn (r : F) : -r = r := by linear_combination -r * h₂
  have eqn : y ^ 2 + y = x ^ 3 + a * x := by
    simpa using (Addition.cubicAdd_equation_iff a ![x,y,1]).mp h.1
  have hd : (P + P).point = ⟦![x ^ 4 + a ^ 2, y ^ 4 + a * x ^ 4 + a ^ 3 + 1, 1]⟧ := by
    rw [Point.add_point]
    change ⟦W.add ![x,y,1] ![x,y,1]⟧ = _
    rw [WeierstrassCurve.Projective.add_self]
    change ⟦(Addition.equation a).dblXYZ ![x,y,1]⟧ = _
    rw [← Addition.cubicAddSecond_diagonal _ _ h.1]
    have eqn' : y ^ 2 * 1 + y * 1 ^ 2 = x ^ 3 + a * x * 1 ^ 2 := by simpa using eqn
    rw [Addition.cubicAddSecond_diagonal_explicit _ _ _ _ eqn']
    simp
  have hh : (-P).point = ⟦![x,y+1,1]⟧ := by
    rw [Point.neg_point]
    change ⟦W.neg ![x,y,1]⟧ = _
    simp [WeierstrassCurve.Projective.neg, negY_eq, W, projectiveEquation, equation,
      sub_eq_add_neg, hn]
  constructor
  · intro H
    have he := congrArg Point.point H
    rw [hd, hh] at he
    obtain ⟨u, hu⟩ := Quotient.exact he
    have h₁ : (u : F) = 1 := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu (2 : Fin 3)
    have hx : x ^ 4 + a ^ 2 = x := by
      simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul, h₁] using (congrFun hu (0 : Fin 3)).symm
    linear_combination hx - a ^ 2 * h₂ + x * h₂
  · intro hx
    have hx' : x ^ 4 = x + a ^ 2 := by linear_combination hx - x * h₂
    have hy₁ : y ^ 4 + y = (x ^ 3 + a * x) ^ 2 + (x ^ 3 + a * x) := by
      linear_combination (y ^ 2 + y + x ^ 3 + a * x + 1) * eqn - (y ^ 3 + y ^ 2) * h₂
    have hy₂ : (x ^ 3 + a * x) ^ 2 + (x ^ 3 + a * x) = a * x ^ 4 + a ^ 3 := by
      linear_combination (x ^ 2 - a) * hx' + (x ^ 3 + a ^ 2 * x ^ 2 + a * x ^ 4 - a ^ 3) * h₂
    have hy : y ^ 4 + a * x ^ 4 + a ^ 3 + 1 = y + 1 := by
      linear_combination hy₁ + hy₂ + (a*x^4+a^3-y) * h₂
    have hx'' : x ^ 4 + a ^ 2 = x := by linear_combination hx' + a ^ 2 * h₂
    apply Point.ext
    rw [hd, hh, hx'', hy]

end

section

open Limits WeierstrassCurve.Projective CartesianMonoidalCategory
open scoped WeierstrassCurve.Projective MonObj GrpObj

section
variable {R T : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharP R 2]
  [CommRing T] [IsDomain T] [IsNoetherianRing T] [CharP T 2]
  (f : R →+* T) (a : R)

def cubicSquareMap : cubicSquare (f a) ⟶ cubicSquare a :=
  pullback.lift (pullback.fst _ _ ≫ cubicMap f a) (pullback.snd _ _ ≫ cubicMap f a) (by
    simp only [Category.assoc, (cubicMap_isPullback f a).w, pullback.condition_assoc])

theorem cubicMul_change :
    (cubicMul (f a)).left ≫ cubicMap f a = cubicSquareMap f a ≫ (cubicMul a).left := by
  letI : IsReduced (cubicOver (f a) ⊗ cubicOver (f a)).left := cubicSquare_reduced (f a)
  letI : IsProper (cubicStructure a) := cubicProper a
  apply ext_of_fromSpecResidueField_eq _ _ (cubicStructure a) Set.univ dense_univ
  · intro s _
    let p := (cubicSquare (f a)).fromSpecResidueField s
    obtain ⟨g,hg⟩ := Spec.map_surjective
      (p ≫ (cubicOver (f a) ⊗ cubicOver (f a)).hom)
    let q : fieldOver g.hom ⟶ cubicOver (f a) ⊗ cubicOver (f a) := Over.homMk p hg.symm
    obtain ⟨P,hP⟩ := cubicFieldToHom_surj g.hom (f a) (q ≫ fst _ _)
    obtain ⟨Q,hQ⟩ := cubicFieldToHom_surj g.hom (f a) (q ≫ snd _ _)
    have hq : q = lift (cubicFieldToHom g.hom (f a) P) (cubicFieldToHom g.hom (f a) Q) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, hP]
      · rw [lift_snd, hQ]
    have e :
        q.left ≫ cubicSquareMap f a =
          (lift (cubicFieldToHom (g.hom.comp f) a P) (cubicFieldToHom (g.hom.comp f) a Q)).left := by
      apply pullback.hom_ext
      · change _ = _ ≫ (fst (cubicOver a) (cubicOver a)).left
        rw [← Over.comp_left, lift_fst]
        rw [Category.assoc, cubicSquareMap, pullback.lift_fst, ← Category.assoc]
        change (q ≫ fst _ _).left ≫ cubicMap f a = _
        rw [← hP, cubicFieldToHom_change]
      · change _ = _ ≫ (snd (cubicOver a) (cubicOver a)).left
        rw [← Over.comp_left, lift_snd]
        rw [Category.assoc, cubicSquareMap, pullback.lift_snd, ← Category.assoc]
        change (q ≫ snd _ _).left ≫ cubicMap f a = _
        rw [← hQ, cubicFieldToHom_change]
    change q.left ≫ (cubicMul (f a)).left ≫ cubicMap f a =
      q.left ≫ cubicSquareMap f a ≫ (cubicMul a).left
    conv_lhs =>
      rw [← Category.assoc, ← Over.comp_left, hq, cubicMul_field, cubicFieldToHom_change]
    rw [← Category.assoc, e, ← Over.comp_left, cubicMul_field]
  · have h := Over.w (cubicMul (f a))
    have h' := Over.w (cubicMul a)
    change (cubicMul (f a)).left ≫ cubicStructure (f a) = _ at h
    change (cubicMul a).left ≫ cubicStructure a = _ at h'
    rw [Category.assoc, Category.assoc, (cubicMap_isPullback f a).w, ← Category.assoc, h, h']
    change _ = cubicSquareMap f a ≫ pullback.fst _ _ ≫ cubicStructure a
    rw [cubicSquareMap, pullback.lift_fst_assoc, Category.assoc, (cubicMap_isPullback f a).w]
    rfl

end

section
open Functor

section
variable {R T : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharP R 2]
  [CommRing T] [IsDomain T] [IsNoetherianRing T] [CharP T 2]
  (f : R →+* T) (a : R)

set_option maxHeartbeats 1000000 in
theorem cubicCommGrp_change :
    Nonempty (((Over.pullback (Spec.map (CommRingCat.ofHom f))).mapCommGrp).obj
      (cubicCommGrp a) ≅ cubicCommGrp (f a)) := by
  let d := Spec.map (CommRingCat.ofHom f)
  let F := Over.pullback d
  let P := F.mapCommGrp.obj (cubicCommGrp a)
  let Q := cubicCommGrp (f a)
  let e : cubicOver (f a) ≅ F.obj (cubicOver a) := Over.isoMk (cubicMap_isPullback f a).isoPullback
    (IsPullback.isoPullback_hom_snd (cubicMap_isPullback f a))
  let eLeft : cubicScheme (f a) ⟶ pullback (cubicStructure a) d := e.hom.left
  let eTensor : cubicSquare (f a) ⟶
      pullback (pullback.snd (cubicStructure a) d) (pullback.snd (cubicStructure a) d) :=
    (e.hom ⊗ₘ e.hom).left
  let compare : pullback (pullback.snd (cubicStructure a) d) (pullback.snd (cubicStructure a) d) ⟶
      pullback (pullback.fst (cubicStructure a) (cubicStructure a) ≫ cubicStructure a) d :=
    (LaxMonoidal.μ F (cubicOver a) (cubicOver a)).left
  let mult : pullback (pullback.fst (cubicStructure a) (cubicStructure a) ≫ cubicStructure a) d ⟶
      pullback (cubicStructure a) d := (F.map (cubicMul a)).left
  have e_fst : eLeft ≫ pullback.fst (cubicStructure a) d = cubicMap f a :=
    IsPullback.isoPullback_hom_fst (cubicMap_isPullback f a)
  refine ⟨(CommGrp.mkIso (G := Q) (H := P) e ?_ ?_).symm⟩
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · let unitMap : Spec (.of T) ⟶ pullback (𝟙 (Spec (.of R))) d := (LaxMonoidal.ε F).left
      let newUnit : pullback (𝟙 (Spec (.of R))) d ⟶ pullback (cubicStructure a) d :=
        (F.map (cubicOne a)).left
      have hu : newUnit ≫ pullback.fst (cubicStructure a) d =
          pullback.fst (𝟙 (Spec (.of R))) d ≫ cubicInfinity a := pullback.lift_fst _ _ _
      have hunit : unitMap ≫ pullback.fst (𝟙 (Spec (.of R))) d = d := by
        have hε : unitMap = inv (pullback.snd (𝟙 (Spec (.of R))) d) := Over.ε_pullback_left
        rw [hε, ← Category.comp_id (pullback.fst (𝟙 (Spec (.of R))) d),
          pullback.condition, IsIso.inv_hom_id_assoc]
      change (cubicInfinity (f a) ≫ eLeft) ≫ pullback.fst (cubicStructure a) d =
        (unitMap ≫ newUnit) ≫ pullback.fst (cubicStructure a) d
      rw [Category.assoc, e_fst, Category.assoc, hu, ← Category.assoc, hunit]
      exact cubicInfinity_map f a
    · exact (Over.w (cubicOne (f a) ≫ e.hom)).trans (Over.w (η[P.X])).symm
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · let proj := pullback.fst
          (pullback.fst (cubicStructure a) (cubicStructure a) ≫ cubicStructure a) d
      have hmult : mult ≫ pullback.fst (cubicStructure a) d = proj ≫ (cubicMul a).left := by
        exact pullback.lift_fst _ _ _
      have ht₁ : eTensor ≫ pullback.fst _ _ =
          pullback.fst (cubicStructure (f a)) (cubicStructure (f a)) ≫ eLeft :=
        Over.tensorHom_left_fst _ _ e.hom e.hom
      have ht₂ : eTensor ≫ pullback.snd _ _ =
          pullback.snd (cubicStructure (f a)) (cubicStructure (f a)) ≫ eLeft :=
        Over.tensorHom_left_snd _ _ e.hom e.hom
      have hc₁ : compare ≫ proj ≫ pullback.fst (cubicStructure a) (cubicStructure a) =
          pullback.fst _ _ ≫ pullback.fst (cubicStructure a) d :=
        Over.μ_pullback_left_fst_fst' _ _
      have hc₂ : compare ≫ proj ≫ pullback.snd (cubicStructure a) (cubicStructure a) =
          pullback.snd _ _ ≫ pullback.fst (cubicStructure a) d :=
        Over.μ_pullback_left_fst_snd' _ _
      have hs : eTensor ≫ compare ≫ proj = cubicSquareMap f a := by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, hc₁, ← Category.assoc, ht₁,
            Category.assoc, e_fst, cubicSquareMap, pullback.lift_fst]
        · rw [Category.assoc, Category.assoc, hc₂, ← Category.assoc, ht₂,
            Category.assoc, e_fst, cubicSquareMap, pullback.lift_snd]
      change ((cubicMul (f a)).left ≫ eLeft) ≫ pullback.fst (cubicStructure a) d =
        (eTensor ≫ compare ≫ mult) ≫ pullback.fst (cubicStructure a) d
      rw [Category.assoc, e_fst, cubicMul_change, Category.assoc, Category.assoc, hmult]
      simpa only [Category.assoc] using congrArg (fun p => p ≫ (cubicMul a).left) hs.symm
    · exact (Over.w (cubicMul (f a) ≫ e.hom)).trans (Over.w ((e.hom ⊗ₘ e.hom) ≫ μ[P.X])).symm

end

end

section
open Polynomial

def CubicTorsion {F : Type u} [Field F] [CharP F 2] (a : F) :=
  {P : (projectiveEquation a).Point // P + P = -P}

theorem cubicQuarticFinite {F : Type u} [Field F] (c : F) :
    Finite {x : F // x ^ 4 + x = c} := by
  let p : F[X] := X ^ 4 + X - C c
  have hp : p ≠ 0 := by
    intro h
    have h' := congrArg (fun p : F[X] => p.coeff 4) h
    simp [p, coeff_X_pow, coeff_X, coeff_C] at h'
  have hs : {x : F | x ^ 4 + x = c} = {x : F | IsRoot p x} := by
    ext x
    simp [p, IsRoot, sub_eq_zero]
  rw [show {x : F // x ^ 4 + x = c} = {x : F | x ^ 4 + x = c} from rfl, hs]
  exact finite_setOfPred_isRoot hp

theorem cubicQuadraticFinite {F : Type u} [Field F] (c : F) :
    Finite {y : F // y ^ 2 + y = c} := by
  let p : F[X] := X ^ 2 + X - C c
  have hp : p ≠ 0 := by
    intro h
    have h' := congrArg (fun p : F[X] => p.coeff 2) h
    simp [p, coeff_X_pow, coeff_X, coeff_C] at h'
  have hs : {y : F | y ^ 2 + y = c} = {y : F | IsRoot p y} := by
    ext x
    simp [p, IsRoot, sub_eq_zero]
  rw [show {y : F // y ^ 2 + y = c} = {y : F | y ^ 2 + y = c} from rfl, hs]
  exact finite_setOfPred_isRoot hp

theorem cubicAffine_nonsingular {F : Type u} [Field F] [CharP F 2] (a x y : F)
    (h : y ^ 2 + y = x ^ 3 + a * x) : (projectiveEquation a).Nonsingular ![x,y,1] := by
  apply Addition.cubicAdd_nonsingular
  · apply (Addition.cubicAdd_equation_iff a _).mpr
    simpa using h
  · intro e
    exact one_ne_zero (congrFun e (2 : Fin 3))

theorem cubicAffine_exists {F : Type u} [Field F] [CharP F 2] [IsSepClosed F] (a : F) :
    ∃ (x y : F), x ^ 4 + x = a ^ 2 ∧ y ^ 2 + y = x ^ 3 + a * x := by
  obtain ⟨x,hx⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    2 4 (1 : F) 1 (-(a ^ 2)) (by decide) (by decide) one_ne_zero
  have hx' : x ^ 4 + x = a ^ 2 := by simpa [one_mul, ← sub_eq_add_neg, sub_eq_zero] using hx
  obtain ⟨y,hy⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    2 2 (1 : F) 1 (-(x ^ 3 + a * x)) (by decide) (by decide) one_ne_zero
  exact ⟨x, y, hx', by linear_combination hy⟩

theorem cubicTorsionFinite {F : Type u} [Field F] [CharP F 2] (a : F) :
    Finite (CubicTorsion a) := by
  let T := Σ x : {x : F // x ^ 4 + x = a ^ 2}, {y : F // y ^ 2 + y = x.val ^ 3 + a * x.val}
  letI : Finite {x : F // x ^ 4 + x = a ^ 2} := cubicQuarticFinite _
  letI (x : {x : F // x ^ 4 + x = a ^ 2}) :
      Finite {y : F // y ^ 2 + y = x.val ^ 3 + a * x.val} := cubicQuadraticFinite _
  let f : Option T → CubicTorsion a
    | none => ⟨0, by simp⟩
    | some ⟨x,y⟩ =>
      let h := cubicAffine_nonsingular a x.val y.val y.property
      ⟨Point.mk (point := ⟦![x.val,y.val,1]⟧) h, (cubicTorsion_affine a _ _ h).mpr x.property⟩
  apply Finite.of_surjective f
  intro U
  obtain ⟨P, ht⟩ := U
  rcases P with @⟨p,h⟩
  revert h ht
  refine Quotient.inductionOn p ?_
  intro v h ht
  by_cases hz : v 2 = 0
  · refine ⟨none, Subtype.ext ?_⟩
    exact (Point.ext (Quotient.sound (equiv_zero_of_Z_eq_zero h hz))).symm
  · let x := v 0 / v 2
    let y := v 1 / v 2
    have e : v ≈ ![x,y,1] := equiv_some_of_Z_ne_zero hz
    have h' := (nonsingular_of_equiv e).mp h
    have he : Point.mk (point := ⟦v⟧) h = Point.mk (point := ⟦![x,y,1]⟧) h' :=
      Point.ext (Quotient.sound e)
    rw [he] at ht
    have hx : x ^ 4 + x = a ^ 2 := (cubicTorsion_affine a x y h').mp ht
    have hy : y ^ 2 + y = x ^ 3 + a * x :=
      by simpa using (Addition.cubicAdd_equation_iff a ![x,y,1]).mp h'.1
    exact ⟨some ⟨⟨x,hx⟩,⟨y,hy⟩⟩, Subtype.ext he.symm⟩

end

def SchemeTorsion {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
    (Z : C) (G : CommGrp C) :=
  {p : Z ⟶ G.X // CartesianMonoidalCategory.lift p p ≫ μ[G.X] = p ≫ ι[G.X]}

def torsionPrecomp {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
    {Z W : C} (f : Z ⟶ W) (G : CommGrp C) : SchemeTorsion W G → SchemeTorsion Z G :=
  fun p => ⟨f ≫ p.val, by
    rw [← comp_lift_assoc, p.property, Category.assoc]⟩

def torsionPostcomp {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
    (Z : C) {G H : CommGrp C} (f : G ⟶ H) : SchemeTorsion Z G → SchemeTorsion Z H := by
  intro p
  let m : G.X ⟶ H.X := f.hom.hom.hom
  letI : IsMonHom m := f.hom.hom.isMonHom_hom
  refine ⟨p.val ≫ m, ?_⟩
  have hh : CartesianMonoidalCategory.lift (p.val ≫ m) (p.val ≫ m) = CartesianMonoidalCategory.lift p.val p.val ≫ (m ⊗ₘ m) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hh, Category.assoc, ← IsMonHom.mul_hom, ← Category.assoc, p.property,
    Category.assoc, GrpObj.inv_hom, Category.assoc]

theorem finiteTorsionIso {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
    (Z : C) {G H : CommGrp C} (e : G ≅ H) [Finite (SchemeTorsion Z H)] :
    Finite (SchemeTorsion Z G) := by
  apply Finite.of_injective (torsionPostcomp Z e.hom)
  intro p q h
  apply Subtype.ext
  let e' := (CommGrp.forget C).mapIso e
  apply (cancel_mono e'.hom).mp
  exact congrArg Subtype.val h

def cubicTorsionToScheme {K L : Type u} [Field K] [Field L] [CharP K 2] [CharP L 2]
    (f : K →+* L) (a : K) :
    CubicTorsion (f a) → SchemeTorsion (fieldOver f) (cubicCommGrp a) :=
  fun p => ⟨cubicFieldToHom f a p.val, by
    change CartesianMonoidalCategory.lift _ _ ≫ cubicMul a = _ ≫ cubicNeg a
    rw [cubicMul_field, cubicNeg_field, p.property]⟩

theorem cubicTorsionToScheme_surj {K L : Type u} [Field K] [Field L] [CharP K 2] [CharP L 2]
    (f : K →+* L) (a : K) : Function.Surjective (cubicTorsionToScheme f a) := by
  intro p
  obtain ⟨Q, hQ⟩ := cubicFieldToHom_surj f a p.val
  have h := p.property
  change CartesianMonoidalCategory.lift _ _ ≫ cubicMul a = _ ≫ cubicNeg a at h
  rw [← hQ, cubicMul_field, cubicNeg_field] at h
  exact ⟨⟨Q, cubicFieldToHom_inj f a h⟩, Subtype.ext hQ⟩

theorem schemeTorsionFinite {K L : Type u} [Field K] [Field L] [CharP K 2] [CharP L 2]
    (f : K →+* L) (a : K) :
    Finite (SchemeTorsion (fieldOver f) (cubicCommGrp a)) := by
  letI := cubicTorsionFinite (f a)
  exact Finite.of_surjective _ (cubicTorsionToScheme_surj f a)

def fieldSigma {K L : Type u} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) : fieldOver (algebraMap K L) ⟶ fieldOver (algebraMap K L) :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact σ.commutes x)

theorem cubicAffine_sigma {K L : Type u} [Field K] [Field L] [Algebra K L] [CharP K 2]
    (a : K) (σ : L ≃ₐ[K] L) (x y : L)
    (h : (projectiveEquation (algebraMap K L a)).Nonsingular ![x,y,1])
    (h' : (projectiveEquation (algebraMap K L a)).Nonsingular ![σ x,σ y,1]) :
    fieldSigma σ ≫ cubicFieldVec (algebraMap K L) a ![x,y,1] h =
      cubicFieldVec (algebraMap K L) a ![σ x,σ y,1] h' := by
  let f := algebraMap K L
  let v : Fin 3 → L := ![x,y,1]
  let v' : Fin 3 → L := ![σ x,σ y,1]
  have hv : MvPolynomial.aeval v (cubic a) = 0 := (@cubicPoint_equation _ _ _ _ f.toAlgebra a v).mpr h.1
  have hv' : MvPolynomial.aeval v' (cubic a) = 0 := (@cubicPoint_equation _ _ _ _ f.toAlgebra a v').mpr h'.1
  have hz : IsUnit (v 2) := isUnit_one
  have hz' : IsUnit (v' 2) := isUnit_one
  have hf : σ.toRingHom.comp f = f := by
    ext r
    exact σ.commutes r
  obtain ⟨hsv, he⟩ := @cubicPoint_map _ _ _ _ _ _ f.toAlgebra f.toAlgebra
    σ.toRingHom hf a v hv 2 hz
  have hcoords : σ.toRingHom ∘ v = v' := by
    funext i
    fin_cases i <;> simp [v, v']
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      @cubicPoint _ _ _ _ f.toAlgebra a v hv (cubicPoint_span v 2 hz) =
    @cubicPoint _ _ _ _ f.toAlgebra a v' hv' (cubicPoint_span v' 2 hz')
  rw [he]
  congr 1

theorem cubicAffine_x_inj {K L : Type u} [Field K] [Field L]
    (f : K →+* L) (a : K) (x y x' y' : L)
    (h : (projectiveEquation (f a)).Nonsingular ![x,y,1])
    (h' : (projectiveEquation (f a)).Nonsingular ![x',y',1])
    (e : cubicFieldVec f a ![x,y,1] h = cubicFieldVec f a ![x',y',1] h') :
    x = x' := by
  have H : Point.mk (point := ⟦![x,y,1]⟧) h = Point.mk (point := ⟦![x',y',1]⟧) h' := by
    apply cubicFieldToHom_inj f a
    exact e
  have E := congrArg Point.point H
  obtain ⟨u, hu⟩ := Quotient.exact E
  have h₁ : (u : L) = 1 := by
    simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using congrFun hu (2 : Fin 3)
  simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul, h₁] using (congrFun hu (0 : Fin 3)).symm

theorem noFiniteCubicCover {K : Type u} [Field K] [CharP K 2] (a : ℕ → K)
    (hsep : ∀ i j, i ≠ j → ∀ s : K, s ^ 4 + s ≠ (a i) ^ 2 - (a j) ^ 2)
    (n : ℕ) (reps : Fin n → CommGrp (Over (Spec (.of K))))
    (index : ℕ → Fin n) (iso : ∀ i, Nonempty (cubicCommGrp (a i) ≅ reps (index i))) :
    False := by
  let L := SeparableClosure K
  let f : K →+* L := algebraMap K L
  let Z := fieldOver f
  let G := L ≃ₐ[K] L
  letI : CharP L 2 := charTwo_of_hom f
  have hfixed (σ : G) (b : K) : σ (f b) = f b := σ.commutes b
  have hex (i : ℕ) : ∃ (x y : L), x ^ 4 + x = (f (a i)) ^ 2 ∧
      y ^ 2 + y = x ^ 3 + f (a i) * x := cubicAffine_exists (f (a i))
  choose x y hx hy using hex
  let ns (i : ℕ) := cubicAffine_nonsingular (f (a i)) (x i) (y i) (hy i)
  let P (i : ℕ) : SchemeTorsion Z (cubicCommGrp (a i)) :=
    cubicTorsionToScheme f (a i) ⟨Point.mk (point := ⟦![x i,y i,1]⟧) (ns i),
      (cubicTorsion_affine _ _ _ (ns i)).mpr (hx i)⟩
  let J := Set.range index
  let T (k : J) := SchemeTorsion Z (reps k.val)
  let e (i : ℕ) := (iso i).some
  letI (k : J) : Finite (T k) := by
    obtain ⟨i, hi⟩ := k.property
    letI := schemeTorsionFinite f (a i)
    exact finiteTorsionIso Z ((e i).trans (eqToIso (congrArg reps hi))).symm
  let ρ (σ : G) (k : J) : T k → T k := torsionPrecomp (fieldSigma σ) (reps k.val)
  let V := Set.range ρ
  have hcoordinate (i : ℕ) (σ τ : G) (hστ : ρ σ = ρ τ) : σ (x i) = τ (x i) := by
    let k : J := ⟨index i, ⟨i, rfl⟩⟩
    let e' := (CommGrp.forget _).mapIso (e i)
    let q : T k := torsionPostcomp Z (e i).hom (P i)
    have hq := congrArg (fun g : (k : J) → T k → T k => (g k q).val) hστ
    have hP : fieldSigma σ ≫ (P i).val = fieldSigma τ ≫ (P i).val := by
      apply (cancel_mono e'.hom).mp
      change fieldSigma σ ≫ ((P i).val ≫ e'.hom) =
        fieldSigma τ ≫ ((P i).val ≫ e'.hom) at hq
      exact (Category.assoc _ _ _).trans (hq.trans (Category.assoc _ _ _).symm)
    have hσ : (σ (y i)) ^ 2 + σ (y i) = (σ (x i)) ^ 3 + f (a i) * σ (x i) := by
      simpa only [map_add, map_pow, map_mul, hfixed σ (a i)] using congrArg σ (hy i)
    have hτ : (τ (y i)) ^ 2 + τ (y i) = (τ (x i)) ^ 3 + f (a i) * τ (x i) := by
      simpa only [map_add, map_pow, map_mul, hfixed τ (a i)] using congrArg τ (hy i)
    change fieldSigma σ ≫ cubicFieldVec f (a i) _ (ns i) =
      fieldSigma τ ≫ cubicFieldVec f (a i) _ (ns i) at hP
    rw [cubicAffine_sigma _ _ _ _ _ (cubicAffine_nonsingular _ _ _ hσ),
      cubicAffine_sigma _ _ _ _ _ (cubicAffine_nonsingular _ _ _ hτ)] at hP
    exact cubicAffine_x_inj _ _ _ _ _ _ _ _ hP
  let D := {d : L // d ^ 4 + d = 0}
  letI : Finite D := cubicQuarticFinite 0
  have hfour (s t : L) : (s - t) ^ 4 + (s - t) = (s ^ 4 + s) - (t ^ 4 + t) := by
    rw [show (s - t) ^ 4 = s ^ 4 - t ^ 4 by
      simpa only [show 2 ^ 2 = (4 : ℕ) by decide] using sub_pow_char_pow s t 2]
    ring
  have hroot (i : ℕ) (σ : G) : (σ (x i) - x i) ^ 4 + (σ (x i) - x i) = 0 := by
    have hσ : (σ (x i)) ^ 4 + σ (x i) = (f (a i)) ^ 2 := by
      simpa only [map_add, map_pow, hfixed σ (a i)] using congrArg σ (hx i)
    rw [hfour, hσ, hx, sub_self]
  let profile (i : ℕ) (w : V) : D :=
    let σ := w.property.choose
    ⟨σ (x i) - x i, hroot i σ⟩
  have hprofile (i : ℕ) (σ : G) : (profile i ⟨ρ σ, ⟨σ, rfl⟩⟩).val = σ (x i) - x i := by
    let w : V := ⟨ρ σ, ⟨σ, rfl⟩⟩
    change w.property.choose (x i) - x i = σ (x i) - x i
    rw [hcoordinate i _ _ w.property.choose_spec]
  have hinj : Function.Injective profile := by
    intro i j hij
    by_contra hne
    have hfix (σ : G) : σ (x i - x j) = x i - x j := by
      have h := congrArg (fun q : V → D => (q ⟨ρ σ, ⟨σ, rfl⟩⟩).val) hij
      rw [hprofile, hprofile] at h
      rw [map_sub]
      linear_combination h
    obtain ⟨s, hs⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed (k := K) (x i - x j)).mpr hfix)
    apply hsep i j hne s
    apply f.injective
    change f s = x i - x j at hs
    calc
      f (s ^ 4 + s) = (x i - x j) ^ 4 + (x i - x j) := by rw [map_add, map_pow, hs]
      _ = (x i ^ 4 + x i) - (x j ^ 4 + x j) := hfour _ _
      _ = f ((a i) ^ 2 - (a j) ^ 2) := by rw [hx, hx, map_sub, map_pow, map_pow]
  letI : Finite ℕ := Finite.of_injective profile hinj
  exact not_finite ℕ

private theorem cubicAbelian (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CharP R 2] (a : R) :
    IsAbelianScheme (cubicCommGrp a) :=
  ⟨cubicSmooth a, cubicProper a, cubic_geometricallyConnected a⟩

end

variable {F : Type u} [Field F] [Finite F]

private abbrev infinityValuation : Valuation (RatFunc F) ℤᵐ⁰ := RatFunc.inftyValuation F

private theorem infinityValuation_X_pow (n : ℕ) :
    infinityValuation ((RatFunc.X : RatFunc F) ^ n) = exp (n : ℤ) := by
  simpa only [zpow_natCast] using RatFunc.inftyValuation.X_zpow F (n : ℤ)

private theorem odd_square_powers_distinct (i j : ℕ) (hij : i ≠ j) (s : RatFunc F) :
    s ^ 4 + s ≠ ((RatFunc.X : RatFunc F) ^ (2 * i + 1)) ^ 2 -
      (RatFunc.X ^ (2 * j + 1)) ^ 2 := by
  intro hs
  have hp (k : ℕ) : infinityValuation (((RatFunc.X : RatFunc F) ^ (2 * k + 1)) ^ 2) =
      exp ((4 * k + 2 : ℕ) : ℤ) := by
    rw [← pow_mul, infinityValuation_X_pow]
    congr 2
    omega
  have hadd : infinityValuation (s ^ 4 + s) = exp ((4 * max i j + 2 : ℕ) : ℤ) := by
    rw [hs, sub_eq_add_neg]
    by_cases hlt : i < j
    · rw [infinityValuation.map_add_eq_of_lt_right, Valuation.map_neg, hp, max_eq_right hlt.le]
      rw [Valuation.map_neg, hp, hp, exp_lt_exp]
      omega
    · have hgt : j < i := by omega
      rw [infinityValuation.map_add_eq_of_lt_left, hp, max_eq_left hgt.le]
      rw [Valuation.map_neg, hp, hp, exp_lt_exp]
      omega
  have hpos : 1 < infinityValuation (s ^ 4 + s) := by
    rw [hadd, ← exp_zero, exp_lt_exp]
    omega
  have hsv : 1 < infinityValuation s := by
    by_contra! h
    exact (not_le_of_gt hpos) <| (infinityValuation.map_add _ _).trans
      (max_le (by rw [map_pow]; exact pow_le_one' h 4) h)
  have hs₀ : s ≠ 0 := by
    intro h
    simp [h] at hsv
  have hquartic : infinityValuation (s ^ 4 + s) = (infinityValuation s) ^ 4 := by
    rw [infinityValuation.map_add_eq_of_lt_left, map_pow]
    rw [map_pow]
    exact lt_self_pow₀ hsv (by decide)
  have hm : infinityValuation s = exp s.intDegree := RatFunc.inftyValuation_of_nonzero F hs₀
  rw [hquartic, hm, ← exp_nsmul, exp_inj] at hadd
  change (4 : ℕ) • s.intDegree = ((4 * max i j + 2 : ℕ) : ℤ) at hadd
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hadd
  omega

private def infinity : Place (RatFunc F) := by
  letI : IsCyclic (MonoidWithZeroHom.valueGroup (.ofClass (infinityValuation (F := F)))) := inferInstance
  letI : (infinityValuation (F := F)).IsNontrivial := inferInstanceAs (RatFunc.inftyValuation F).IsNontrivial
  exact ⟨infinityValuation.valuationSubring, inferInstance⟩

private theorem contains_X_of_ne_infinity (v : Place (RatFunc F)) (hne : v ≠ infinity (F := F)) :
    (RatFunc.X : (RatFunc F)) ∈ v.val := by
  by_contra hx
  apply hne
  apply Subtype.ext
  let V := v.val
  let w := V.valuation
  have hwt : 1 < w RatFunc.X :=
    lt_of_not_ge (fun h ↦ hx ((V.valuation_le_one_iff _).mp h))
  change V = (infinityValuation (F := F)).valuationSubring
  ext r
  by_cases hr : r = 0
  · simp [hr]
  have hp := Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
    (v := w) F hwt (RatFunc.num_ne_zero hr)
  have hq := Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
    (v := w) F hwt r.denom_ne_zero
  have hrw : w r = w RatFunc.X ^ r.num.natDegree / w RatFunc.X ^ r.denom.natDegree := by
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀]
    exact congrArg₂ (· / ·) hp hq
  rw [← V.valuation_le_one_iff, infinityValuation.mem_valuationSubring_iff, hrw]
  change _ ↔ RatFunc.inftyValuation F r ≤ 1
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero F hr,
    ← exp_zero, exp_le_exp, RatFunc.intDegree, sub_nonpos]
  rw [div_le_one₀ (pow_pos (zero_lt_one.trans hwt) _), pow_le_pow_iff_right₀ hwt]
  exact_mod_cast Iff.rfl

private theorem noCover (F : Type u) [Field F] [Finite F] [CharP F 2] :
    ¬ ∃ (n : ℕ) (reps : Fin n → Varieties 1 ({infinity} : Finset (Place (RatFunc F)))),
      ∀ A : Varieties 1 ({infinity} : Finset (Place (RatFunc F))),
        ∃ i : Fin n, Nonempty ((reps i).val ≅ A.val) := by
  classical
  rintro ⟨n, reps, covers⟩
  let a (i : ℕ) : RatFunc F := RatFunc.X ^ (2 * i + 1)
  let family (i : ℕ) : Varieties 1 ({infinity} : Finset (Place (RatFunc F))) := by
    refine ⟨cubicCommGrp (a i), cubicAbelian _ _, ?_, ?_⟩
    · change topologicalKrullDim (cubicScheme (a i)) = 1
      exact cubic_dimension _
    · intro v hv
      letI : IsDiscreteValuationRing (↥v.val) := v.property
      letI : CharP (↥v.val) 2 := v.val.subtype.charP v.val.subtype_injective 2
      let x : v.val := ⟨RatFunc.X, contains_X_of_ne_infinity v (by simpa using hv)⟩
      refine ⟨cubicCommGrp (x ^ (2 * i + 1)), cubicAbelian _ _, ?_⟩
      have hx : v.val.subtype x = RatFunc.X := rfl
      have hpow : v.val.subtype (x ^ (2 * i + 1)) = a i := by
        rw [map_pow, hx]
      let Good (z : RatFunc F) : Prop :=
        Nonempty (((Over.pullback (Spec.map (CommRingCat.ofHom v.val.subtype))).mapCommGrp).obj
          (cubicCommGrp (x ^ (2 * i + 1))) ≅ cubicCommGrp z)
      change Good (a i)
      exact (congrArg Good hpow).mp (cubicCommGrp_change v.val.subtype (x ^ (2 * i + 1)))
  let index (i : ℕ) := (covers (family i)).choose
  have hi (i : ℕ) : Nonempty (cubicCommGrp (a i) ≅ (reps (index i)).val) :=
    (covers (family i)).choose_spec.map Iso.symm
  exact noFiniteCubicCover a odd_square_powers_distinct n (fun k => (reps k).val) index hi

end

end OMA.Mo466015

open OMA.Mo466015 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466015.main) := by
  classical
  intro H
  exact noCover (ULift (ZMod 2)) (H (ULift (ZMod 2)) (RatFunc (ULift (ZMod 2))) 1 {infinity})
