import OMAStatements.S_mo_339990
import Mathlib

-- Problem: mo-339990
-- Upstream: https://mathoverflow.net/questions/339990
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_339990

open scoped TensorProduct Polynomial commutatorElement
open Algebra
open Polynomial (aeval)

universe u v

-- Lift the base field and the coordinate ring to independent universes.
def Q := ULift.{u} ℚ

noncomputable instance : Field Q.{u} := inferInstanceAs (Field (ULift.{u} ℚ))
instance : CharZero Q.{u} where
  cast_injective := by
    intro a b h
    let e : Q.{u} ≃+* ℚ := ULift.ringEquiv
    exact Nat.cast_injective (R := ℚ) (by simpa only [map_natCast] using congrArg e h)

def P := (ULift.{v} ℚ)[X]

noncomputable instance : CommRing P.{v} := inferInstanceAs (CommRing (ULift.{v} ℚ)[X])

abbrev A := P.{v} × P.{v}

noncomputable def coefficientEquiv : Q.{u} ≃+* ULift.{v} ℚ :=
  ULift.ringEquiv.trans ULift.ringEquiv.symm

noncomputable local instance polynomialAlgebra : Algebra Q.{u} P.{v} :=
  (show Q.{u} →+* P.{v} from Polynomial.C.comp coefficientEquiv.toRingHom).toAlgebra

noncomputable def polynomialEquiv : Q.{u}[X] ≃ₐ[Q.{u}] P.{v} where
  __ := (show Q.{u}[X] ≃+* P.{v} from Polynomial.mapEquiv coefficientEquiv)
  commutes' r := by
    change Polynomial.map coefficientEquiv.toRingHom (Polynomial.C r) =
      Polynomial.C (coefficientEquiv r)
    exact Polynomial.map_C _

noncomputable def evaluate {D : Type*} [CommRing D] [Algebra Q.{u} D] (x : D) :
    P.{v} →ₐ[Q.{u}] D := (aeval x).comp polynomialEquiv.symm.toAlgHom

lemma polynomialEquiv_X : polynomialEquiv (Polynomial.X : Q.{u}[X]) = (show P.{v} from Polynomial.X) :=
  Polynomial.map_X _

lemma evaluate_X {D : Type*} [CommRing D] [Algebra Q.{u} D] (x : D) :
    evaluate x (show P.{v} from Polynomial.X) = x := by
  change (aeval x) (polynomialEquiv.symm (show P.{v} from Polynomial.X)) = x
  rw [← polynomialEquiv_X, AlgEquiv.symm_apply_apply, Polynomial.aeval_X]

-- The two factors are the translation and reflection components.
noncomputable def indicator : A.{v} := (1, 0)
noncomputable def sign : A.{v} := (1, -1)
noncomputable def coordinate : A.{v} := (Polynomial.X, Polynomial.X)

lemma sign_sq : sign * sign = 1 := by
  ext <;> norm_num [sign]

lemma sign_eq : sign = 2 * indicator - 1 := by
  ext <;> norm_num [sign, indicator]

noncomputable def fromIdempotent {D : Type*} [CommRing D] [Algebra Q.{u} D]
    (e x : D) (he : e * e = e) : A.{v} →ₐ[Q.{u}] D where
  toFun p := e * evaluate x p.1 + (1 - e) * evaluate x p.2
  map_one' := by change e * evaluate x 1 + (1 - e) * evaluate x 1 = 1; simp
  map_zero' := by change e * evaluate x 0 + (1 - e) * evaluate x 0 = 0; simp
  map_mul' p q := by
    change e * evaluate x (p.1 * q.1) + (1 - e) * evaluate x (p.2 * q.2) = _
    simp only [map_mul]
    linear_combination ((evaluate x p.1 - evaluate x p.2) * (evaluate x q.2 - evaluate x q.1)) * he
  map_add' p q := by
    change e * evaluate x (p.1 + q.1) + (1 - e) * evaluate x (p.2 + q.2) = _
    simp only [map_add]
    ring
  commutes' r := by
    change e * evaluate x (algebraMap Q.{u} P.{v} r) +
      (1 - e) * evaluate x (algebraMap Q.{u} P.{v} r) = _
    rw [AlgHom.commutes]
    ring

lemma fromIdempotent_indicator {D : Type*} [CommRing D] [Algebra Q.{u} D]
    (e x : D) (he : e * e = e) : fromIdempotent e x he indicator = e := by
  change e * evaluate x 1 + (1 - e) * evaluate x 0 = e
  simp

lemma fromIdempotent_coordinate {D : Type*} [CommRing D] [Algebra Q.{u} D]
    (e x : D) (he : e * e = e) : fromIdempotent e x he coordinate = x := by
  change e * evaluate x Polynomial.X + (1 - e) * evaluate x Polynomial.X = x
  simp [evaluate_X, sub_mul]

lemma rational_two_inv {D : Type*} [CommRing D] [Algebra Q.{u} D] :
    (2 : D) * algebraMap Q.{u} D (1 / 2) = 1 := by
  rw [← map_ofNat (algebraMap Q.{u} D), ← map_mul, one_div, mul_inv_cancel₀ two_ne_zero, map_one]

noncomputable def fromGenerators {D : Type*} [CommRing D] [Algebra Q.{u} D]
    (s x : D) (hs : s * s = 1) : A.{v} →ₐ[Q.{u}] D :=
  fromIdempotent ((s + 1) * algebraMap Q.{u} D (1 / 2)) x (by
    have h := rational_two_inv (D := D)
    linear_combination (algebraMap Q.{u} D (1 / 2)) ^ 2 * hs +
      ((s + 1) * algebraMap Q.{u} D (1 / 2)) * h)

lemma fromGenerators_sign {D : Type*} [CommRing D] [Algebra Q.{u} D]
    (s x : D) (hs : s * s = 1) : fromGenerators s x hs sign = s := by
  rw [sign_eq, map_sub, map_mul, map_ofNat, map_one, fromGenerators, fromIdempotent_indicator]
  linear_combination (s + 1) * rational_two_inv (D := D)

lemma fromGenerators_coordinate {D : Type*} [CommRing D] [Algebra Q.{u} D]
    (s x : D) (hs : s * s = 1) : fromGenerators s x hs coordinate = x := by
  apply fromIdempotent_coordinate

lemma hom_ext {D : Type*} [CommRing D] [Algebra Q.{u} D] {f g : A.{v} →ₐ[Q.{u}] D}
    (hs : f sign = g sign) (hx : f coordinate = g coordinate) : f = g := by
  have he : f indicator = g indicator := by
    simp only [sign_eq, map_sub, map_mul, map_ofNat, map_one] at hs
    linear_combination algebraMap Q.{u} D (1 / 2) * hs -
      (f indicator - g indicator) * rational_two_inv (D := D)
  have hd (p : P.{v}) : f (p,p) = g (p,p) := by
    let diagonal : P.{v} →ₐ[Q.{u}] A.{v} := (AlgHom.id _ _).prod (AlgHom.id _ _)
    have heq : f.comp (diagonal.comp polynomialEquiv.toAlgHom) =
        g.comp (diagonal.comp polynomialEquiv.toAlgHom) := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, polynomialEquiv_X]
      exact hx
    simpa [diagonal] using AlgHom.congr_fun heq (polynomialEquiv.symm p)
  ext p : 1
  have hp : p = indicator * (p.1,p.1) + (1 - indicator) * (p.2,p.2) := by
    ext <;> simp [indicator]
  conv_lhs => rw [hp]
  conv_rhs => rw [hp]
  simp only [map_add, map_sub, map_mul, map_one, he, hd]

-- Multiplication of points has coordinates (s * t, x + s * y).
noncomputable def comultiplication : A.{v} →ₐ[Q.{u}] A.{v} ⊗[Q.{u}] A.{v} :=
  fromGenerators (sign ⊗ₜ[Q.{u}] sign) (coordinate ⊗ₜ[Q.{u}] 1 + sign ⊗ₜ[Q.{u}] coordinate) (by
    rw [Algebra.TensorProduct.tmul_mul_tmul, sign_sq, ← Algebra.TensorProduct.one_def])

lemma comultiplication_sign : comultiplication sign = sign ⊗ₜ[Q.{u}] sign := by
  apply fromGenerators_sign

lemma comultiplication_coordinate :
    comultiplication coordinate = coordinate ⊗ₜ[Q.{u}] 1 + sign ⊗ₜ[Q.{u}] coordinate := by
  apply fromGenerators_coordinate

noncomputable def counit : A.{v} →ₐ[Q.{u}] Q.{u} := fromGenerators 1 0 (one_mul _)

lemma counit_sign : counit sign = 1 := by apply fromGenerators_sign
lemma counit_coordinate : counit coordinate = 0 := by apply fromGenerators_coordinate

noncomputable def antipode : A.{v} →ₐ[Q.{u}] A.{v} := fromGenerators sign (-(sign * coordinate)) sign_sq

lemma antipode_sign : antipode sign = sign := by apply fromGenerators_sign
lemma antipode_coordinate : antipode coordinate = -(sign * coordinate) := by
  apply fromGenerators_coordinate

noncomputable instance bialgebra : Bialgebra Q.{u} A.{v} := by
  refine Bialgebra.ofAlgHom comultiplication counit ?_ ?_ ?_
  · refine hom_ext (D := A.{v} ⊗[Q.{u}] (A.{v} ⊗[Q.{u}] A.{v})) ?_ ?_
    all_goals
      simp [comultiplication_sign, comultiplication_coordinate, TensorProduct.add_tmul,
        TensorProduct.tmul_add, Algebra.TensorProduct.one_def, add_assoc]
  · refine hom_ext ?_ ?_
    all_goals simp [comultiplication_sign, comultiplication_coordinate, counit_sign, counit_coordinate]
  · refine hom_ext ?_ ?_
    all_goals simp [comultiplication_sign, comultiplication_coordinate, counit_sign, counit_coordinate,
      Algebra.TensorProduct.rid_symm_apply]

noncomputable instance hopfAlgebra : HopfAlgebra Q.{u} A.{v} := by
  refine HopfAlgebra.ofAlgHom antipode (hom_ext ?_ ?_) (hom_ext ?_ ?_)
  all_goals
    simp only [AlgHom.comp_apply, show Bialgebra.comulAlgHom Q.{u} A.{v} = comultiplication from rfl,
      show Bialgebra.counitAlgHom Q.{u} A.{v} = counit from rfl,
      comultiplication_sign, comultiplication_coordinate, map_add, Algebra.TensorProduct.lift_tmul,
      AlgHom.id_apply, map_one, antipode_sign, antipode_coordinate,
      counit_sign, counit_coordinate, sign_sq, map_zero]
  · change antipode sign * sign = 1
    rw [antipode_sign, sign_sq]
  · change antipode coordinate * 1 + antipode sign * coordinate = 0
    rw [antipode_coordinate, antipode_sign, mul_one, neg_add_cancel]
  · rw [mul_one, mul_neg, ← mul_assoc, sign_sq, one_mul, add_neg_cancel]

noncomputable def productEquiv : (Bool → P.{v}) ≃ₐ[Q.{u}] A.{v} where
  toFun f := (f false, f true)
  invFun p b := if b then p.2 else p.1
  left_inv f := by funext b; cases b <;> rfl
  right_inv p := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

instance smooth : Algebra.Smooth Q.{u} A.{v} := by
  have : Algebra.FormallySmooth Q.{u} P.{v} := .of_equiv polynomialEquiv
  have : Algebra.FiniteType Q.{u} P.{v} := Algebra.FiniteType.equiv inferInstance polynomialEquiv
  exact ⟨Algebra.FormallySmooth.of_equiv productEquiv,
    (Algebra.FinitePresentation.of_finiteType (R := Q.{u}) (A := A.{v})).mp inferInstance⟩

abbrev K := AlgebraicClosure Q.{u}
abbrev BaseChange (F : Type u) (C : Type v) [Field F] [CommRing C] [Algebra F C] :=
  AlgebraicClosure F ⊗[F] C

open OMA.S_mo_339990 (GeometricPoints)

noncomputable def point (s : K.{u}) (hs : s * s = 1) (x : K.{u}) : GeometricPoints Q.{u} A.{v} :=
  WithConv.toConv (AlgHom.liftEquiv Q.{u} K.{u} A.{v} K.{u} (fromGenerators s x hs))

noncomputable def signValue (p : GeometricPoints Q.{u} A.{v}) : K.{u} := p.ofConv (1 ⊗ₜ[Q.{u}] sign)
noncomputable def coordinateValue (p : GeometricPoints Q.{u} A.{v}) : K.{u} := p.ofConv (1 ⊗ₜ[Q.{u}] coordinate)

lemma signValue_point (s : K.{u}) (hs : s * s = 1) (x : K.{u}) : signValue (point s hs x) = s := by
  change (1 : K.{u}) • fromGenerators s x hs sign = s
  rw [one_smul, fromGenerators_sign]

lemma coordinateValue_point (s : K.{u}) (hs : s * s = 1) (x : K.{u}) :
    coordinateValue (point s hs x) = x := by
  change (1 : K.{u}) • fromGenerators s x hs coordinate = x
  rw [one_smul, fromGenerators_coordinate]

lemma point_ext {p q : GeometricPoints Q.{u} A.{v}} (hs : signValue p = signValue q)
    (hx : coordinateValue p = coordinateValue q) : p = q := by
  apply WithConv.ofConv_injective
  apply (AlgHom.liftEquiv Q.{u} K.{u} A.{v} K.{u}).symm.injective
  exact hom_ext hs hx

lemma signValue_sq (p : GeometricPoints Q.{u} A.{v}) : signValue p * signValue p = 1 := by
  rw [signValue, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, sign_sq,
    ← Algebra.TensorProduct.one_def, map_one]

lemma signValue_one : signValue (1 : GeometricPoints Q.{u} A.{v}) = 1 := by
  change (1 : WithConv ((BaseChange Q.{u} A.{v}) →ₐ[K.{u}] K.{u})) (1 ⊗ₜ[Q.{u}] sign) = 1
  rw [AlgHom.convOne_apply, TensorProduct.counit_tmul]
  change counit sign • (1 : K.{u}) = 1
  rw [counit_sign, one_smul]

lemma coordinateValue_one : coordinateValue (1 : GeometricPoints Q.{u} A.{v}) = 0 := by
  change (1 : WithConv ((BaseChange Q.{u} A.{v}) →ₐ[K.{u}] K.{u})) (1 ⊗ₜ[Q.{u}] coordinate) = 0
  rw [AlgHom.convOne_apply, TensorProduct.counit_tmul]
  change counit coordinate • (1 : K.{u}) = 0
  rw [counit_coordinate, zero_smul]

lemma comul_sign_base : Coalgebra.comul (R := K.{u}) (1 ⊗ₜ[Q.{u}] sign : BaseChange Q.{u} A.{v}) =
    (1 ⊗ₜ[Q.{u}] sign : BaseChange Q.{u} A.{v}) ⊗ₜ[K.{u}] (1 ⊗ₜ[Q.{u}] sign : BaseChange Q.{u} A.{v}) := by
  rw [TensorProduct.comul_tmul, Bialgebra.comul_one]
  rw [show (Coalgebra.comul (R := Q.{u}) sign) = comultiplication sign from rfl,
    comultiplication_sign]
  rfl

lemma comul_coordinate_base : Coalgebra.comul (R := K.{u}) (1 ⊗ₜ[Q.{u}] coordinate : BaseChange Q.{u} A.{v}) =
    (1 ⊗ₜ[Q.{u}] coordinate : BaseChange Q.{u} A.{v}) ⊗ₜ[K.{u}] (1 : BaseChange Q.{u} A.{v}) +
      (1 ⊗ₜ[Q.{u}] sign : BaseChange Q.{u} A.{v}) ⊗ₜ[K.{u}] (1 ⊗ₜ[Q.{u}] coordinate : BaseChange Q.{u} A.{v}) := by
  rw [TensorProduct.comul_tmul, Bialgebra.comul_one]
  rw [show (Coalgebra.comul (R := Q.{u}) coordinate) = comultiplication coordinate from rfl,
    comultiplication_coordinate, TensorProduct.tmul_add, map_add]
  rfl

lemma signValue_mul (p q : GeometricPoints Q.{u} A.{v}) : signValue (p * q) = signValue p * signValue q := by
  change (p * q) (1 ⊗ₜ[Q.{u}] sign) = _
  rw [AlgHom.convMul_apply, comul_sign_base, Algebra.TensorProduct.lift_tmul]
  rfl

lemma coordinateValue_mul (p q : GeometricPoints Q.{u} A.{v}) :
    coordinateValue (p * q) = coordinateValue p + signValue p * coordinateValue q := by
  change (p * q) (1 ⊗ₜ[Q.{u}] coordinate) = _
  rw [AlgHom.convMul_apply, comul_coordinate_base, map_add,
    Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl


noncomputable def translation (x : K.{u}) : GeometricPoints Q.{u} A.{v} := point 1 (one_mul _) x
noncomputable def reflection : GeometricPoints Q.{u} A.{v} := point (-1) (by simp) 0

lemma translation_zero : translation.{u,v} 0 = 1 :=
  point_ext (by rw [translation, signValue_point, signValue_one])
    (by rw [translation, coordinateValue_point, coordinateValue_one])

lemma translation_mul (x y : K.{u}) : translation.{u,v} x * translation.{u,v} y = translation.{u,v} (x + y) := by
  apply point_ext <;>
    simp [translation, signValue_mul, coordinateValue_mul, signValue_point, coordinateValue_point]

lemma reflection_mul_translation (x : K.{u}) :
    reflection.{u,v} * translation.{u,v} x = translation.{u,v} (-x) * reflection := by
  apply point_ext <;>
    simp [reflection, translation, signValue_mul, coordinateValue_mul, signValue_point,
      coordinateValue_point]

lemma translation_inv (x : K.{u}) : (translation.{u,v} x)⁻¹ = translation.{u,v} (-x) := by
  refine inv_eq_of_mul_eq_one_right (G := (GeometricPoints Q.{u} A.{v})) ?_
  rw [translation_mul, add_neg_cancel, translation_zero.{u,v}]

lemma translation_commutator (x : K.{u}) : ⁅translation.{u,v} x, reflection.{u,v}⁆ = translation.{u,v} (x + x) := by
  rw [commutatorElement_def, translation_inv, mul_assoc (translation.{u,v} x),
    reflection_mul_translation, neg_neg, ← mul_assoc (translation.{u,v} x) (translation.{u,v} x) reflection.{u,v},
    mul_assoc (translation.{u,v} x * translation.{u,v} x), mul_inv_cancel, mul_one, translation_mul]

noncomputable local instance zariski : TopologicalSpace (GeometricPoints Q.{u} A.{v}) :=
  OMA.S_mo_339990.zariskiTopology Q.{u} A.{v}

noncomputable def spectrumPoint (p : GeometricPoints Q.{u} A.{v}) : PrimeSpectrum (BaseChange Q.{u} A.{v}) :=
  PrimeSpectrum.comap p.ofConv.toRingHom (IsLocalRing.closedPoint K.{u})

lemma mem_spectrumPoint (p : GeometricPoints Q.{u} A.{v}) (b : BaseChange Q.{u} A.{v}) :
    b ∈ (spectrumPoint p).asIdeal ↔ p.ofConv b = 0 := by
  change p.ofConv b ∈ IsLocalRing.maximalIdeal K.{u} ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

lemma isClosed_eval_zero (b : BaseChange Q.{u} A.{v}) : IsClosed {p : GeometricPoints Q.{u} A.{v} | p.ofConv b = 0} := by
  refine isClosed_induced_iff.mpr ⟨PrimeSpectrum.zeroLocus {b},
    PrimeSpectrum.isClosed_zeroLocus _, ?_⟩
  ext p
  change (spectrumPoint p ∈ PrimeSpectrum.zeroLocus {b}) ↔ _
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  exact mem_spectrumPoint p b

lemma isClosed_signValue (s : K.{u}) : IsClosed {p : GeometricPoints Q.{u} A.{v} | signValue p = s} := by
  convert isClosed_eval_zero ((1 ⊗ₜ[Q.{u}] sign : BaseChange Q.{u} A.{v}) - algebraMap K.{u} (BaseChange Q.{u} A.{v}) s) using 1
  ext p
  simp only [Set.mem_ofPred_eq, signValue, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]

lemma isClopen_positive : IsClopen {p : GeometricPoints Q.{u} A.{v} | signValue p = 1} := by
  refine ⟨isClosed_signValue 1, ?_⟩
  rw [← isClosed_compl_iff]
  convert isClosed_signValue (-1) using 1
  ext p
  change (¬ signValue p = 1) ↔ signValue p = -1
  constructor
  · intro hn
    exact (mul_self_eq_one_iff.mp (signValue_sq p)).resolve_left hn
  · intro h
    rw [h]
    exact fun h ↦ (two_ne_zero : (2 : K.{u}) ≠ 0) (by linear_combination -h)

lemma isClosed_identity : IsClosed ({1} : Set (GeometricPoints Q.{u} A.{v})) := by
  convert (isClosed_signValue 1).inter (isClosed_eval_zero (1 ⊗ₜ[Q.{u}] coordinate)) using 1
  ext p
  change p = 1 ↔ signValue p = 1 ∧ coordinateValue p = 0
  rw [← signValue_one, ← coordinateValue_one]
  exact ⟨fun h ↦ ⟨congrArg signValue h, congrArg coordinateValue h⟩,
    fun h ↦ point_ext h.1 h.2⟩

-- Pulling a regular function back along the translation family gives a polynomial.
noncomputable def translationPolynomials : BaseChange Q.{u} A.{v} →ₐ[K.{u}] K.{u}[X] :=
  AlgHom.liftEquiv Q.{u} K.{u} A.{v} K.{u}[X] (fromGenerators 1 (Polynomial.X : K.{u}[X]) (one_mul _))

lemma eval_translationPolynomials (x : K.{u}) (b : BaseChange Q.{u} A.{v}) :
    (translationPolynomials.{u,v} b).eval x = (translation.{u,v} x).ofConv b := by
  have h : (aeval x).comp translationPolynomials.{u,v} = (translation.{u,v} x).ofConv := by
    apply Algebra.TensorProduct.ext_ring
    apply hom_ext
    · change aeval x ((1 : K.{u}) • fromGenerators 1 (Polynomial.X : K.{u}[X]) (one_mul _) sign) =
        signValue (translation.{u,v} x)
      rw [one_smul, fromGenerators_sign, map_one, translation, signValue_point]
    · change aeval x ((1 : K.{u}) • fromGenerators 1 (Polynomial.X : K.{u}[X]) (one_mul _) coordinate) =
        coordinateValue (translation.{u,v} x)
      rw [one_smul, fromGenerators_coordinate, Polynomial.aeval_X, translation, coordinateValue_point]
  exact DFunLike.congr_fun h b

lemma continuous_translation : Continuous (fun x : CofiniteTopology K.{u} ↦
    translation.{u,v} (CofiniteTopology.of.symm x)) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x : CofiniteTopology K.{u} ↦ spectrumPoint (translation.{u,v} (CofiniteTopology.of.symm x)))
  rw [continuous_iff_isClosed]
  intro Z hZ
  obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Z).mp hZ
  apply CofiniteTopology.isClosed_iff.mpr
  by_cases hall : ∀ b ∈ S, translationPolynomials.{u,v} b = 0
  · left
    apply Set.eq_univ_of_forall
    intro x
    change ∀ b ∈ S, b ∈ (spectrumPoint (translation.{u,v} (CofiniteTopology.of.symm x))).asIdeal
    intro b hb
    rw [mem_spectrumPoint, ← eval_translationPolynomials, hall b hb, Polynomial.eval_zero]
  · right
    push Not at hall
    obtain ⟨b, hb, hne⟩ := hall
    refine ((Polynomial.finite_setOfPred_isRoot hne).preimage CofiniteTopology.of.symm.injective.injOn).subset ?_
    intro x hx
    change ∀ a ∈ S, a ∈ (spectrumPoint (translation.{u,v} (CofiniteTopology.of.symm x))).asIdeal at hx
    change (translationPolynomials.{u,v} b).eval (CofiniteTopology.of.symm x) = 0
    rw [eval_translationPolynomials, ← mem_spectrumPoint]
    exact hx b hb

lemma preconnected_translations : IsPreconnected (Set.range translation.{u,v}) := by
  have h := isPreconnected_range continuous_translation.{u,v}
  rwa [show (fun x : CofiniteTopology K.{u} ↦ translation.{u,v} (CofiniteTopology.of.symm x)) =
    translation.{u,v} ∘ CofiniteTopology.of.symm from rfl, Set.range_comp,
    CofiniteTopology.of.symm.surjective.range_eq, Set.image_univ] at h

lemma translation_mem_derived (x : K.{u}) : translation.{u,v} x ∈
    OMA.S_mo_339990.algebraicCommutator (Set.univ : Set (GeometricPoints Q.{u} A.{v})) Set.univ := by
  apply subset_closure
  apply Subgroup.subset_closure
  refine ⟨translation.{u,v} (x / 2), Set.mem_univ _, reflection.{u,v}, Set.mem_univ _, ?_⟩
  rw [translation_commutator, ← two_mul]
  congr 1
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ two_ne_zero]

lemma fails :
    let G0 := connectedComponent (1 : GeometricPoints Q.{u} A.{v})
    OMA.S_mo_339990.algebraicCommutator G0 G0 ≠
      connectedComponentIn (OMA.S_mo_339990.algebraicCommutator Set.univ Set.univ) (1 : GeometricPoints Q.{u} A.{v}) := by
  dsimp only
  have hsign (p : GeometricPoints Q.{u} A.{v}) (hp : p ∈ connectedComponent (1 : GeometricPoints Q.{u} A.{v})) : signValue p = 1 :=
    isClopen_positive.{u,v}.connectedComponent_subset (show signValue (1 : GeometricPoints Q.{u} A.{v}) = 1 from signValue_one) hp
  have hleft : OMA.S_mo_339990.algebraicCommutator (connectedComponent (1 : GeometricPoints Q.{u} A.{v}))
      (connectedComponent (1 : GeometricPoints Q.{u} A.{v})) ⊆ ({1} : Set (GeometricPoints Q.{u} A.{v})) := by
    apply closure_minimal _ isClosed_identity.{u,v}
    change Subgroup.closure {x : GeometricPoints Q.{u} A.{v} | ∃ p ∈ connectedComponent (1 : GeometricPoints Q.{u} A.{v}),
      ∃ q ∈ connectedComponent (1 : GeometricPoints Q.{u} A.{v}), ⁅p, q⁆ = x} ≤ ⊥
    apply (Subgroup.closure_le (⊥ : Subgroup (GeometricPoints Q.{u} A.{v}))).mpr
    rintro x ⟨p, hp, q, hq, rfl⟩
    apply Subgroup.mem_bot.mpr
    rw [commutatorElement_eq_one_iff_mul_comm]
    apply point_ext
    · rw [signValue_mul, signValue_mul, mul_comm]
    · rw [coordinateValue_mul, coordinateValue_mul, hsign p hp, hsign q hq,
        one_mul, one_mul, add_comm]
  have hright : translation.{u,v} 1 ∈
      connectedComponentIn (OMA.S_mo_339990.algebraicCommutator Set.univ Set.univ) (1 : GeometricPoints Q.{u} A.{v}) :=
    preconnected_translations.{u,v}.subset_connectedComponentIn ⟨0, translation_zero.{u,v}⟩
      (by rintro _ ⟨x, rfl⟩; exact translation_mem_derived x) ⟨1, rfl⟩
  intro heq
  have hbad : translation.{u,v} 1 = 1 := hleft (heq ▸ hright)
  have hcoord := congrArg coordinateValue hbad
  rw [translation, coordinateValue_point, coordinateValue_one] at hcoord
  exact one_ne_zero hcoord

end OMA.Aux_mo_339990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339990.main) := by
  intro h
  exact OMA.Aux_mo_339990.fails (h OMA.Aux_mo_339990.Q OMA.Aux_mo_339990.A)
