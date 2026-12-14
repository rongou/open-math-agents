import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Algebraic Hopf Pairing Between U(gl_n) and O(GL_n)

We formalize the purely algebraic construction and uniqueness of the canonical Hopf algebra
pairing between the universal enveloping algebra `U(gl_n)` of the general linear Lie algebra
`gl_n(R) = Mat_n(R)` and the coordinate Hopf algebra `O(GL_n) = R[t_{ij}, det(t)^{-1}]`,
over any commutative ring `R` and any natural number `n`, determined purely by generators
and relations.
-/

open scoped TensorProduct

namespace OMA.S_mo_58561

/-- The Lie ring structure on `n × n` matrices over `R` given by the commutator bracket. -/
instance instLieRingMatrix (R : Type*) [CommRing R] (n : ℕ) :
    LieRing (Matrix (Fin n) (Fin n) R) :=
  LieRing.ofAssociativeRing

/-- The universal enveloping algebra `U(gl_n)` over a commutative ring `R`. -/
abbrev Ugl (R : Type*) [CommRing R] (n : ℕ) :=
  UniversalEnvelopingAlgebra R (Matrix (Fin n) (Fin n) R)

/-- The comultiplication algebra homomorphism on `U(gl_n)`, sending each `X ∈ gl_n` to
`ι(X) ⊗ 1 + 1 ⊗ ι(X)`. -/
noncomputable def uglComulAlgHom (R : Type*) [CommRing R] (n : ℕ) :
    Ugl R n →ₐ[R] Ugl R n ⊗[R] Ugl R n :=
  letI : LieRing (Ugl R n) := LieRing.ofAssociativeRing
  letI : LieRing (Ugl R n ⊗[R] Ugl R n) := LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra.lift R
    { toFun := fun X =>
        UniversalEnvelopingAlgebra.ι R X ⊗ₜ[R] 1 + 1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R X
      map_add' := fun X Y => by
        simp [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
      map_smul' := fun r X => by
        simp [map_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
      map_lie' := fun {X Y} => by
        change UniversalEnvelopingAlgebra.ι R ⁅X, Y⁆ ⊗ₜ[R] 1 +
            1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R ⁅X, Y⁆ =
          (UniversalEnvelopingAlgebra.ι R X ⊗ₜ[R] 1 + 1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R X) *
          (UniversalEnvelopingAlgebra.ι R Y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R Y) -
          (UniversalEnvelopingAlgebra.ι R Y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R Y) *
          (UniversalEnvelopingAlgebra.ι R X ⊗ₜ[R] 1 + 1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R X)
        have hlie : UniversalEnvelopingAlgebra.ι R ⁅X, Y⁆ =
            UniversalEnvelopingAlgebra.ι R X * UniversalEnvelopingAlgebra.ι R Y -
            UniversalEnvelopingAlgebra.ι R Y * UniversalEnvelopingAlgebra.ι R X :=
          (UniversalEnvelopingAlgebra.ι R).map_lie X Y
        rw [hlie]
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel }

/-- The counit algebra homomorphism on `U(gl_n)`, sending each `X ∈ gl_n` to `0`. -/
noncomputable def uglCounitAlgHom (R : Type*) [CommRing R] (n : ℕ) : Ugl R n →ₐ[R] R :=
  letI : LieRing R := LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra.lift R (0 : Matrix (Fin n) (Fin n) R →ₗ⁅R⁆ R)

/-- The antipode anti-homomorphism `U(gl_n) →ₐ[R] U(gl_n)ᵐᵒᵖ`, sending `ι(X)` to `op (-ι(X))`. -/
noncomputable def uglAntipodeAlgHom (R : Type*) [CommRing R] (n : ℕ) :
    Ugl R n →ₐ[R] (Ugl R n)ᵐᵒᵖ :=
  letI : LieRing (Ugl R n) := LieRing.ofAssociativeRing
  letI : LieRing (Ugl R n)ᵐᵒᵖ := LieRing.ofAssociativeRing
  UniversalEnvelopingAlgebra.lift R
    { toFun := fun X => MulOpposite.op (-UniversalEnvelopingAlgebra.ι R X)
      map_add' := fun X Y => by simp [map_add, add_comm]
      map_smul' := fun r X => by simp [map_smul]
      map_lie' := fun {X Y} => by
        change MulOpposite.op (-UniversalEnvelopingAlgebra.ι R ⁅X, Y⁆) =
          MulOpposite.op (-UniversalEnvelopingAlgebra.ι R X) *
            MulOpposite.op (-UniversalEnvelopingAlgebra.ι R Y) -
          MulOpposite.op (-UniversalEnvelopingAlgebra.ι R Y) *
            MulOpposite.op (-UniversalEnvelopingAlgebra.ι R X)
        have hlie : UniversalEnvelopingAlgebra.ι R ⁅X, Y⁆ =
            UniversalEnvelopingAlgebra.ι R X * UniversalEnvelopingAlgebra.ι R Y -
            UniversalEnvelopingAlgebra.ι R Y * UniversalEnvelopingAlgebra.ι R X :=
          (UniversalEnvelopingAlgebra.ι R).map_lie X Y
        rw [hlie, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub]
        congr 1
        simp [neg_sub] }

/-- The standard Hopf algebra structure on `U(gl_n)`. -/
noncomputable instance instHopfAlgebraUgl (R : Type*) [CommRing R] (n : ℕ) :
    HopfAlgebra R (Ugl R n) where
  comul := (uglComulAlgHom R n).toLinearMap
  counit := (uglCounitAlgHom R n).toLinearMap
  coassoc := by
    let _ : LieRing (Ugl R n ⊗[R] (Ugl R n ⊗[R] Ugl R n)) := LieRing.ofAssociativeRing
    have h : (Algebra.TensorProduct.assoc R R R (Ugl R n) (Ugl R n) (Ugl R n)).toAlgHom.comp
        ((Algebra.TensorProduct.map (uglComulAlgHom R n) (AlgHom.id R (Ugl R n))).comp
          (uglComulAlgHom R n)) =
      (Algebra.TensorProduct.map (AlgHom.id R (Ugl R n)) (uglComulAlgHom R n)).comp
        (uglComulAlgHom R n) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro X
      simp [uglComulAlgHom, Algebra.TensorProduct.one_def, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
    ext u
    exact AlgHom.congr_fun h u
  rTensor_counit_comp_comul := by
    let _ : LieRing (R ⊗[R] Ugl R n) := LieRing.ofAssociativeRing
    have h : (Algebra.TensorProduct.map (uglCounitAlgHom R n) (AlgHom.id R (Ugl R n))).comp
          (uglComulAlgHom R n) =
        (Algebra.TensorProduct.includeRight : Ugl R n →ₐ[R] R ⊗[R] Ugl R n) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro X
      simp [uglComulAlgHom, uglCounitAlgHom]
    ext u
    exact AlgHom.congr_fun h u
  lTensor_counit_comp_comul := by
    let _ : LieRing (Ugl R n ⊗[R] R) := LieRing.ofAssociativeRing
    have h : (Algebra.TensorProduct.map (AlgHom.id R (Ugl R n)) (uglCounitAlgHom R n)).comp
          (uglComulAlgHom R n) =
        (Algebra.TensorProduct.includeLeft : Ugl R n →ₐ[R] Ugl R n ⊗[R] R) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro X
      simp [uglComulAlgHom, uglCounitAlgHom]
    ext u
    exact AlgHom.congr_fun h u
  comul_one := (uglComulAlgHom R n).map_one
  mul_compr₂_comul := by
    ext a b
    exact (uglComulAlgHom R n).map_mul a b
  counit_one := (uglCounitAlgHom R n).map_one
  mul_compr₂_counit := by
    ext a b
    exact (uglCounitAlgHom R n).map_mul a b
  antipode := (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (uglAntipodeAlgHom R n).toLinearMap
  mul_antipode_rTensor_comul := by
    ext u
    obtain ⟨t, rfl⟩ := RingCon.mk'_surjective (UniversalEnvelopingAlgebra.ringCon R
      (Matrix (Fin n) (Fin n) R)) u
    change LinearMap.mul' R (Ugl R n)
        (((MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ
          (uglAntipodeAlgHom R n).toLinearMap).rTensor (Ugl R n)
          (uglComulAlgHom R n (UniversalEnvelopingAlgebra.mkAlgHom R _ t))) =
      algebraMap R (Ugl R n) (uglCounitAlgHom R n (UniversalEnvelopingAlgebra.mkAlgHom R _ t))
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      simp [AlgHom.commutes, uglComulAlgHom, uglCounitAlgHom, uglAntipodeAlgHom,
        Algebra.TensorProduct.algebraMap_apply]
    | ι X =>
      have hmk : UniversalEnvelopingAlgebra.mkAlgHom R (Matrix (Fin n) (Fin n) R)
          (TensorAlgebra.ι R X) = UniversalEnvelopingAlgebra.ι R X := rfl
      rw [hmk]
      simp [uglComulAlgHom, uglCounitAlgHom, uglAntipodeAlgHom]
    | add x y hx hy =>
      simp only [map_add, hx, hy]
    | mul x y hx hy =>
      set a := UniversalEnvelopingAlgebra.mkAlgHom R (Matrix (Fin n) (Fin n) R) x
      set b := UniversalEnvelopingAlgebra.mkAlgHom R (Matrix (Fin n) (Fin n) R) y
      have hmul : UniversalEnvelopingAlgebra.mkAlgHom R (Matrix (Fin n) (Fin n) R) (x * y) =
          a * b := map_mul _ x y
      have hcm : uglComulAlgHom R n (a * b) = uglComulAlgHom R n a * uglComulAlgHom R n b :=
        map_mul (uglComulAlgHom R n) a b
      have hcu : uglCounitAlgHom R n (a * b) = uglCounitAlgHom R n a * uglCounitAlgHom R n b :=
        map_mul (uglCounitAlgHom R n) a b
      rw [hmul, hcm, hcu, map_mul (algebraMap R (Ugl R n))]
      set S : Ugl R n →ₗ[R] Ugl R n :=
        (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (uglAntipodeAlgHom R n).toLinearMap
      have hS_mul : ∀ p q : Ugl R n, S (p * q) = S q * S p := fun p q => by
        simp [S, map_mul]
      have hstep : ∀ (w z : Ugl R n ⊗[R] Ugl R n),
          LinearMap.mul' R (Ugl R n) (S.rTensor (Ugl R n) (w * z)) =
            (LinearMap.mul' R (Ugl R n) (S.rTensor (Ugl R n) w) |> fun m =>
              TensorProduct.lift (LinearMap.mk₂ R (fun u₁ u₂ => S u₁ * m * u₂)
                (fun _ _ _ => by simp [add_mul])
                (fun _ _ _ => by simp)
                (fun _ _ _ => by simp [mul_add])
                (fun _ _ _ => by simp)) z) := by
        intro w z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul y₁ y₂ =>
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul x₁ x₂ =>
            simp [Algebra.TensorProduct.tmul_mul_tmul, hS_mul, mul_assoc]
          | add w₁ w₂ hw₁ hw₂ =>
            simp [add_mul, mul_add, map_add, hw₁, hw₂]
        | add z₁ z₂ hz₁ hz₂ =>
          simp [mul_add, map_add, hz₁, hz₂]
      rw [hstep, hx]
      have hlift : ∀ z : Ugl R n ⊗[R] Ugl R n,
          TensorProduct.lift (LinearMap.mk₂ R
            (fun u₁ u₂ => S u₁ * algebraMap R (Ugl R n) (uglCounitAlgHom R n a) * u₂)
            (fun _ _ _ => by simp [add_mul])
            (fun _ _ _ => by simp)
            (fun _ _ _ => by simp [mul_add])
            (fun _ _ _ => by simp)) z =
          algebraMap R (Ugl R n) (uglCounitAlgHom R n a) *
            LinearMap.mul' R (Ugl R n) (S.rTensor (Ugl R n) z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul y₁ y₂ =>
          simp [Algebra.commutes, mul_assoc]
        | add z₁ z₂ hz₁ hz₂ =>
          simp [map_add, mul_add, hz₁, hz₂]
      dsimp only
      rw [hlift, hy]
  mul_antipode_lTensor_comul := by
    ext u
    obtain ⟨t, rfl⟩ := RingCon.mk'_surjective (UniversalEnvelopingAlgebra.ringCon R
      (Matrix (Fin n) (Fin n) R)) u
    change LinearMap.mul' R (Ugl R n)
        (((MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ
          (uglAntipodeAlgHom R n).toLinearMap).lTensor (Ugl R n)
          (uglComulAlgHom R n (UniversalEnvelopingAlgebra.mkAlgHom R _ t))) =
      algebraMap R (Ugl R n) (uglCounitAlgHom R n (UniversalEnvelopingAlgebra.mkAlgHom R _ t))
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      simp [AlgHom.commutes, uglComulAlgHom, uglCounitAlgHom, uglAntipodeAlgHom,
        Algebra.TensorProduct.algebraMap_apply]
    | ι X =>
      have hmk : UniversalEnvelopingAlgebra.mkAlgHom R (Matrix (Fin n) (Fin n) R)
          (TensorAlgebra.ι R X) = UniversalEnvelopingAlgebra.ι R X := rfl
      rw [hmk]
      simp [uglComulAlgHom, uglCounitAlgHom, uglAntipodeAlgHom]
    | add x y hx hy =>
      simp only [map_add, hx, hy]
    | mul x y hx hy =>
      set a := UniversalEnvelopingAlgebra.mkAlgHom R (Matrix (Fin n) (Fin n) R) x
      set b := UniversalEnvelopingAlgebra.mkAlgHom R (Matrix (Fin n) (Fin n) R) y
      have hmul : UniversalEnvelopingAlgebra.mkAlgHom R (Matrix (Fin n) (Fin n) R) (x * y) =
          a * b := map_mul _ x y
      have hcm : uglComulAlgHom R n (a * b) = uglComulAlgHom R n a * uglComulAlgHom R n b :=
        map_mul (uglComulAlgHom R n) a b
      have hcu : uglCounitAlgHom R n (a * b) = uglCounitAlgHom R n a * uglCounitAlgHom R n b :=
        map_mul (uglCounitAlgHom R n) a b
      rw [hmul, hcm, hcu, map_mul (algebraMap R (Ugl R n))]
      set S : Ugl R n →ₗ[R] Ugl R n :=
        (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (uglAntipodeAlgHom R n).toLinearMap
      have hS_mul : ∀ p q : Ugl R n, S (p * q) = S q * S p := fun p q => by
        simp [S, map_mul]
      have hstep : ∀ (w z : Ugl R n ⊗[R] Ugl R n),
          LinearMap.mul' R (Ugl R n) (S.lTensor (Ugl R n) (w * z)) =
            (LinearMap.mul' R (Ugl R n) (S.lTensor (Ugl R n) z) |> fun m =>
              TensorProduct.lift (LinearMap.mk₂ R (fun u₁ u₂ => u₁ * m * S u₂)
                (fun _ _ _ => by simp [add_mul])
                (fun _ _ _ => by simp)
                (fun _ _ _ => by simp [mul_add])
                (fun _ _ _ => by simp)) w) := by
        intro w z
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul x₁ x₂ =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul y₁ y₂ =>
            simp [Algebra.TensorProduct.tmul_mul_tmul, hS_mul, mul_assoc]
          | add z₁ z₂ hz₁ hz₂ =>
            simp [mul_add, add_mul, map_add, hz₁, hz₂]
        | add w₁ w₂ hw₁ hw₂ =>
          simp [add_mul, map_add, hw₁, hw₂]
      rw [hstep, hy]
      have hlift : ∀ w : Ugl R n ⊗[R] Ugl R n,
          TensorProduct.lift (LinearMap.mk₂ R
            (fun u₁ u₂ => u₁ * algebraMap R (Ugl R n) (uglCounitAlgHom R n b) * S u₂)
            (fun _ _ _ => by simp [add_mul])
            (fun _ _ _ => by simp)
            (fun _ _ _ => by simp [mul_add])
            (fun _ _ _ => by simp)) w =
          LinearMap.mul' R (Ugl R n) (S.lTensor (Ugl R n) w) *
            algebraMap R (Ugl R n) (uglCounitAlgHom R n b) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul x₁ x₂ =>
          simp [Algebra.commutes, mul_assoc]
        | add w₁ w₂ hw₁ hw₂ =>
          simp [map_add, add_mul, hw₁, hw₂]
      dsimp only
      rw [hlift, hx]

/-- The generic determinant polynomial `det(t_{ij})` in `R[t_{ij}]`. -/
noncomputable def detPoly (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) R :=
  Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j))

/-- The coordinate ring `O(GL_n) = R[t_{ij}, det(t)^{-1}]` as the localization of
`MvPolynomial (Fin n × Fin n) R` away from `detPoly R n`. -/
abbrev CoordRingGL (R : Type*) [CommRing R] (n : ℕ) :=
  Localization.Away (detPoly R n)

/-- The matrix coordinate function `t_{ij} ∈ O(GL_n)`. -/
noncomputable def coord (R : Type*) [CommRing R] (n : ℕ) (i j : Fin n) : CoordRingGL R n :=
  algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (MvPolynomial.X (i, j))

/-- The comultiplication algebra homomorphism on `O(GL_n)`, sending
`t_{ij} ↦ ∑ k, t_{ik} ⊗ t_{kj}`. -/
noncomputable def glComulAlgHom (R : Type*) [CommRing R] (n : ℕ) :
    CoordRingGL R n →ₐ[R] CoordRingGL R n ⊗[R] CoordRingGL R n :=
  let φ : MvPolynomial (Fin n × Fin n) R →ₐ[R] CoordRingGL R n ⊗[R] CoordRingGL R n :=
    MvPolynomial.aeval fun p : Fin n × Fin n =>
      ∑ k : Fin n, coord R n p.1 k ⊗ₜ[R] coord R n k p.2
  have hunit : IsUnit (φ (detPoly R n)) := by
    have hdet : φ (detPoly R n) =
        (Matrix.of fun i j : Fin n => ∑ k : Fin n, coord R n i k ⊗ₜ[R] coord R n k j).det := by
      have h1 := RingHom.map_det φ.toRingHom
        (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j))
      change φ (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det = _
      rw [show φ (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det =
          φ.toRingHom (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det from rfl, h1]
      congr 1
      ext i j
      simp [φ]
    have hmul : (Matrix.of fun i j : Fin n =>
          ∑ k : Fin n, coord R n i k ⊗ₜ[R] coord R n k j) =
        (Matrix.of fun i j : Fin n =>
          (Algebra.TensorProduct.includeLeft : CoordRingGL R n →ₐ[R] CoordRingGL R n ⊗[R] CoordRingGL R n) (coord R n i j)) *
        (Matrix.of fun i j : Fin n =>
          (Algebra.TensorProduct.includeRight : CoordRingGL R n →ₐ[R] CoordRingGL R n ⊗[R] CoordRingGL R n) (coord R n i j)) := by
      ext i j
      simp [Matrix.mul_apply, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hdet, hmul, Matrix.det_mul]
    have hu : IsUnit (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n)
        (detPoly R n)) :=
      IsLocalization.Away.algebraMap_isUnit (S := CoordRingGL R n) (detPoly R n)
    have hL : (Matrix.of fun i j : Fin n =>
        (Algebra.TensorProduct.includeLeft : CoordRingGL R n →ₐ[R] CoordRingGL R n ⊗[R] CoordRingGL R n) (coord R n i j)).det =
        (Algebra.TensorProduct.includeLeft : CoordRingGL R n →ₐ[R] CoordRingGL R n ⊗[R] CoordRingGL R n)
          (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (detPoly R n)) := by
      have h1 := RingHom.map_det
        ((Algebra.TensorProduct.includeLeft : CoordRingGL R n →ₐ[R]
          CoordRingGL R n ⊗[R] CoordRingGL R n).toRingHom.comp
          (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n)))
        (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j))
      rw [show (Algebra.TensorProduct.includeLeft : CoordRingGL R n →ₐ[R] CoordRingGL R n ⊗[R] CoordRingGL R n)
          (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (detPoly R n)) =
          ((Algebra.TensorProduct.includeLeft : CoordRingGL R n →ₐ[R]
            CoordRingGL R n ⊗[R] CoordRingGL R n).toRingHom.comp
            (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n)))
            (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det from rfl, h1]
      rfl
    have hR : (Matrix.of fun i j : Fin n =>
        (Algebra.TensorProduct.includeRight : CoordRingGL R n →ₐ[R] CoordRingGL R n ⊗[R] CoordRingGL R n) (coord R n i j)).det =
        (Algebra.TensorProduct.includeRight : CoordRingGL R n →ₐ[R] CoordRingGL R n ⊗[R] CoordRingGL R n)
          (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (detPoly R n)) := by
      have h1 := RingHom.map_det
        ((Algebra.TensorProduct.includeRight : CoordRingGL R n →ₐ[R]
          CoordRingGL R n ⊗[R] CoordRingGL R n).toRingHom.comp
          (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n)))
        (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j))
      rw [show (Algebra.TensorProduct.includeRight : CoordRingGL R n →ₐ[R] CoordRingGL R n ⊗[R] CoordRingGL R n)
          (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (detPoly R n)) =
          ((Algebra.TensorProduct.includeRight : CoordRingGL R n →ₐ[R]
            CoordRingGL R n ⊗[R] CoordRingGL R n).toRingHom.comp
            (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n)))
            (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det from rfl, h1]
      rfl
    rw [hL, hR]
    exact (hu.map _).mul (hu.map _)
  { toRingHom := IsLocalization.Away.lift (detPoly R n) hunit
    commutes' := fun r => by
      change IsLocalization.Away.lift (detPoly R n) hunit
          (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (MvPolynomial.C r)) = _
      rw [IsLocalization.Away.lift_eq]
      exact φ.commutes r }

/-- The counit algebra homomorphism on `O(GL_n)`, evaluating at the identity matrix. -/
noncomputable def glCounitAlgHom (R : Type*) [CommRing R] (n : ℕ) : CoordRingGL R n →ₐ[R] R :=
  let φ : MvPolynomial (Fin n × Fin n) R →ₐ[R] R :=
    MvPolynomial.aeval fun p : Fin n × Fin n => if p.1 = p.2 then (1 : R) else 0
  have hunit : IsUnit (φ (detPoly R n)) := by
    have hdet : φ (detPoly R n) = (1 : Matrix (Fin n) (Fin n) R).det := by
      have h1 := RingHom.map_det φ.toRingHom (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j))
      change φ (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det = _
      rw [show φ (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det =
          φ.toRingHom (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det from rfl, h1]
      congr 1
      ext i j
      simp [φ, Matrix.one_apply]
    rw [hdet, Matrix.det_one]
    exact isUnit_one
  { toRingHom := IsLocalization.Away.lift (detPoly R n) hunit
    commutes' := fun r => by
      change IsLocalization.Away.lift (detPoly R n) hunit
          (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (MvPolynomial.C r)) = _
      rw [IsLocalization.Away.lift_eq]
      exact φ.commutes r }

/-- The antipode algebra homomorphism on `O(GL_n)`, sending `t_{ij} ↦ det(t)^{-1} * adj(t)_{ij}`. -/
noncomputable def glAntipodeAlgHom (R : Type*) [CommRing R] (n : ℕ) :
    CoordRingGL R n →ₐ[R] CoordRingGL R n :=
  let detUnit : IsUnit (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n)
      (detPoly R n)) :=
    IsLocalization.Away.algebraMap_isUnit (S := CoordRingGL R n) (detPoly R n)
  let detInv : CoordRingGL R n := ↑(detUnit.unit⁻¹)
  let T : Matrix (Fin n) (Fin n) (CoordRingGL R n) := Matrix.of (coord R n)
  let Tinv : Matrix (Fin n) (Fin n) (CoordRingGL R n) := detInv • Matrix.adjugate T
  let φ : MvPolynomial (Fin n × Fin n) R →ₐ[R] CoordRingGL R n :=
    MvPolynomial.aeval fun p : Fin n × Fin n => Tinv p.1 p.2
  have hunit : IsUnit (φ (detPoly R n)) := by
    have hdet : φ (detPoly R n) = Tinv.det := by
      have h1 := RingHom.map_det φ.toRingHom (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j))
      change φ (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det = _
      rw [show φ (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det =
          φ.toRingHom (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det from rfl, h1]
      congr 1
      ext i j
      simp [φ]
    have hTdet : T.det = algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n)
        (detPoly R n) := by
      have h1 := RingHom.map_det
        (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n))
        (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j))
      rw [show algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (detPoly R n) =
          (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n))
            (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det from rfl, h1]
      rfl
    have hmul : Tinv * T = 1 := by
      rw [show Tinv * T = detInv • (Matrix.adjugate T * T) from Matrix.smul_mul _ _ _,
        Matrix.adjugate_mul, smul_smul, hTdet]
      have hinv : detInv * algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n)
          (detPoly R n) = 1 := detUnit.val_inv_mul
      rw [hinv, one_smul]
    rw [hdet]
    have hmul_det : Tinv.det * T.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact ⟨⟨Tinv.det, T.det, hmul_det, by rw [mul_comm, hmul_det]⟩, rfl⟩
  { toRingHom := IsLocalization.Away.lift (detPoly R n) hunit
    commutes' := fun r => by
      change IsLocalization.Away.lift (detPoly R n) hunit
          (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (MvPolynomial.C r)) = _
      rw [IsLocalization.Away.lift_eq]
      exact φ.commutes r }

/-- The standard Hopf algebra structure on `O(GL_n)`. -/
noncomputable instance instHopfAlgebraCoordRingGL (R : Type*) [CommRing R] (n : ℕ) :
    HopfAlgebra R (CoordRingGL R n) where
  comul := (glComulAlgHom R n).toLinearMap
  counit := (glCounitAlgHom R n).toLinearMap
  coassoc := by
    have h : (Algebra.TensorProduct.assoc R R R (CoordRingGL R n) (CoordRingGL R n)
        (CoordRingGL R n)).toAlgHom.comp
        ((Algebra.TensorProduct.map (glComulAlgHom R n) (AlgHom.id R (CoordRingGL R n))).comp
          (glComulAlgHom R n)) =
      (Algebra.TensorProduct.map (AlgHom.id R (CoordRingGL R n)) (glComulAlgHom R n)).comp
        (glComulAlgHom R n) := by
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (detPoly R n))
      apply MvPolynomial.ringHom_ext
      · intro r
        change (Algebra.TensorProduct.assoc R R R _ _ _)
            (Algebra.TensorProduct.map (glComulAlgHom R n) (AlgHom.id R _)
              (glComulAlgHom R n (algebraMap R (CoordRingGL R n) r))) =
          Algebra.TensorProduct.map (AlgHom.id R _) (glComulAlgHom R n)
            (glComulAlgHom R n (algebraMap R (CoordRingGL R n) r))
        simp [AlgHom.commutes, Algebra.TensorProduct.one_def]
      · intro p
        change (Algebra.TensorProduct.assoc R R R _ _ _)
            (Algebra.TensorProduct.map (glComulAlgHom R n) (AlgHom.id R _)
              (glComulAlgHom R n (coord R n p.1 p.2))) =
          Algebra.TensorProduct.map (AlgHom.id R _) (glComulAlgHom R n)
            (glComulAlgHom R n (coord R n p.1 p.2))
        have hcom : ∀ i j, glComulAlgHom R n (coord R n i j) =
            ∑ k : Fin n, coord R n i k ⊗ₜ[R] coord R n k j := fun i j => by
          simp [glComulAlgHom, coord, IsLocalization.Away.lift_eq]
        simp only [hcom, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          TensorProduct.sum_tmul, TensorProduct.tmul_sum, Algebra.TensorProduct.assoc_tmul]
        exact Finset.sum_comm
    ext f
    exact AlgHom.congr_fun h f
  rTensor_counit_comp_comul := by
    have h : (Algebra.TensorProduct.map (glCounitAlgHom R n) (AlgHom.id R (CoordRingGL R n))).comp
          (glComulAlgHom R n) =
        (Algebra.TensorProduct.includeRight :
          CoordRingGL R n →ₐ[R] R ⊗[R] CoordRingGL R n) := by
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (detPoly R n))
      apply MvPolynomial.ringHom_ext
      · intro r
        change Algebra.TensorProduct.map (glCounitAlgHom R n) (AlgHom.id R _)
            (glComulAlgHom R n (algebraMap R (CoordRingGL R n) r)) =
          (Algebra.TensorProduct.includeRight : CoordRingGL R n →ₐ[R] R ⊗[R] CoordRingGL R n)
            (algebraMap R (CoordRingGL R n) r)
        simp [AlgHom.commutes]
      · intro p
        have hcom : glComulAlgHom R n (coord R n p.1 p.2) =
            ∑ k : Fin n, coord R n p.1 k ⊗ₜ[R] coord R n k p.2 := by
          simp [glComulAlgHom, coord, IsLocalization.Away.lift_eq]
        have hcou : ∀ i j, glCounitAlgHom R n (coord R n i j) =
            if i = j then (1 : R) else 0 := fun i j => by
          simp [glCounitAlgHom, coord, IsLocalization.Away.lift_eq]
        change Algebra.TensorProduct.map (glCounitAlgHom R n) (AlgHom.id R _)
            (glComulAlgHom R n (coord R n p.1 p.2)) =
          (1 : R) ⊗ₜ[R] coord R n p.1 p.2
        simp only [hcom, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hcou]
        rw [Finset.sum_eq_single p.1]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hmem; exact absurd (Finset.mem_univ p.1) hmem
    ext f
    exact AlgHom.congr_fun h f
  lTensor_counit_comp_comul := by
    have h : (Algebra.TensorProduct.map (AlgHom.id R (CoordRingGL R n)) (glCounitAlgHom R n)).comp
          (glComulAlgHom R n) =
        (Algebra.TensorProduct.includeLeft :
          CoordRingGL R n →ₐ[R] CoordRingGL R n ⊗[R] R) := by
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (detPoly R n))
      apply MvPolynomial.ringHom_ext
      · intro r
        change Algebra.TensorProduct.map (AlgHom.id R _) (glCounitAlgHom R n)
            (glComulAlgHom R n (algebraMap R (CoordRingGL R n) r)) =
          (Algebra.TensorProduct.includeLeft : CoordRingGL R n →ₐ[R] CoordRingGL R n ⊗[R] R)
            (algebraMap R (CoordRingGL R n) r)
        simp [AlgHom.commutes]
      · intro p
        have hcom : glComulAlgHom R n (coord R n p.1 p.2) =
            ∑ k : Fin n, coord R n p.1 k ⊗ₜ[R] coord R n k p.2 := by
          simp [glComulAlgHom, coord, IsLocalization.Away.lift_eq]
        have hcou : ∀ i j, glCounitAlgHom R n (coord R n i j) =
            if i = j then (1 : R) else 0 := fun i j => by
          simp [glCounitAlgHom, coord, IsLocalization.Away.lift_eq]
        change Algebra.TensorProduct.map (AlgHom.id R _) (glCounitAlgHom R n)
            (glComulAlgHom R n (coord R n p.1 p.2)) =
          coord R n p.1 p.2 ⊗ₜ[R] (1 : R)
        simp only [hcom, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hcou]
        rw [Finset.sum_eq_single p.2]
        · simp
        · intro k _ hk; simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ p.2) hmem
    ext f
    exact AlgHom.congr_fun h f
  comul_one := (glComulAlgHom R n).map_one
  mul_compr₂_comul := by
    ext a b
    exact (glComulAlgHom R n).map_mul a b
  counit_one := (glCounitAlgHom R n).map_one
  mul_compr₂_counit := by
    ext a b
    exact (glCounitAlgHom R n).map_mul a b
  antipode := (glAntipodeAlgHom R n).toLinearMap
  mul_antipode_rTensor_comul := by
    have h : (Algebra.TensorProduct.lmul' R (S := CoordRingGL R n)).comp
        ((Algebra.TensorProduct.map (glAntipodeAlgHom R n) (AlgHom.id R (CoordRingGL R n))).comp
          (glComulAlgHom R n)) =
        (Algebra.ofId R (CoordRingGL R n)).comp (glCounitAlgHom R n) := by
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (detPoly R n))
      apply MvPolynomial.ringHom_ext
      · intro r
        change (Algebra.TensorProduct.lmul' R (S := CoordRingGL R n))
            (Algebra.TensorProduct.map (glAntipodeAlgHom R n) (AlgHom.id R _)
              (glComulAlgHom R n (algebraMap R (CoordRingGL R n) r))) =
          algebraMap R (CoordRingGL R n) (glCounitAlgHom R n (algebraMap R (CoordRingGL R n) r))
        simp [AlgHom.commutes]
      · intro p
        have hcom : glComulAlgHom R n (coord R n p.1 p.2) =
            ∑ k : Fin n, coord R n p.1 k ⊗ₜ[R] coord R n k p.2 := by
          simp [glComulAlgHom, coord, IsLocalization.Away.lift_eq]
        have hcou : glCounitAlgHom R n (coord R n p.1 p.2) =
            if p.1 = p.2 then (1 : R) else 0 := by
          simp [glCounitAlgHom, coord, IsLocalization.Away.lift_eq]
        let detUnit := IsLocalization.Away.algebraMap_isUnit (S := CoordRingGL R n) (detPoly R n)
        let T : Matrix (Fin n) (Fin n) (CoordRingGL R n) := Matrix.of (coord R n)
        have hant : ∀ i j, glAntipodeAlgHom R n (coord R n i j) =
            (↑(detUnit.unit⁻¹) : CoordRingGL R n) * Matrix.adjugate T i j := fun i j => by
          simp [glAntipodeAlgHom, coord, IsLocalization.Away.lift_eq, T]
        change (Algebra.TensorProduct.lmul' R (S := CoordRingGL R n))
            (Algebra.TensorProduct.map (glAntipodeAlgHom R n) (AlgHom.id R _)
              (glComulAlgHom R n (coord R n p.1 p.2))) =
          algebraMap R (CoordRingGL R n) (glCounitAlgHom R n (coord R n p.1 p.2))
        rw [hcom, hcou, map_sum, map_sum]
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.lmul'_apply_tmul, hant, mul_assoc, ← Finset.mul_sum]
        have hTdet : T.det = algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n)
            (detPoly R n) := by
          have h1 := RingHom.map_det
            (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n))
            (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j))
          rw [show algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (detPoly R n) =
              (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n))
                (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det from rfl, h1]
          rfl
        have hprod : ∑ k : Fin n, Matrix.adjugate T p.1 k * coord R n k p.2 =
            (Matrix.adjugate T * T) p.1 p.2 := rfl
        rw [hprod, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, hTdet]
        split_ifs with hpeq
        · simp [detUnit.val_inv_mul]
        · simp
    ext f
    exact AlgHom.congr_fun h f
  mul_antipode_lTensor_comul := by
    have h : (Algebra.TensorProduct.lmul' R (S := CoordRingGL R n)).comp
        ((Algebra.TensorProduct.map (AlgHom.id R (CoordRingGL R n)) (glAntipodeAlgHom R n)).comp
          (glComulAlgHom R n)) =
        (Algebra.ofId R (CoordRingGL R n)).comp (glCounitAlgHom R n) := by
      apply AlgHom.coe_ringHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (detPoly R n))
      apply MvPolynomial.ringHom_ext
      · intro r
        change (Algebra.TensorProduct.lmul' R (S := CoordRingGL R n))
            (Algebra.TensorProduct.map (AlgHom.id R _) (glAntipodeAlgHom R n)
              (glComulAlgHom R n (algebraMap R (CoordRingGL R n) r))) =
          algebraMap R (CoordRingGL R n) (glCounitAlgHom R n (algebraMap R (CoordRingGL R n) r))
        simp [AlgHom.commutes]
      · intro p
        have hcom : glComulAlgHom R n (coord R n p.1 p.2) =
            ∑ k : Fin n, coord R n p.1 k ⊗ₜ[R] coord R n k p.2 := by
          simp [glComulAlgHom, coord, IsLocalization.Away.lift_eq]
        have hcou : glCounitAlgHom R n (coord R n p.1 p.2) =
            if p.1 = p.2 then (1 : R) else 0 := by
          simp [glCounitAlgHom, coord, IsLocalization.Away.lift_eq]
        let detUnit := IsLocalization.Away.algebraMap_isUnit (S := CoordRingGL R n) (detPoly R n)
        let T : Matrix (Fin n) (Fin n) (CoordRingGL R n) := Matrix.of (coord R n)
        have hant : ∀ i j, glAntipodeAlgHom R n (coord R n i j) =
            (↑(detUnit.unit⁻¹) : CoordRingGL R n) * Matrix.adjugate T i j := fun i j => by
          simp [glAntipodeAlgHom, coord, IsLocalization.Away.lift_eq, T]
        change (Algebra.TensorProduct.lmul' R (S := CoordRingGL R n))
            (Algebra.TensorProduct.map (AlgHom.id R _) (glAntipodeAlgHom R n)
              (glComulAlgHom R n (coord R n p.1 p.2))) =
          algebraMap R (CoordRingGL R n) (glCounitAlgHom R n (coord R n p.1 p.2))
        rw [hcom, hcou, map_sum, map_sum]
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.lmul'_apply_tmul, hant]
        have hcomm : ∑ k : Fin n, coord R n p.1 k *
            ((↑(detUnit.unit⁻¹) : CoordRingGL R n) * Matrix.adjugate T k p.2) =
            (↑(detUnit.unit⁻¹) : CoordRingGL R n) *
              ∑ k : Fin n, coord R n p.1 k * Matrix.adjugate T k p.2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hcomm]
        have hTdet : T.det = algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n)
            (detPoly R n) := by
          have h1 := RingHom.map_det
            (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n))
            (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j))
          rw [show algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (detPoly R n) =
              (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n))
                (Matrix.of fun i j : Fin n => MvPolynomial.X (i, j)).det from rfl, h1]
          rfl
        have hprod : ∑ k : Fin n, coord R n p.1 k * Matrix.adjugate T k p.2 =
            (T * Matrix.adjugate T) p.1 p.2 := rfl
        rw [hprod, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, hTdet]
        split_ifs with hpeq
        · simp [detUnit.val_inv_mul]
        · simp
    ext f
    exact AlgHom.congr_fun h f

/-- Given a bilinear pairing `B : H →ₗ[R] K →ₗ[R] R`, the induced tensor-squared pairing
`pairTensor B : (H ⊗[R] H) →ₗ[R] (K ⊗[R] K) →ₗ[R] R` sending
`(h₁ ⊗ₜ h₂, k₁ ⊗ₜ k₂) ↦ B h₁ k₁ * B h₂ k₂`. -/
noncomputable def pairTensor {R H K : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [AddCommGroup K] [Module R K] (B : H →ₗ[R] K →ₗ[R] R) :
    (H ⊗[R] H) →ₗ[R] (K ⊗[R] K) →ₗ[R] R :=
  TensorProduct.lift
    { toFun := fun h₁ =>
        { toFun := fun h₂ =>
            TensorProduct.lift
              { toFun := fun k₁ =>
                  { toFun := fun k₂ => B h₁ k₁ * B h₂ k₂
                    map_add' := fun k₂ k₂' => by simp [mul_add]
                    map_smul' := fun r k₂ => by simp [mul_left_comm] }
                map_add' := fun k₁ k₁' => by ext k₂; simp [add_mul]
                map_smul' := fun r k₁ => by ext k₂; simp [mul_assoc] }
          map_add' := fun h₂ h₂' => by
            ext k₁ k₂
            simp [mul_add]
          map_smul' := fun r h₂ => by
            ext k₁ k₂
            simp [mul_left_comm] }
      map_add' := fun h₁ h₁' => by
        ext h₂ k₁ k₂
        simp [add_mul]
      map_smul' := fun r h₁ => by
        ext h₂ k₁ k₂
        simp [mul_assoc] }

/-- A bilinear map `B : H →ₗ[R] K →ₗ[R] R` between two `R`-Hopf algebras is a Hopf pairing
if it intertwines multiplication with comultiplication, units with counits, and antipodes. -/
structure IsHopfPairing {R H K : Type*} [CommRing R]
    [Ring H] [HopfAlgebra R H]
    [Ring K] [HopfAlgebra R K]
    (B : H →ₗ[R] K →ₗ[R] R) : Prop where
  map_one_left : ∀ k : K, B 1 k = Coalgebra.counit (R := R) k
  map_one_right : ∀ h : H, B h 1 = Coalgebra.counit (R := R) h
  map_mul_left : ∀ (h₁ h₂ : H) (k : K),
    B (h₁ * h₂) k = pairTensor B (h₁ ⊗ₜ[R] h₂) (Coalgebra.comul (R := R) k)
  map_mul_right : ∀ (h : H) (k₁ k₂ : K),
    B h (k₁ * k₂) = pairTensor B (Coalgebra.comul (R := R) h) (k₁ ⊗ₜ[R] k₂)
  map_antipode : ∀ (h : H) (k : K),
    B (HopfAlgebra.antipode R h) k = B h (HopfAlgebra.antipode R k)

/-- **Main Theorem (MO 58561)**: Over any commutative ring `R` and for any `n : ℕ`, there exists
a unique Hopf algebra pairing `B : U(gl_n) →ₗ[R] O(GL_n) →ₗ[R] R` satisfying the canonical
generator evaluation `B (ι A) t_{ij} = A_{ij}` for all `A ∈ gl_n(R)` and `i, j : Fin n`. -/
theorem main :
    ∀ (R : Type*) [CommRing R] (n : ℕ),
      ∃! B : Ugl R n →ₗ[R] CoordRingGL R n →ₗ[R] R,
        IsHopfPairing B ∧
          ∀ (A : Matrix (Fin n) (Fin n) R) (i j : Fin n),
            B (UniversalEnvelopingAlgebra.ι R A) (coord R n i j) = A i j := by
  sorry

end OMA.S_mo_58561
