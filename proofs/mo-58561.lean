import OMAStatements.S_mo_58561
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Proof of MO 58561: Algebraic Hopf Pairing Between U(gl_n) and O(GL_n)

We construct the canonical Hopf pairing `B : U(gl_n) →ₗ[R] O(GL_n) →ₗ[R] R` purely from
generators and relations via left-invariant derivations on `O(GL_n)` extended across the
localization `Localization.Away (detPoly R n)` using dual numbers `TrivSqZeroExt`, lifted to
`U(gl_n)` by the universal property of `UniversalEnvelopingAlgebra`, and evaluated at the
counit `ε : O(GL_n) →ₐ[R] R`. We verify all five Hopf pairing axioms (including antipode
compatibility via triple convolution) and prove uniqueness.
-/

open scoped TensorProduct

namespace Mo58561Proof

open OMA.S_mo_58561

private noncomputable instance instLieRingEndCoord (R : Type*) [CommRing R] (n : ℕ) :
    LieRing (Module.End R (CoordRingGL R n)) :=
  LieRing.ofAssociativeRing

section Derivations

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Any `R`-linear map `δ : O(GL_n) →ₗ[R] S` that satisfies the `f`-derivation Leibniz rule
along a commutative `R`-algebra homomorphism `f : O(GL_n) →ₐ[R] S` induces an `R`-algebra
homomorphism `O(GL_n) →ₐ[R] TrivSqZeroExt S S`. -/
private noncomputable def toDualAlgHom {S : Type*} [CommRing S] [Algebra R S]
    (f : CoordRingGL R n →ₐ[R] S) (δ : CoordRingGL R n →ₗ[R] S)
    (h1 : δ 1 = 0) (hmul : ∀ x y, δ (x * y) = f x * δ y + f y * δ x) :
    CoordRingGL R n →ₐ[R] TrivSqZeroExt S S where
  toFun x := TrivSqZeroExt.inl (f x) + TrivSqZeroExt.inr (δ x)
  map_one' := by
    simp [map_one, h1, TrivSqZeroExt.inl_one]
  map_mul' x y := by
    ext
    · simp [map_mul]
    · simp [hmul, mul_comm]
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext
    · simp [map_smul]
    · simp [h1]

/-- Uniqueness of `f`-derivations on `O(GL_n)`: two `R`-linear `f`-derivations `δ₁, δ₂ : O →ₗ[R] S`
that agree on all coordinate generators `t_{ij}` are equal on all of `O(GL_n)`. -/
private lemma deriv_ext_coord {S : Type*} [CommRing S] [Algebra R S]
    (f : CoordRingGL R n →ₐ[R] S) (δ₁ δ₂ : CoordRingGL R n →ₗ[R] S)
    (h1₁ : δ₁ 1 = 0) (hmul₁ : ∀ x y, δ₁ (x * y) = f x * δ₁ y + f y * δ₁ x)
    (h1₂ : δ₂ 1 = 0) (hmul₂ : ∀ x y, δ₂ (x * y) = f x * δ₂ y + f y * δ₂ x)
    (hcoord : ∀ i j : Fin n, δ₁ (coord R n i j) = δ₂ (coord R n i j)) :
    δ₁ = δ₂ := by
  have hhom : toDualAlgHom f δ₁ h1₁ hmul₁ = toDualAlgHom f δ₂ h1₂ hmul₂ := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (detPoly R n))
    apply MvPolynomial.ringHom_ext
    · intro r
      change toDualAlgHom f δ₁ h1₁ hmul₁ (algebraMap R (CoordRingGL R n) r) =
        toDualAlgHom f δ₂ h1₂ hmul₂ (algebraMap R (CoordRingGL R n) r)
      simp [AlgHom.commutes]
    · intro p
      change toDualAlgHom f δ₁ h1₁ hmul₁ (coord R n p.1 p.2) =
        toDualAlgHom f δ₂ h1₂ hmul₂ (coord R n p.1 p.2)
      simp [toDualAlgHom, hcoord p.1 p.2]
  ext x
  have hx := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hhom x)
  simpa [toDualAlgHom] using hx

/-- The polynomial derivation `D_A : R[t_{ij}] → O(GL_n)` sending
`X (i, j) ↦ ∑ k, t_{ik} * A_{kj}`. -/
private noncomputable def polyDeriv (A : Matrix (Fin n) (Fin n) R) :
    Derivation R (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) :=
  MvPolynomial.mkDerivation R fun p : Fin n × Fin n =>
    ∑ k : Fin n, coord R n p.1 k * algebraMap R (CoordRingGL R n) (A k p.2)

/-- The dual-number algebra homomorphism `O(GL_n) →ₐ[R] TrivSqZeroExt O(GL_n) O(GL_n)`
extending `p ↦ (p, polyDeriv A p)` across the localization away from `det(t)`. -/
private noncomputable def glDerivDualHom (A : Matrix (Fin n) (Fin n) R) :
    CoordRingGL R n →ₐ[R] TrivSqZeroExt (CoordRingGL R n) (CoordRingGL R n) :=
  let φ : MvPolynomial (Fin n × Fin n) R →ₐ[R]
      TrivSqZeroExt (CoordRingGL R n) (CoordRingGL R n) :=
    { toFun := fun p =>
        TrivSqZeroExt.inl (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) p) +
          TrivSqZeroExt.inr (polyDeriv A p)
      map_one' := by simp [TrivSqZeroExt.inl_one]
      map_mul' := fun p q => by
        ext
        · simp [map_mul]
        · simp [Derivation.leibniz, Algebra.smul_def, mul_comm]
      map_zero' := by simp
      map_add' := fun p q => by ext <;> simp
      commutes' := fun r => by
        have hC : algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n)
            (MvPolynomial.C r) = algebraMap R (CoordRingGL R n) r := rfl
        have hDC : polyDeriv A (MvPolynomial.C r) = 0 := by
          change polyDeriv A (algebraMap R (MvPolynomial (Fin n × Fin n) R) r) = 0
          exact Derivation.map_algebraMap (polyDeriv A) r
        change TrivSqZeroExt.inl (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n)
            (MvPolynomial.C r)) + TrivSqZeroExt.inr (polyDeriv A (MvPolynomial.C r)) =
          algebraMap R (TrivSqZeroExt (CoordRingGL R n) (CoordRingGL R n)) r
        rw [hC, hDC, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        ext <;> simp }
  have hunit : IsUnit (φ (detPoly R n)) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simpa [φ] using IsLocalization.Away.algebraMap_isUnit (S := CoordRingGL R n) (detPoly R n)
  { toRingHom := IsLocalization.Away.lift (detPoly R n) hunit
    commutes' := fun r => by
      change IsLocalization.Away.lift (detPoly R n) hunit
          (algebraMap (MvPolynomial (Fin n × Fin n) R) (CoordRingGL R n) (MvPolynomial.C r)) = _
      rw [IsLocalization.Away.lift_eq]
      exact φ.commutes r }

private lemma glDerivDualHom_fst (A : Matrix (Fin n) (Fin n) R) (x : CoordRingGL R n) :
    (glDerivDualHom A x).fst = x := by
  have h : (TrivSqZeroExt.fstHom R (CoordRingGL R n) (CoordRingGL R n)).comp (glDerivDualHom A) =
      AlgHom.id R (CoordRingGL R n) := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (detPoly R n))
    apply MvPolynomial.ringHom_ext
    · intro r
      change ((glDerivDualHom A) (algebraMap R (CoordRingGL R n) r)).fst =
        algebraMap R (CoordRingGL R n) r
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      simp
    · intro p
      change ((glDerivDualHom A) (coord R n p.1 p.2)).fst = coord R n p.1 p.2
      simp [glDerivDualHom, coord, IsLocalization.Away.lift_eq]
  exact AlgHom.congr_fun h x

/-- The left-invariant derivation `D_A : O(GL_n) →ₗ[R] O(GL_n)` associated to `A ∈ gl_n(R)`. -/
private noncomputable def glDeriv (A : Matrix (Fin n) (Fin n) R) :
    Module.End R (CoordRingGL R n) where
  toFun x := (glDerivDualHom A x).snd
  map_add' x y := by simp [map_add]
  map_smul' r x := by
    simp only [RingHom.id_apply, map_smul, TrivSqZeroExt.snd_smul]

private lemma glDeriv_one (A : Matrix (Fin n) (Fin n) R) : glDeriv A 1 = 0 := by
  change (glDerivDualHom A 1).snd = 0
  simp [map_one]

private lemma glDeriv_mul (A : Matrix (Fin n) (Fin n) R) (x y : CoordRingGL R n) :
    glDeriv A (x * y) = x * glDeriv A y + y * glDeriv A x := by
  change (glDerivDualHom A (x * y)).snd = _
  rw [map_mul]
  simp only [TrivSqZeroExt.snd_mul, glDerivDualHom_fst, smul_eq_mul, op_smul_eq_mul]
  change x * glDeriv A y + glDeriv A x * y = _
  ring

private lemma glDeriv_coord (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    glDeriv A (coord R n i j) =
      ∑ k : Fin n, coord R n i k * algebraMap R (CoordRingGL R n) (A k j) := by
  change (glDerivDualHom A (coord R n i j)).snd = _
  simp [glDerivDualHom, coord, IsLocalization.Away.lift_eq, polyDeriv]

/-- The Lie algebra homomorphism `gl_n(R) →ₗ⁅R⁆ End_R(O(GL_n))` sending `A ↦ D_A`. -/
private noncomputable def glDerivLieHom (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R →ₗ⁅R⁆ Module.End R (CoordRingGL R n) where
  toFun := glDeriv
  map_add' A B := by
    apply deriv_ext_coord (AlgHom.id R (CoordRingGL R n))
      (glDeriv (A + B)) (glDeriv A + glDeriv B)
    · exact glDeriv_one (A + B)
    · exact glDeriv_mul (A + B)
    · simp [glDeriv_one]
    · intro x y
      simp only [LinearMap.add_apply, AlgHom.id_apply, glDeriv_mul]
      ring
    · intro i j
      simp only [LinearMap.add_apply, glDeriv_coord, Matrix.add_apply, map_add, mul_add,
        Finset.sum_add_distrib]
  map_smul' r A := by
    apply deriv_ext_coord (AlgHom.id R (CoordRingGL R n))
      (glDeriv (r • A)) (r • glDeriv A)
    · exact glDeriv_one (r • A)
    · exact glDeriv_mul (r • A)
    · simp [glDeriv_one]
    · intro x y
      simp only [LinearMap.smul_apply, AlgHom.id_apply, glDeriv_mul, smul_add, mul_smul_comm]
    · intro i j
      change glDeriv (r • A) (coord R n i j) = r • glDeriv A (coord R n i j)
      rw [glDeriv_coord, glDeriv_coord, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change coord R n i k * algebraMap R (CoordRingGL R n) (r * A k j) =
        r • (coord R n i k * algebraMap R (CoordRingGL R n) (A k j))
      rw [map_mul, Algebra.smul_def]
      ring
  map_lie' {A B} := by
    apply deriv_ext_coord (AlgHom.id R (CoordRingGL R n))
      (glDeriv ⁅A, B⁆) ⁅glDeriv A, glDeriv B⁆
    · exact glDeriv_one ⁅A, B⁆
    · exact glDeriv_mul ⁅A, B⁆
    · change glDeriv A (glDeriv B 1) - glDeriv B (glDeriv A 1) = 0
      simp [glDeriv_one]
    · intro x y
      change glDeriv A (glDeriv B (x * y)) - glDeriv B (glDeriv A (x * y)) =
        x * (glDeriv A (glDeriv B y) - glDeriv B (glDeriv A y)) +
        y * (glDeriv A (glDeriv B x) - glDeriv B (glDeriv A x))
      simp only [glDeriv_mul, map_add]
      ring
    · intro i j
      change glDeriv ⁅A, B⁆ (coord R n i j) =
        glDeriv A (glDeriv B (coord R n i j)) - glDeriv B (glDeriv A (coord R n i j))
      have hcomp : ∀ (X Y : Matrix (Fin n) (Fin n) R),
          glDeriv X (glDeriv Y (coord R n i j)) =
            ∑ l : Fin n, coord R n i l * algebraMap R (CoordRingGL R n) ((X * Y) l j) := by
        intro X Y
        rw [glDeriv_coord Y i j, map_sum]
        have hterm : ∀ k : Fin n,
            glDeriv X (coord R n i k * algebraMap R (CoordRingGL R n) (Y k j)) =
              ∑ l : Fin n, coord R n i l *
                (algebraMap R (CoordRingGL R n) (X l k) *
                  algebraMap R (CoordRingGL R n) (Y k j)) := by
          intro k
          rw [glDeriv_mul, show glDeriv X (algebraMap R (CoordRingGL R n) (Y k j)) = 0 by
            rw [Algebra.algebraMap_eq_smul_one, map_smul, glDeriv_one, smul_zero],
            mul_zero, zero_add, glDeriv_coord, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]
      rw [hcomp A B, hcomp B A, glDeriv_coord]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      change coord R n i l * algebraMap R (CoordRingGL R n) ((A * B - B * A) l j) = _
      simp [Matrix.sub_apply, mul_sub]

/-- Left-invariance of `D_A`: `Δ ∘ D_A = (id ⊗ D_A) ∘ Δ` on `O(GL_n)`. -/
private lemma glComul_comp_glDeriv (A : Matrix (Fin n) (Fin n) R) (f : CoordRingGL R n) :
    glComulAlgHom R n (glDeriv A f) =
      (glDeriv A).lTensor (CoordRingGL R n) (glComulAlgHom R n f) := by
  have heq : (glComulAlgHom R n).toLinearMap.comp (glDeriv A) =
      ((glDeriv A).lTensor (CoordRingGL R n)).comp (glComulAlgHom R n).toLinearMap := by
    apply deriv_ext_coord (glComulAlgHom R n)
      ((glComulAlgHom R n).toLinearMap.comp (glDeriv A))
      (((glDeriv A).lTensor (CoordRingGL R n)).comp (glComulAlgHom R n).toLinearMap)
    · simp [glDeriv_one]
    · intro x y
      simp [glDeriv_mul, map_add, map_mul]
    · simp [glDeriv_one, Algebra.TensorProduct.one_def]
    · intro x y
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
      have hl : ∀ (w z : CoordRingGL R n ⊗[R] CoordRingGL R n),
          (glDeriv A).lTensor (CoordRingGL R n) (w * z) =
            w * (glDeriv A).lTensor (CoordRingGL R n) z +
            z * (glDeriv A).lTensor (CoordRingGL R n) w := by
        intro w z
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul x₁ x₂ =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul y₁ y₂ =>
            simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, glDeriv_mul,
              TensorProduct.tmul_add]
            congr 1
            rw [mul_comm y₁ x₁]
          | add z₁ z₂ hz₁ hz₂ =>
            simp only [mul_add, add_mul, map_add, hz₁, hz₂]
            abel
        | add w₁ w₂ hw₁ hw₂ =>
          simp only [add_mul, mul_add, map_add, hw₁, hw₂]
          abel
      exact hl (glComulAlgHom R n x) (glComulAlgHom R n y)
    · intro i j
      have hcom : ∀ a b, glComulAlgHom R n (coord R n a b) =
          ∑ l : Fin n, coord R n a l ⊗ₜ[R] coord R n l b := fun a b => by
        simp [glComulAlgHom, coord, IsLocalization.Away.lift_eq]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, glDeriv_coord, hcom,
        map_sum, map_mul, AlgHom.commutes, LinearMap.lTensor_tmul, TensorProduct.tmul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, mul_comm (coord R n i k), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Algebra.smul_def, mul_comm (coord R n k l)]
  exact LinearMap.congr_fun heq f

end Derivations

section Pairing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The canonical action `Φ : U(gl_n) →ₐ[R] End_R(O(GL_n))` lifting `A ↦ D_A`. -/
private noncomputable def uglAction (R : Type*) [CommRing R] (n : ℕ) :
    Ugl R n →ₐ[R] Module.End R (CoordRingGL R n) :=
  UniversalEnvelopingAlgebra.lift R (glDerivLieHom R n)

/-- Induction principle for `U(gl_n)` via surjectivity of `TensorAlgebra → U(gl_n)`. -/
private lemma ugl_induction {P : Ugl R n → Prop}
    (halg : ∀ r : R, P (algebraMap R (Ugl R n) r))
    (hι : ∀ X : Matrix (Fin n) (Fin n) R, P (UniversalEnvelopingAlgebra.ι R X))
    (hmul : ∀ a b, P a → P b → P (a * b))
    (hadd : ∀ a b, P a → P b → P (a + b)) :
    ∀ u : Ugl R n, P u := by
  intro u
  obtain ⟨t, rfl⟩ := RingCon.mk'_surjective (UniversalEnvelopingAlgebra.ringCon R
    (Matrix (Fin n) (Fin n) R)) u
  change P (UniversalEnvelopingAlgebra.mkAlgHom R (Matrix (Fin n) (Fin n) R) t)
  induction t using TensorAlgebra.induction with
  | algebraMap r => simpa [AlgHom.commutes] using halg r
  | ι X => exact hι X
  | mul x y hx hy =>
    rw [map_mul]
    exact hmul _ _ hx hy
  | add x y hx hy =>
    rw [map_add]
    exact hadd _ _ hx hy

/-- The canonical bilinear pairing `B : U(gl_n) →ₗ[R] O(GL_n) →ₗ[R] R` defined by
`B u f = ε (Φ u f)`. -/
private noncomputable def glPairing (R : Type*) [CommRing R] (n : ℕ) :
    Ugl R n →ₗ[R] CoordRingGL R n →ₗ[R] R where
  toFun u := (glCounitAlgHom R n).toLinearMap.comp (uglAction R n u)
  map_add' u v := by ext f; simp [map_add]
  map_smul' r u := by ext f; simp [map_smul]

private lemma glPairing_apply (u : Ugl R n) (f : CoordRingGL R n) :
    glPairing R n u f = glCounitAlgHom R n (uglAction R n u f) := rfl

private lemma glPairing_ι_coord (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    glPairing R n (UniversalEnvelopingAlgebra.ι R A) (coord R n i j) = A i j := by
  rw [glPairing_apply]
  have hact : uglAction R n (UniversalEnvelopingAlgebra.ι R A) = glDeriv A :=
    UniversalEnvelopingAlgebra.lift_ι_apply R (glDerivLieHom R n) A
  rw [hact, glDeriv_coord, map_sum]
  have hcou : ∀ a b, glCounitAlgHom R n (coord R n a b) =
      if a = b then (1 : R) else 0 := fun a b => by
    simp [glCounitAlgHom, coord, IsLocalization.Away.lift_eq]
  rw [Finset.sum_eq_single i]
  · simp [map_mul, hcou, AlgHom.commutes]
  · intro k _ hk
    simp [map_mul, hcou, Ne.symm hk]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

private lemma uglAction_one_apply (u : Ugl R n) :
    uglAction R n u 1 = algebraMap R (CoordRingGL R n) (Coalgebra.counit (R := R) u) := by
  induction u using ugl_induction with
  | halg r =>
    have hcu : Coalgebra.counit (R := R) (algebraMap R (Ugl R n) r) = r := by
      change uglCounitAlgHom R n (algebraMap R (Ugl R n) r) = r
      simp [AlgHom.commutes]
    rw [hcu, AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  | hι X =>
    have hact : uglAction R n (UniversalEnvelopingAlgebra.ι R X) = glDeriv X :=
      UniversalEnvelopingAlgebra.lift_ι_apply R (glDerivLieHom R n) X
    have hcu : Coalgebra.counit (R := R) (UniversalEnvelopingAlgebra.ι R X) = 0 := by
      change uglCounitAlgHom R n (UniversalEnvelopingAlgebra.ι R X) = 0
      simp [uglCounitAlgHom]
    rw [hact, hcu, glDeriv_one, map_zero]
  | hmul a b ha hb =>
    rw [map_mul, Module.End.mul_apply, hb, Algebra.algebraMap_eq_smul_one, map_smul, ha,
      Bialgebra.counit_mul, map_mul, Algebra.smul_def, mul_comm]
  | hadd a b ha hb =>
    simp [map_add, ha, hb]

private lemma glComul_comp_uglAction (u : Ugl R n) (f : CoordRingGL R n) :
    glComulAlgHom R n (uglAction R n u f) =
      (uglAction R n u).lTensor (CoordRingGL R n) (glComulAlgHom R n f) := by
  induction u using ugl_induction generalizing f with
  | halg r =>
    rw [AlgHom.commutes]
    change glComulAlgHom R n (r • f) =
      (r • (LinearMap.id : Module.End R (CoordRingGL R n))).lTensor (CoordRingGL R n)
        (glComulAlgHom R n f)
    simp [map_smul]
  | hι X =>
    have hact : uglAction R n (UniversalEnvelopingAlgebra.ι R X) = glDeriv X :=
      UniversalEnvelopingAlgebra.lift_ι_apply R (glDerivLieHom R n) X
    rw [hact]
    exact glComul_comp_glDeriv X f
  | hmul a b ha hb =>
    rw [map_mul, Module.End.mul_apply, ha, hb]
    change ((uglAction R n a).lTensor (CoordRingGL R n) ∘ₗ
        (uglAction R n b).lTensor (CoordRingGL R n)) (glComulAlgHom R n f) = _
    rw [← LinearMap.lTensor_comp]
    rfl
  | hadd a b ha hb =>
    simp [map_add, ha, hb]

/-- Helper tensor evaluation `(u₁ ⊗ u₂) ↦ Φ u₁ f * Φ u₂ g`. -/
private noncomputable def evalActTensor (f g : CoordRingGL R n) :
    (Ugl R n ⊗[R] Ugl R n) →ₗ[R] CoordRingGL R n :=
  TensorProduct.lift
    { toFun := fun u₁ =>
        { toFun := fun u₂ => uglAction R n u₁ f * uglAction R n u₂ g
          map_add' := fun u₂ u₂' => by simp [map_add, mul_add]
          map_smul' := fun r u₂ => by simp [map_smul] }
      map_add' := fun u₁ u₁' => by ext u₂; simp [map_add, add_mul]
      map_smul' := fun r u₁ => by ext u₂; simp [map_smul] }

private lemma uglAction_mul_apply (u : Ugl R n) (f g : CoordRingGL R n) :
    uglAction R n u (f * g) = evalActTensor f g (Coalgebra.comul (R := R) u) := by
  induction u using ugl_induction generalizing f g with
  | halg r =>
    have hcom : Coalgebra.comul (R := R) (algebraMap R (Ugl R n) r) =
        algebraMap R (Ugl R n) r ⊗ₜ[R] 1 := by
      change uglComulAlgHom R n (algebraMap R (Ugl R n) r) = _
      rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
    rw [hcom]
    simp only [evalActTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      AlgHom.commutes, map_one, Module.End.one_apply]
    change r • (f * g) = (r • f) * g
    exact (smul_mul_assoc r f g).symm
  | hι X =>
    have hact : uglAction R n (UniversalEnvelopingAlgebra.ι R X) = glDeriv X :=
      UniversalEnvelopingAlgebra.lift_ι_apply R (glDerivLieHom R n) X
    have hcom : Coalgebra.comul (R := R) (UniversalEnvelopingAlgebra.ι R X) =
        UniversalEnvelopingAlgebra.ι R X ⊗ₜ[R] 1 + 1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R X := by
      change uglComulAlgHom R n (UniversalEnvelopingAlgebra.ι R X) = _
      simp [uglComulAlgHom]
    rw [hcom, map_add, hact, glDeriv_mul]
    simp only [evalActTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      map_one, Module.End.one_apply, hact]
    ring
  | hadd a b ha hb =>
    simp [map_add, ha, hb]
  | hmul a b ha hb =>
    rw [map_mul (uglAction R n), Module.End.mul_apply, hb, Bialgebra.comul_mul]
    generalize Coalgebra.comul (R := R) b = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ b₂ =>
      simp only [evalActTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ha (uglAction R n b₁ f) (uglAction R n b₂ g)]
      generalize Coalgebra.comul (R := R) a = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a₁ a₂ =>
        simp only [evalActTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          Algebra.TensorProduct.tmul_mul_tmul, map_mul, Module.End.mul_apply]
      | add w₁ w₂ hw₁ hw₂ =>
        simp only [add_mul, map_add, hw₁, hw₂]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [mul_add, map_add, hz₁, hz₂]

/-- Tensor product of two bilinear pairings `F : H₁ → K₁ → R` and `G : H₂ → K₂ → R`, sending
`(h₁ ⊗ h₂, k₁ ⊗ k₂) ↦ F h₁ k₁ * G h₂ k₂`. -/
private noncomputable def pairTensor₂ {H₁ H₂ K₁ K₂ : Type*}
    [AddCommGroup H₁] [Module R H₁] [AddCommGroup H₂] [Module R H₂]
    [AddCommGroup K₁] [Module R K₁] [AddCommGroup K₂] [Module R K₂]
    (F : H₁ →ₗ[R] K₁ →ₗ[R] R) (G : H₂ →ₗ[R] K₂ →ₗ[R] R) :
    (H₁ ⊗[R] H₂) →ₗ[R] (K₁ ⊗[R] K₂) →ₗ[R] R :=
  TensorProduct.lift
    { toFun := fun h₁ =>
        { toFun := fun h₂ =>
            TensorProduct.lift
              { toFun := fun k₁ =>
                  { toFun := fun k₂ => F h₁ k₁ * G h₂ k₂
                    map_add' := fun _ _ => by simp [mul_add]
                    map_smul' := fun _ _ => by simp [mul_left_comm] }
                map_add' := fun _ _ => by ext; simp [add_mul]
                map_smul' := fun _ _ => by ext; simp [mul_assoc] }
          map_add' := fun _ _ => by ext k₁ k₂; simp [mul_add]
          map_smul' := fun _ _ => by ext k₁ k₂; simp [mul_left_comm] }
      map_add' := fun _ _ => by ext h₂ k₁ k₂; simp [add_mul]
      map_smul' := fun _ _ => by ext h₂ k₁ k₂; simp [mul_assoc] }

/-- Convolution product of two bilinear pairings `F, G : H →ₗ[R] K →ₗ[R] R`. -/
private noncomputable def convPair {H K : Type*} [Ring H] [HopfAlgebra R H]
    [Ring K] [HopfAlgebra R K] (F G : H →ₗ[R] K →ₗ[R] R) : H →ₗ[R] K →ₗ[R] R where
  toFun x := (pairTensor₂ F G (Coalgebra.comul (R := R) x)).comp (Coalgebra.comul (R := R))
  map_add' x₁ x₂ := by ext y; simp [map_add]
  map_smul' r x := by ext y; simp [map_smul]

/-- Triple tensor product of three bilinear pairings `F, G, E : H →ₗ[R] K →ₗ[R] R`. -/
private noncomputable def pairTensor₃ {H K : Type*} [AddCommGroup H] [Module R H]
    [AddCommGroup K] [Module R K] (F G E : H →ₗ[R] K →ₗ[R] R) :
    (H ⊗[R] (H ⊗[R] H)) →ₗ[R] (K ⊗[R] (K ⊗[R] K)) →ₗ[R] R :=
  pairTensor₂ F (pairTensor₂ G E)

/-- Any bialgebra pairing between two `R`-Hopf algebras automatically intertwines the antipodes:
`B (S h) k = B h (S k)`. -/
private lemma map_antipode_of_bialgPairing {H K : Type*}
    [Ring H] [HopfAlgebra R H] [Ring K] [HopfAlgebra R K]
    (B : H →ₗ[R] K →ₗ[R] R)
    (h1L : ∀ k : K, B 1 k = Coalgebra.counit (R := R) k)
    (h1R : ∀ h : H, B h 1 = Coalgebra.counit (R := R) h)
    (hmL : ∀ h₁ h₂ k, B (h₁ * h₂) k = pairTensor B (h₁ ⊗ₜ[R] h₂) (Coalgebra.comul (R := R) k))
    (hmR : ∀ h k₁ k₂, B h (k₁ * k₂) = pairTensor B (Coalgebra.comul (R := R) h) (k₁ ⊗ₜ[R] k₂))
    (h : H) (k : K) :
    B (HopfAlgebra.antipode R h) k = B h (HopfAlgebra.antipode R k) := by
  let unitB : H →ₗ[R] K →ₗ[R] R :=
    { toFun := fun x => Coalgebra.counit (R := R) x • Coalgebra.counit (R := R)
      map_add' := fun _ _ => by ext; simp [add_mul]
      map_smul' := fun _ _ => by ext; simp [mul_assoc] }
  let BS_L : H →ₗ[R] K →ₗ[R] R := B.comp (HopfAlgebra.antipode R)
  let BS_R : H →ₗ[R] K →ₗ[R] R :=
    { toFun := fun x => (B x).comp (HopfAlgebra.antipode R)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  -- Left inverse: convPair BS_L B = unitB
  have hL : convPair BS_L B = unitB := by
    ext x y
    change pairTensor₂ BS_L B (Coalgebra.comul (R := R) x) (Coalgebra.comul (R := R) y) =
      Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y
    have hstep : ∀ t : H ⊗[R] H,
        pairTensor₂ BS_L B t (Coalgebra.comul (R := R) y) =
          B (LinearMap.mul' R H ((HopfAlgebra.antipode R).rTensor H t)) y := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x₁ x₂ =>
        simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply]
        rw [hmL]
        generalize Coalgebra.comul (R := R) y = w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul y₁ y₂ => simp [pairTensor₂, pairTensor, BS_L]
        | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
      | add t₁ t₂ ht₁ ht₂ => simp [map_add, ht₁, ht₂]
    rw [hstep, HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
      map_smul, LinearMap.smul_apply, smul_eq_mul, h1L]
  -- Right inverse: convPair B BS_R = unitB
  have hR : convPair B BS_R = unitB := by
    ext x y
    change pairTensor₂ B BS_R (Coalgebra.comul (R := R) x) (Coalgebra.comul (R := R) y) =
      Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y
    have hstep : ∀ w : K ⊗[R] K,
        pairTensor₂ B BS_R (Coalgebra.comul (R := R) x) w =
          B x (LinearMap.mul' R K ((HopfAlgebra.antipode R).lTensor K w)) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul y₁ y₂ =>
        simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply]
        rw [hmR]
        generalize Coalgebra.comul (R := R) x = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x₁ x₂ => simp [pairTensor₂, pairTensor, BS_R]
        | add t₁ t₂ ht₁ ht₂ => simp [map_add, ht₁, ht₂]
      | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
    rw [hstep, HopfAlgebra.mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
      map_smul, smul_eq_mul, h1R, mul_comm]
  -- Left unit: convPair unitB F = F
  have hunitL : ∀ F : H →ₗ[R] K →ₗ[R] R, convPair unitB F = F := by
    intro F
    ext x y
    change pairTensor₂ unitB F (Coalgebra.comul (R := R) x) (Coalgebra.comul (R := R) y) = F x y
    have hfx : ∀ (t : H ⊗[R] H) (w : K ⊗[R] K),
        pairTensor₂ unitB F t w =
          F (TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H t))
            (TensorProduct.lid R K ((Coalgebra.counit (R := R)).rTensor K w)) := by
      intro t w
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x₁ x₂ =>
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul y₁ y₂ =>
          simp only [pairTensor₂, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
            unitB, LinearMap.smul_apply, smul_eq_mul, LinearMap.rTensor_tmul,
            TensorProduct.lid_tmul, map_smul]
          ring
        | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
      | add t₁ t₂ ht₁ ht₂ => simp [map_add, ht₁, ht₂]
    rw [hfx]
    simp
  -- Right unit: convPair F unitB = F
  have hunitR : ∀ F : H →ₗ[R] K →ₗ[R] R, convPair F unitB = F := by
    intro F
    ext x y
    change pairTensor₂ F unitB (Coalgebra.comul (R := R) x) (Coalgebra.comul (R := R) y) = F x y
    have hfx : ∀ (t : H ⊗[R] H) (w : K ⊗[R] K),
        pairTensor₂ F unitB t w =
          F (TensorProduct.rid R H ((Coalgebra.counit (R := R)).lTensor H t))
            (TensorProduct.rid R K ((Coalgebra.counit (R := R)).lTensor K w)) := by
      intro t w
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x₁ x₂ =>
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul y₁ y₂ =>
          simp only [pairTensor₂, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
            unitB, LinearMap.smul_apply, smul_eq_mul, LinearMap.lTensor_tmul,
            TensorProduct.rid_tmul, map_smul]
          ring
        | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
      | add t₁ t₂ ht₁ ht₂ => simp [map_add, ht₁, ht₂]
    rw [hfx]
    simp
  -- Associativity: convPair (convPair F G) E = convPair F (convPair G E)
  have hassoc : ∀ (F G E : H →ₗ[R] K →ₗ[R] R),
      convPair (convPair F G) E = convPair F (convPair G E) := by
    intro F G E
    ext x y
    have hLHS : ∀ (tx : H ⊗[R] H) (ty : K ⊗[R] K),
        pairTensor₂ (convPair F G) E tx ty =
          pairTensor₃ F G E
            (TensorProduct.assoc R H H H ((Coalgebra.comul (R := R)).rTensor H tx))
            (TensorProduct.assoc R K K K ((Coalgebra.comul (R := R)).rTensor K ty)) := by
      intro tx ty
      induction tx using TensorProduct.induction_on with
      | zero => simp
      | tmul x₁ x₂ =>
        induction ty using TensorProduct.induction_on with
        | zero => simp
        | tmul y₁ y₂ =>
          simp only [pairTensor₂, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
            convPair, LinearMap.comp_apply, LinearMap.rTensor_tmul]
          generalize Coalgebra.comul (R := R) x₁ = cx
          generalize Coalgebra.comul (R := R) y₁ = cy
          induction cx using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            induction cy using TensorProduct.induction_on with
            | zero => simp
            | tmul c d => simp [pairTensor₂, pairTensor₃, mul_assoc]
            | add cy₁ cy₂ hcy₁ hcy₂ =>
              simp only [TensorProduct.add_tmul, map_add, add_mul, hcy₁, hcy₂]
          | add cx₁ cx₂ hcx₁ hcx₂ =>
            simp [TensorProduct.add_tmul, map_add, add_mul, hcx₁, hcx₂]
        | add ty₁ ty₂ hty₁ hty₂ => simp [map_add, hty₁, hty₂]
      | add tx₁ tx₂ htx₁ htx₂ => simp [map_add, htx₁, htx₂]
    have hRHS : ∀ (tx : H ⊗[R] H) (ty : K ⊗[R] K),
        pairTensor₂ F (convPair G E) tx ty =
          pairTensor₃ F G E
            ((Coalgebra.comul (R := R)).lTensor H tx)
            ((Coalgebra.comul (R := R)).lTensor K ty) := by
      intro tx ty
      induction tx using TensorProduct.induction_on with
      | zero => simp
      | tmul x₁ x₂ =>
        induction ty using TensorProduct.induction_on with
        | zero => simp
        | tmul y₁ y₂ =>
          simp only [pairTensor₂, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
            convPair, LinearMap.comp_apply, LinearMap.lTensor_tmul]
          generalize Coalgebra.comul (R := R) x₂ = cx
          generalize Coalgebra.comul (R := R) y₂ = cy
          induction cx using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            induction cy using TensorProduct.induction_on with
            | zero => simp
            | tmul c d => simp [pairTensor₂, pairTensor₃]
            | add cy₁ cy₂ hcy₁ hcy₂ =>
              simp only [TensorProduct.tmul_add, map_add, mul_add, hcy₁, hcy₂]
          | add cx₁ cx₂ hcx₁ hcx₂ =>
            simp [TensorProduct.tmul_add, map_add, mul_add, hcx₁, hcx₂]
        | add ty₁ ty₂ hty₁ hty₂ => simp [map_add, hty₁, hty₂]
      | add tx₁ tx₂ htx₁ htx₂ => simp [map_add, htx₁, htx₂]
    change pairTensor₂ (convPair F G) E (Coalgebra.comul (R := R) x) (Coalgebra.comul (R := R) y) =
      pairTensor₂ F (convPair G E) (Coalgebra.comul (R := R) x) (Coalgebra.comul (R := R) y)
    rw [hLHS, hRHS]
    have hcx := LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := H)) x
    have hcy := LinearMap.congr_fun (Coalgebra.coassoc (R := R) (A := K)) y
    exact congrArg₂ (fun a b => pairTensor₃ F G E a b) hcx hcy
  have heq : BS_L = BS_R := calc
    BS_L = convPair BS_L unitB := (hunitR BS_L).symm
    _ = convPair BS_L (convPair B BS_R) := by rw [hR]
    _ = convPair (convPair BS_L B) BS_R := (hassoc BS_L B BS_R).symm
    _ = convPair unitB BS_R := by rw [hL]
    _ = BS_R := hunitL BS_R
  exact LinearMap.congr_fun (LinearMap.congr_fun heq h) k

/-- The canonical pairing `glPairing R n` is a Hopf algebra pairing. -/
private lemma glPairing_isHopfPairing (R : Type*) [CommRing R] (n : ℕ) :
    IsHopfPairing (glPairing R n) := by
  have h1L : ∀ f : CoordRingGL R n, glPairing R n 1 f = Coalgebra.counit (R := R) f := by
    intro f
    simp [glPairing_apply, map_one]
    rfl
  have h1R : ∀ u : Ugl R n, glPairing R n u 1 = Coalgebra.counit (R := R) u := by
    intro u
    rw [glPairing_apply, uglAction_one_apply, AlgHom.commutes]
    rfl
  have hmL : ∀ (u v : Ugl R n) (f : CoordRingGL R n),
      glPairing R n (u * v) f =
        pairTensor (glPairing R n) (u ⊗ₜ[R] v) (Coalgebra.comul (R := R) f) := by
    intro u v f
    rw [glPairing_apply, map_mul, Module.End.mul_apply]
    have hrec : uglAction R n v f =
        TensorProduct.rid R (CoordRingGL R n)
          (((glCounitAlgHom R n).toLinearMap.comp (uglAction R n v)).lTensor (CoordRingGL R n)
            (glComulAlgHom R n f)) := by
      have h2 : TensorProduct.rid R (CoordRingGL R n)
          ((Coalgebra.counit (R := R)).lTensor (CoordRingGL R n)
            (Coalgebra.comul (R := R) (uglAction R n v f))) = uglAction R n v f := by
        simp
      change uglAction R n v f = _
      rw [← h2]
      change TensorProduct.rid R (CoordRingGL R n)
          ((glCounitAlgHom R n).toLinearMap.lTensor (CoordRingGL R n)
            (glComulAlgHom R n (uglAction R n v f))) = _
      rw [glComul_comp_uglAction]
      congr 1
      change ((glCounitAlgHom R n).toLinearMap.lTensor (CoordRingGL R n) ∘ₗ
          (uglAction R n v).lTensor (CoordRingGL R n)) (glComulAlgHom R n f) = _
      rw [← LinearMap.lTensor_comp]
    rw [hrec]
    change glCounitAlgHom R n (uglAction R n u
        (TensorProduct.rid R (CoordRingGL R n)
          ((glPairing R n v).lTensor (CoordRingGL R n) (Coalgebra.comul (R := R) f)))) = _
    generalize Coalgebra.comul (R := R) f = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul f₁ f₂ =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, smul_eq_mul,
        pairTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mul_comm]
      rfl
    | add w₁ w₂ hw₁ hw₂ =>
      simp [map_add, hw₁, hw₂]
  have hmR : ∀ (u : Ugl R n) (f g : CoordRingGL R n),
      glPairing R n u (f * g) =
        pairTensor (glPairing R n) (Coalgebra.comul (R := R) u) (f ⊗ₜ[R] g) := by
    intro u f g
    rw [glPairing_apply, uglAction_mul_apply]
    generalize Coalgebra.comul (R := R) u = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u₁ u₂ =>
      simp [evalActTensor, pairTensor, glPairing_apply, map_mul]
    | add t₁ t₂ ht₁ ht₂ =>
      simp [map_add, ht₁, ht₂]
  exact
    { map_one_left := h1L
      map_one_right := h1R
      map_mul_left := hmL
      map_mul_right := hmR
      map_antipode := map_antipode_of_bialgPairing (glPairing R n) h1L h1R hmL hmR }

/-- Uniqueness: any Hopf pairing `B` agreeing with `A ↦ (t_{ij} ↦ A_{ij})` on generators
equals `glPairing R n`. -/
private lemma glPairing_unique (R : Type*) [CommRing R] (n : ℕ)
    (B : Ugl R n →ₗ[R] CoordRingGL R n →ₗ[R] R)
    (hB : IsHopfPairing B)
    (hgen : ∀ (A : Matrix (Fin n) (Fin n) R) (i j : Fin n),
      B (UniversalEnvelopingAlgebra.ι R A) (coord R n i j) = A i j) :
    B = glPairing R n := by
  have hprim : ∀ (A : Matrix (Fin n) (Fin n) R),
      B (UniversalEnvelopingAlgebra.ι R A) =
        glPairing R n (UniversalEnvelopingAlgebra.ι R A) := by
    intro A
    have hcom : Coalgebra.comul (R := R) (UniversalEnvelopingAlgebra.ι R A) =
        UniversalEnvelopingAlgebra.ι R A ⊗ₜ[R] 1 + 1 ⊗ₜ[R] UniversalEnvelopingAlgebra.ι R A := by
      change uglComulAlgHom R n (UniversalEnvelopingAlgebra.ι R A) = _
      simp [uglComulAlgHom]
    have hcu : Coalgebra.counit (R := R) (UniversalEnvelopingAlgebra.ι R A) = 0 := by
      change uglCounitAlgHom R n (UniversalEnvelopingAlgebra.ι R A) = 0
      simp [uglCounitAlgHom]
    apply deriv_ext_coord (glCounitAlgHom R n)
      (B (UniversalEnvelopingAlgebra.ι R A))
      (glPairing R n (UniversalEnvelopingAlgebra.ι R A))
    · rw [hB.map_one_right, hcu]
    · intro f g
      rw [hB.map_mul_right, hcom]
      simp only [map_add, LinearMap.add_apply, pairTensor, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, hB.map_one_left]
      change _ = Coalgebra.counit (R := R) f * B (UniversalEnvelopingAlgebra.ι R A) g +
        Coalgebra.counit (R := R) g * B (UniversalEnvelopingAlgebra.ι R A) f
      ring
    · rw [(glPairing_isHopfPairing R n).map_one_right, hcu]
    · intro f g
      rw [(glPairing_isHopfPairing R n).map_mul_right, hcom]
      simp only [map_add, LinearMap.add_apply, pairTensor, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, (glPairing_isHopfPairing R n).map_one_left]
      change _ = Coalgebra.counit (R := R) f *
          glPairing R n (UniversalEnvelopingAlgebra.ι R A) g +
        Coalgebra.counit (R := R) g *
          glPairing R n (UniversalEnvelopingAlgebra.ι R A) f
      ring
    · intro i j
      rw [hgen A i j, glPairing_ι_coord A i j]
  ext u f
  induction u using ugl_induction generalizing f with
  | halg r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, hB.map_one_left, (glPairing_isHopfPairing R n).map_one_left]
  | hι A =>
    exact LinearMap.congr_fun (hprim A) f
  | hadd a b ha hb =>
    simp [map_add, ha, hb]
  | hmul a b ha hb =>
    rw [hB.map_mul_left, (glPairing_isHopfPairing R n).map_mul_left]
    generalize Coalgebra.comul (R := R) f = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul f₁ f₂ =>
      simp only [pairTensor, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ha f₁, hb f₂]
    | add w₁ w₂ hw₁ hw₂ =>
      simp [map_add, hw₁, hw₂]

theorem main_proof :
    ∀ (R : Type*) [CommRing R] (n : ℕ),
      ∃! B : Ugl R n →ₗ[R] CoordRingGL R n →ₗ[R] R,
        IsHopfPairing B ∧
          ∀ (A : Matrix (Fin n) (Fin n) R) (i j : Fin n),
            B (UniversalEnvelopingAlgebra.ι R A) (coord R n i j) = A i j := by
  intro R _ n
  refine ⟨glPairing R n, ⟨glPairing_isHopfPairing R n, glPairing_ι_coord⟩, ?_⟩
  rintro B ⟨hB, hgen⟩
  exact glPairing_unique R n B hB hgen

end Pairing

end Mo58561Proof

theorem OMA.solution : type_of% @OMA.S_mo_58561.main :=
  Mo58561Proof.main_proof
