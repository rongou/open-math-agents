import OMAStatements.S_mo_307706
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Proof of MathOverflow 307706: Rationality of Formanek's torus quotient `T / S₄`

We give a self-contained elementary birational proof over any field `k` of characteristic `0`:
1. Construct the unique `S₄`-action `act` on `k(T) = FractionRing (MvPolynomial (Fin 3) k)`
   satisfying `σ(aᵢ) = a_{σ(i)}^{sgn(σ)}` via localization at `X₀ X₁ X₂`.
2. Apply the Cayley transform `bᵢ = (aᵢ - 1) / (aᵢ + 1)` to linearize the action to the
   permutation-times-sign representation, and pass to the Walsh/Hadamard basis `Y₀, Y₁, Y₂, Y₃`.
3. Form the Klein-four invariants `v₁ = Y₂ Y₃ / (Y₀ Y₁)`, `v₂ = Y₁ Y₃ / (Y₀ Y₂)`,
   `v₃ = Y₁ Y₂ / (Y₀ Y₃)` and their elementary symmetric polynomials `e₁, e₂, e₃` together with
   the `S₄`-invariant `W = (v₁ - v₂)(v₁ - v₃)(v₂ - v₃) / Y₀`.
4. Depress the cubic (`c = e₁/3`, `p = e₂ - e₁²/3`, `q = c³ + cp - e₃`) and parametrize the
   resulting conic in `(p, q, W)` rationally by `(c, t, R)` where `t = q/p`, `U = W/p`,
   `R = U / (-4p - 27 t²)`.
5. Show `[k(T) : k(c, t, R)] ≤ 24 = |S₄| = [k(T) : k(T)^{S₄}]`, deduce `k(c, t, R) = k(T)^{S₄}`,
   and conclude via transcendence degree that `c, t, R` are algebraically independent over `k`,
   yielding `k(T)^{S₄} ≃ₐ[k] k(T)`.
-/

namespace OMA.P_mo_307706

open OMA.S_mo_307706 MvPolynomial

private instance instCharZeroTorus (k : Type*) [Field k] [CharZero k] :
    CharZero (TorusFuncField k) :=
  ⟨fun _ _ h => Nat.cast_injective <| (algebraMap k (TorusFuncField k)).injective <| by
    simpa only [map_natCast] using h⟩

section Action

variable (k : Type*) [Field k]

private abbrev R (k : Type*) [Field k] := MvPolynomial (Fin 3) k

private noncomputable def sPoly : R k := X 0 * X 1 * X 2

private lemma sPoly_ne_zero : sPoly k ≠ 0 := by
  unfold sPoly
  exact mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)

private lemma torusCoord_ne_zero (i : Fin 4) : torusCoord k i ≠ 0 := by
  have hinj : Function.Injective (algebraMap (R k) (TorusFuncField k)) :=
    IsFractionRing.injective (R k) (TorusFuncField k)
  match i with
  | 0 => exact (map_ne_zero_iff _ hinj).mpr (X_ne_zero 0)
  | 1 => exact (map_ne_zero_iff _ hinj).mpr (X_ne_zero 1)
  | 2 => exact (map_ne_zero_iff _ hinj).mpr (X_ne_zero 2)
  | 3 => exact inv_ne_zero ((map_ne_zero_iff _ hinj).mpr (sPoly_ne_zero k))

private lemma torusCoord_prod :
    torusCoord k 0 * torusCoord k 1 * torusCoord k 2 * torusCoord k 3 = 1 := by
  have hs : algebraMap (R k) (TorusFuncField k) (sPoly k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (R k) (TorusFuncField k))).mpr (sPoly_ne_zero k)
  simpa [torusCoord, sPoly, map_mul] using mul_inv_cancel₀ hs

private lemma torusCoord_finset_prod :
    (∏ i : Fin 4, torusCoord k i) = 1 := by
  rw [Fin.prod_univ_four]
  exact torusCoord_prod k

private abbrev LaurentRing (k : Type*) [Field k] := Localization.Away (sPoly k)

private lemma isUnit_algebraMap_sPoly :
    IsUnit (algebraMap (R k) (LaurentRing k) (sPoly k)) :=
  IsLocalization.Away.algebraMap_isUnit (sPoly k)

private lemma isUnit_X0 : IsUnit (algebraMap (R k) (LaurentRing k) (X 0)) := by
  have h := isUnit_algebraMap_sPoly k
  dsimp only [sPoly] at h
  rw [map_mul, map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)

private lemma isUnit_X1 : IsUnit (algebraMap (R k) (LaurentRing k) (X 1)) := by
  have h := isUnit_algebraMap_sPoly k
  dsimp only [sPoly] at h
  rw [map_mul, map_mul] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)

private lemma isUnit_X2 : IsUnit (algebraMap (R k) (LaurentRing k) (X 2)) := by
  have h := isUnit_algebraMap_sPoly k
  dsimp only [sPoly] at h
  rw [map_mul, map_mul] at h
  exact isUnit_of_mul_isUnit_right h

private noncomputable def uA : Fin 4 → (LaurentRing k)ˣ
  | 0 => (isUnit_X0 k).unit
  | 1 => (isUnit_X1 k).unit
  | 2 => (isUnit_X2 k).unit
  | 3 => (isUnit_algebraMap_sPoly k).unit⁻¹

private lemma uA_val_castSucc (j : Fin 3) :
    ((uA k j.castSucc : (LaurentRing k)ˣ) : LaurentRing k) =
      algebraMap (R k) (LaurentRing k) (X j) := by
  fin_cases j <;> rfl

private lemma uA_prod : (∏ i : Fin 4, uA k i) = 1 := by
  apply Units.ext
  push_cast
  rw [Fin.prod_univ_four]
  change algebraMap (R k) (LaurentRing k) (X 0) * algebraMap (R k) (LaurentRing k) (X 1) *
      algebraMap (R k) (LaurentRing k) (X 2) *
      ↑(isUnit_algebraMap_sPoly k).unit⁻¹ = 1
  rw [← map_mul, ← map_mul]
  exact (isUnit_algebraMap_sPoly k).unit.mul_inv

private lemma uA_three : uA k 3 = (uA k 0 * uA k 1 * uA k 2)⁻¹ := by
  have h := uA_prod k
  rw [Fin.prod_univ_four] at h
  exact eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h)

private noncomputable def polyToLaurent (σ : Equiv.Perm (Fin 4)) :
    R k →+* LaurentRing k :=
  (MvPolynomial.aeval
    (fun j : Fin 3 => ((uA k (σ j.castSucc) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) :
      LaurentRing k))).toRingHom

private lemma isUnit_polyToLaurent_sPoly (σ : Equiv.Perm (Fin 4)) :
    IsUnit (polyToLaurent k σ (sPoly k)) := by
  simp only [polyToLaurent, sPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_X]
  exact ((uA k (σ 0) ^ (Equiv.Perm.sign σ : ℤ)).isUnit.mul
    (uA k (σ 1) ^ (Equiv.Perm.sign σ : ℤ)).isUnit).mul
    (uA k (σ 2) ^ (Equiv.Perm.sign σ : ℤ)).isUnit

private noncomputable def laurentHom (σ : Equiv.Perm (Fin 4)) :
    LaurentRing k →+* LaurentRing k :=
  IsLocalization.Away.lift (sPoly k) (isUnit_polyToLaurent_sPoly k σ)

private lemma laurentHom_uA (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    laurentHom k σ (uA k i : LaurentRing k) =
      ((uA k (σ i) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k) := by
  match i with
  | 0 =>
    change laurentHom k σ (algebraMap (R k) (LaurentRing k) (X 0)) = _
    rw [laurentHom, IsLocalization.Away.lift_eq]
    simp [polyToLaurent]
  | 1 =>
    change laurentHom k σ (algebraMap (R k) (LaurentRing k) (X 1)) = _
    rw [laurentHom, IsLocalization.Away.lift_eq]
    simp [polyToLaurent]
  | 2 =>
    change laurentHom k σ (algebraMap (R k) (LaurentRing k) (X 2)) = _
    rw [laurentHom, IsLocalization.Away.lift_eq]
    simp [polyToLaurent]
  | 3 =>
    have h3 : (uA k 3 : LaurentRing k) *
        ((uA k 0 : LaurentRing k) * (uA k 1 : LaurentRing k) * (uA k 2 : LaurentRing k)) = 1 := by
      have := uA_three k
      rw [this]
      exact (uA k 0 * uA k 1 * uA k 2).inv_mul
    have hprodσ : (∏ j : Fin 4, uA k (σ j)) = 1 := by
      rw [Equiv.prod_comp σ (uA k)]
      exact uA_prod k
    have hσ3 : (uA k (σ 3) ^ (Equiv.Perm.sign σ : ℤ)) *
        ((uA k (σ 0) ^ (Equiv.Perm.sign σ : ℤ)) * (uA k (σ 1) ^ (Equiv.Perm.sign σ : ℤ)) *
          (uA k (σ 2) ^ (Equiv.Perm.sign σ : ℤ))) = 1 := by
      rw [← mul_zpow, ← mul_zpow, ← mul_zpow]
      have h1 : uA k (σ 3) * (uA k (σ 0) * uA k (σ 1) * uA k (σ 2)) = 1 := by
        rw [Fin.prod_univ_four] at hprodσ
        calc uA k (σ 3) * (uA k (σ 0) * uA k (σ 1) * uA k (σ 2))
            = uA k (σ 0) * uA k (σ 1) * uA k (σ 2) * uA k (σ 3) := by ac_rfl
          _ = 1 := hprodσ
      rw [h1, one_zpow]
    have h0 : laurentHom k σ (uA k 0 : LaurentRing k) =
        ((uA k (σ 0) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k) := by
      change laurentHom k σ (algebraMap (R k) (LaurentRing k) (X 0)) = _
      rw [laurentHom, IsLocalization.Away.lift_eq]; simp [polyToLaurent]
    have h1 : laurentHom k σ (uA k 1 : LaurentRing k) =
        ((uA k (σ 1) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k) := by
      change laurentHom k σ (algebraMap (R k) (LaurentRing k) (X 1)) = _
      rw [laurentHom, IsLocalization.Away.lift_eq]; simp [polyToLaurent]
    have h2 : laurentHom k σ (uA k 2 : LaurentRing k) =
        ((uA k (σ 2) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k) := by
      change laurentHom k σ (algebraMap (R k) (LaurentRing k) (X 2)) = _
      rw [laurentHom, IsLocalization.Away.lift_eq]; simp [polyToLaurent]
    have happ := congrArg (laurentHom k σ) h3
    rw [map_mul, map_mul, map_mul, map_one, h0, h1, h2] at happ
    have hσ3' : ((uA k (σ 3) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k) *
        (((uA k (σ 0) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k) *
          ((uA k (σ 1) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k) *
          ((uA k (σ 2) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k)) = 1 := by
      simpa [Units.val_mul] using congrArg Units.val hσ3
    have hu : IsUnit (((uA k (σ 0) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k) *
        ((uA k (σ 1) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k) *
        ((uA k (σ 2) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k)) :=
      ((uA k (σ 0) ^ (Equiv.Perm.sign σ : ℤ)).isUnit.mul
        (uA k (σ 1) ^ (Equiv.Perm.sign σ : ℤ)).isUnit).mul
        (uA k (σ 2) ^ (Equiv.Perm.sign σ : ℤ)).isUnit
    exact hu.mul_right_cancel (happ.trans hσ3'.symm)

private lemma laurentHom_comp (σ τ : Equiv.Perm (Fin 4)) :
    (laurentHom k σ).comp (laurentHom k τ) = laurentHom k (σ * τ) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (sPoly k))
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, laurentHom, IsLocalization.Away.lift_eq, polyToLaurent,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    change laurentHom k σ (algebraMap (R k) (LaurentRing k) (C c)) = _
    rw [laurentHom, IsLocalization.Away.lift_eq]
    simp [polyToLaurent]
  · intro j
    simp only [RingHom.comp_apply]
    rw [← uA_val_castSucc, laurentHom_uA, laurentHom_uA]
    have hmap : laurentHom k σ
        ((uA k (τ j.castSucc) ^ (Equiv.Perm.sign τ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k) =
        ((Units.map (laurentHom k σ : LaurentRing k →* LaurentRing k)
          (uA k (τ j.castSucc) ^ (Equiv.Perm.sign τ : ℤ)) : (LaurentRing k)ˣ) : LaurentRing k) :=
      rfl
    rw [hmap, map_zpow]
    have hunit : Units.map (laurentHom k σ : LaurentRing k →* LaurentRing k) (uA k (τ j.castSucc)) =
        uA k (σ (τ j.castSucc)) ^ (Equiv.Perm.sign σ : ℤ) := by
      apply Units.ext
      exact laurentHom_uA k σ (τ j.castSucc)
    rw [hunit, ← zpow_mul]
    congr 2
    rw [map_mul, Units.val_mul]

private lemma laurentHom_one : laurentHom k 1 = RingHom.id (LaurentRing k) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (sPoly k))
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingHom.id_apply, laurentHom, IsLocalization.Away.lift_eq,
      polyToLaurent, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    exact IsScalarTower.algebraMap_apply k (R k) (LaurentRing k) c
  · intro j
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [← uA_val_castSucc, laurentHom_uA]
    simp

private lemma laurentHom_injective (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (laurentHom k σ) := by
  intro x y hxy
  have h := congrArg (laurentHom k σ⁻¹) hxy
  have hcomp : (laurentHom k σ⁻¹).comp (laurentHom k σ) = RingHom.id (LaurentRing k) := by
    rw [laurentHom_comp, inv_mul_cancel, laurentHom_one]
  simpa [RingHom.comp_apply] using
    (congrArg (fun f : LaurentRing k →+* LaurentRing k => f x) hcomp).symm.trans
      (h.trans (congrArg (fun f : LaurentRing k →+* LaurentRing k => f y) hcomp))

private noncomputable def laurentToField : LaurentRing k →+* TorusFuncField k :=
  IsLocalization.Away.lift (sPoly k)
    (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (R k) (TorusFuncField k))).mpr
      (sPoly_ne_zero k)))

private lemma laurentToField_injective : Function.Injective (laurentToField k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (sPoly k)) x
  have hmk : laurentToField k (IsLocalization.mk' (LaurentRing k) r m) *
      algebraMap (R k) (TorusFuncField k) m.1 =
      algebraMap (R k) (TorusFuncField k) r := by
    have h1 := IsLocalization.mk'_spec' (LaurentRing k) r m
    have h2 := congrArg (laurentToField k) h1
    rw [map_mul] at h2
    simpa [laurentToField, IsLocalization.Away.lift_eq, mul_comm] using h2
  rw [hx, zero_mul] at hmk
  have hr : r = 0 :=
    IsFractionRing.injective (R k) (TorusFuncField k) (by rw [map_zero]; exact hmk.symm)
  change IsLocalization.mk' (LaurentRing k) r m = 0
  rw [hr, IsLocalization.mk'_zero]

private lemma laurentToField_uA (i : Fin 4) :
    laurentToField k (uA k i : LaurentRing k) = torusCoord k i := by
  match i with
  | 0 =>
    change laurentToField k (algebraMap (R k) (LaurentRing k) (X 0)) = _
    rw [laurentToField, IsLocalization.Away.lift_eq]; rfl
  | 1 =>
    change laurentToField k (algebraMap (R k) (LaurentRing k) (X 1)) = _
    rw [laurentToField, IsLocalization.Away.lift_eq]; rfl
  | 2 =>
    change laurentToField k (algebraMap (R k) (LaurentRing k) (X 2)) = _
    rw [laurentToField, IsLocalization.Away.lift_eq]; rfl
  | 3 =>
    have h3 : (uA k 3 : LaurentRing k) * algebraMap (R k) (LaurentRing k) (sPoly k) = 1 :=
      (isUnit_algebraMap_sPoly k).unit.inv_mul
    have happ := congrArg (laurentToField k) h3
    rw [map_mul, map_one] at happ
    have hs : laurentToField k (algebraMap (R k) (LaurentRing k) (sPoly k)) =
        algebraMap (R k) (TorusFuncField k) (sPoly k) := by
      rw [laurentToField, IsLocalization.Away.lift_eq]
    rw [hs] at happ
    exact eq_inv_of_mul_eq_one_left happ

private noncomputable def polyToField (σ : Equiv.Perm (Fin 4)) :
    R k →ₐ[k] TorusFuncField k :=
  MvPolynomial.aeval (fun j : Fin 3 => (torusCoord k (σ j.castSucc)) ^ (Equiv.Perm.sign σ : ℤ))

private lemma polyToField_eq (σ : Equiv.Perm (Fin 4)) (r : R k) :
    polyToField k σ r = laurentToField k (laurentHom k σ (algebraMap (R k) (LaurentRing k) r)) := by
  have h : (polyToField k σ).toRingHom =
      ((laurentToField k).comp (laurentHom k σ)).comp (algebraMap (R k) (LaurentRing k)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [polyToField, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
        RingHom.comp_apply, laurentHom, IsLocalization.Away.lift_eq, polyToLaurent,
        laurentToField]
      rw [IsScalarTower.algebraMap_apply k (R k) (LaurentRing k) c,
        IsLocalization.Away.lift_eq,
        IsScalarTower.algebraMap_apply k (R k) (TorusFuncField k) c]
    · intro j
      simp only [polyToField, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
        RingHom.comp_apply]
      rw [← uA_val_castSucc, laurentHom_uA]
      have hmap : laurentToField k
          ((uA k (σ j.castSucc) ^ (Equiv.Perm.sign σ : ℤ) : (LaurentRing k)ˣ) : LaurentRing k) =
          ((Units.map (laurentToField k : LaurentRing k →* TorusFuncField k)
            (uA k (σ j.castSucc) ^ (Equiv.Perm.sign σ : ℤ)) : (TorusFuncField k)ˣ) :
            TorusFuncField k) := rfl
      rw [hmap, map_zpow]
      push_cast
      rw [Units.coe_map, MonoidHom.coe_coe, laurentToField_uA]
  exact congrArg (fun f : R k →+* TorusFuncField k => f r) h

private lemma algebraMap_laurent_injective :
    Function.Injective (algebraMap (R k) (LaurentRing k)) := by
  apply IsLocalization.injective (M := Submonoid.powers (sPoly k)) (LaurentRing k)
  intro y hy
  rcases hy with ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (sPoly_ne_zero k))

private lemma polyToField_injective (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (polyToField k σ) := by
  intro x y hxy
  rw [polyToField_eq, polyToField_eq] at hxy
  exact algebraMap_laurent_injective k (laurentHom_injective k σ (laurentToField_injective k hxy))

private noncomputable def actHom (σ : Equiv.Perm (Fin 4)) :
    TorusFuncField k →ₐ[k] TorusFuncField k :=
  IsFractionRing.liftAlgHom (polyToField_injective k σ)

private lemma actHom_torusCoord (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    actHom k σ (torusCoord k i) = (torusCoord k (σ i)) ^ (Equiv.Perm.sign σ : ℤ) := by
  match i with
  | 0 =>
    change IsFractionRing.lift (polyToField_injective k σ) (algebraMap (R k) _ (X 0)) = _
    rw [IsFractionRing.lift_algebraMap]; simp [polyToField]
  | 1 =>
    change IsFractionRing.lift (polyToField_injective k σ) (algebraMap (R k) _ (X 1)) = _
    rw [IsFractionRing.lift_algebraMap]; simp [polyToField]
  | 2 =>
    change IsFractionRing.lift (polyToField_injective k σ) (algebraMap (R k) _ (X 2)) = _
    rw [IsFractionRing.lift_algebraMap]; simp [polyToField]
  | 3 =>
    have h3 : torusCoord k 3 = (torusCoord k 0 * torusCoord k 1 * torusCoord k 2)⁻¹ := by
      simp [torusCoord, map_mul]
    rw [h3, map_inv₀, map_mul, map_mul]
    have h0 : actHom k σ (torusCoord k 0) = (torusCoord k (σ 0)) ^ (Equiv.Perm.sign σ : ℤ) := by
      change IsFractionRing.lift (polyToField_injective k σ) (algebraMap (R k) _ (X 0)) = _
      rw [IsFractionRing.lift_algebraMap]; simp [polyToField]
    have h1 : actHom k σ (torusCoord k 1) = (torusCoord k (σ 1)) ^ (Equiv.Perm.sign σ : ℤ) := by
      change IsFractionRing.lift (polyToField_injective k σ) (algebraMap (R k) _ (X 1)) = _
      rw [IsFractionRing.lift_algebraMap]; simp [polyToField]
    have h2 : actHom k σ (torusCoord k 2) = (torusCoord k (σ 2)) ^ (Equiv.Perm.sign σ : ℤ) := by
      change IsFractionRing.lift (polyToField_injective k σ) (algebraMap (R k) _ (X 2)) = _
      rw [IsFractionRing.lift_algebraMap]; simp [polyToField]
    rw [h0, h1, h2]
    have hprodσ : (∏ j : Fin 4, torusCoord k (σ j)) = 1 := by
      rw [Equiv.prod_comp σ (torusCoord k)]
      exact torusCoord_finset_prod k
    rw [Fin.prod_univ_four] at hprodσ
    have hσ3 : torusCoord k (σ 3) =
        (torusCoord k (σ 0) * torusCoord k (σ 1) * torusCoord k (σ 2))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hprodσ)
    rw [hσ3, inv_zpow, mul_zpow, mul_zpow]

private lemma torusCoord_castSucc (j : Fin 3) :
    torusCoord k j.castSucc = algebraMap (R k) (TorusFuncField k) (X j) := by
  fin_cases j <;> rfl

private lemma algHom_ext_torus {f g : TorusFuncField k →ₐ[k] TorusFuncField k}
    (h : ∀ j : Fin 3, f (torusCoord k j.castSucc) = g (torusCoord k j.castSucc)) : f = g := by
  have h1 : f.comp (IsScalarTower.toAlgHom k (R k) (TorusFuncField k)) =
      g.comp (IsScalarTower.toAlgHom k (R k) (TorusFuncField k)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa [IsScalarTower.toAlgHom_apply, ← torusCoord_castSucc] using h j
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext (A := R k)
  intro x
  exact AlgHom.congr_fun h1 x

private lemma actHom_comp (σ τ : Equiv.Perm (Fin 4)) :
    (actHom k σ).comp (actHom k τ) = actHom k (σ * τ) := by
  apply algHom_ext_torus k
  intro j
  simp only [AlgHom.comp_apply]
  rw [actHom_torusCoord, map_zpow₀, actHom_torusCoord, actHom_torusCoord, ← zpow_mul]
  congr 1
  rw [map_mul, Units.val_mul]

private lemma actHom_one : actHom k 1 = AlgHom.id k (TorusFuncField k) := by
  apply algHom_ext_torus k
  intro j
  rw [actHom_torusCoord]
  simp

private noncomputable def torusAct :
    Equiv.Perm (Fin 4) →* (TorusFuncField k ≃ₐ[k] TorusFuncField k) where
  toFun σ := AlgEquiv.ofAlgHom (actHom k σ) (actHom k σ⁻¹)
    (by rw [actHom_comp, mul_inv_cancel, actHom_one])
    (by rw [actHom_comp, inv_mul_cancel, actHom_one])
  map_one' := by
    ext x
    change actHom k 1 x = x
    rw [actHom_one]; rfl
  map_mul' σ τ := by
    ext x
    change actHom k (σ * τ) x = actHom k σ (actHom k τ x)
    rw [← actHom_comp]; rfl

private lemma torusAct_coord (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    torusAct k σ (torusCoord k i) = (torusCoord k (σ i)) ^ (Equiv.Perm.sign σ : ℤ) :=
  actHom_torusCoord k σ i

private lemma torusAct_unique
    (act' : Equiv.Perm (Fin 4) →* (TorusFuncField k ≃ₐ[k] TorusFuncField k))
    (hact' : ∀ (σ : Equiv.Perm (Fin 4)) (i : Fin 4),
      act' σ (torusCoord k i) = (torusCoord k (σ i)) ^ (Equiv.Perm.sign σ : ℤ)) :
    act' = torusAct k := by
  ext σ x
  have heq : (act' σ : TorusFuncField k →ₐ[k] TorusFuncField k) =
      (torusAct k σ : TorusFuncField k →ₐ[k] TorusFuncField k) := by
    apply algHom_ext_torus k
    intro j
    exact (hact' σ j.castSucc).trans (torusAct_coord k σ j.castSucc).symm
  exact congrArg (fun f : TorusFuncField k →ₐ[k] TorusFuncField k => f x) heq

end Action

section EvalAt

variable {k : Type*} [Field k]

private def pt : Fin 3 → k := ![-3, -2, 4]

private def aVal : Fin 4 → ℚ
  | 0 => -3
  | 1 => -2
  | 2 => 4
  | 3 => 1 / 24

private def bVal : Fin 4 → ℚ
  | 0 => 2
  | 1 => 3
  | 2 => 3 / 5
  | 3 => -23 / 25

private def EvalAt (x : TorusFuncField k) (q : ℚ) : Prop :=
  ∃ (num den : R k),
    algebraMap (R k) (TorusFuncField k) den * x = algebraMap (R k) (TorusFuncField k) num ∧
    MvPolynomial.eval (pt (k := k)) den ≠ 0 ∧
    MvPolynomial.eval (pt (k := k)) num = (q : k) * MvPolynomial.eval (pt (k := k)) den

private lemma EvalAt.rat [CharZero k] (q : ℚ) : EvalAt (k := k) (q : TorusFuncField k) q := by
  refine ⟨C (q : k), 1, ?_, by simp, by simp⟩
  simp [map_one]
  change (q : TorusFuncField k) = algebraMap k (TorusFuncField k) (q : k)
  exact (map_ratCast (algebraMap k (TorusFuncField k)) q).symm

private lemma EvalAt.one [CharZero k] : EvalAt (k := k) 1 1 := by
  simpa using EvalAt.rat (k := k) 1

private lemma EvalAt.ofNat [CharZero k] (n : ℕ) [n.AtLeastTwo] :
    EvalAt (k := k) (OfNat.ofNat n : TorusFuncField k) (OfNat.ofNat n : ℚ) := by
  simpa using EvalAt.rat (k := k) (OfNat.ofNat n : ℚ)

private lemma EvalAt.add [CharZero k] {x y : TorusFuncField k} {qx qy : ℚ}
    (hx : EvalAt x qx) (hy : EvalAt y qy) : EvalAt (x + y) (qx + qy) := by
  rcases hx with ⟨nx, dx, hxeq, hdx, hxv⟩
  rcases hy with ⟨ny, dy, hyeq, hdy, hyv⟩
  refine ⟨nx * dy + ny * dx, dx * dy, ?_, by simp [hdx, hdy], ?_⟩
  · calc algebraMap (R k) (TorusFuncField k) (dx * dy) * (x + y)
        = algebraMap (R k) (TorusFuncField k) dy * (algebraMap (R k) (TorusFuncField k) dx * x) +
          algebraMap (R k) (TorusFuncField k) dx * (algebraMap (R k) (TorusFuncField k) dy * y) := by
            rw [map_mul]; ring
      _ = algebraMap (R k) (TorusFuncField k) dy * algebraMap (R k) (TorusFuncField k) nx +
          algebraMap (R k) (TorusFuncField k) dx * algebraMap (R k) (TorusFuncField k) ny := by
            rw [hxeq, hyeq]
      _ = algebraMap (R k) (TorusFuncField k) (nx * dy + ny * dx) := by
            rw [map_add, map_mul, map_mul]; ring
  · simp only [map_add, map_mul, hxv, hyv, Rat.cast_add]
    ring

private lemma EvalAt.neg {x : TorusFuncField k} {qx : ℚ} (hx : EvalAt x qx) :
    EvalAt (-x) (-qx) := by
  rcases hx with ⟨nx, dx, hxeq, hdx, hxv⟩
  refine ⟨-nx, dx, ?_, hdx, ?_⟩
  · rw [mul_neg, hxeq, map_neg]
  · simp [hxv]

private lemma EvalAt.sub [CharZero k] {x y : TorusFuncField k} {qx qy : ℚ}
    (hx : EvalAt x qx) (hy : EvalAt y qy) : EvalAt (x - y) (qx - qy) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

private lemma EvalAt.mul [CharZero k] {x y : TorusFuncField k} {qx qy : ℚ}
    (hx : EvalAt x qx) (hy : EvalAt y qy) : EvalAt (x * y) (qx * qy) := by
  rcases hx with ⟨nx, dx, hxeq, hdx, hxv⟩
  rcases hy with ⟨ny, dy, hyeq, hdy, hyv⟩
  refine ⟨nx * ny, dx * dy, ?_, by simp [hdx, hdy], ?_⟩
  · calc algebraMap (R k) (TorusFuncField k) (dx * dy) * (x * y)
        = (algebraMap (R k) (TorusFuncField k) dx * x) *
          (algebraMap (R k) (TorusFuncField k) dy * y) := by rw [map_mul]; ring
      _ = algebraMap (R k) (TorusFuncField k) nx * algebraMap (R k) (TorusFuncField k) ny := by
            rw [hxeq, hyeq]
      _ = algebraMap (R k) (TorusFuncField k) (nx * ny) := by rw [map_mul]
  · simp only [map_mul, hxv, hyv, Rat.cast_mul]
    ring

private lemma EvalAt.ne_zero [CharZero k] {x : TorusFuncField k} {qx : ℚ}
    (hx : EvalAt x qx) (hq : qx ≠ 0) : x ≠ 0 := by
  intro h0
  rcases hx with ⟨nx, dx, hxeq, hdx, hxv⟩
  rw [h0, mul_zero] at hxeq
  have hnx : nx = 0 :=
    IsFractionRing.injective (R k) (TorusFuncField k) (by rw [map_zero]; exact hxeq.symm)
  rw [hnx, map_zero] at hxv
  have hqk : (qx : k) ≠ 0 := Rat.cast_ne_zero.mpr hq
  exact mul_ne_zero hqk hdx hxv.symm

private lemma EvalAt.inv [CharZero k] {x : TorusFuncField k} {qx : ℚ}
    (hx : EvalAt x qx) (hq : qx ≠ 0) : EvalAt x⁻¹ qx⁻¹ := by
  have hxne : x ≠ 0 := hx.ne_zero hq
  rcases hx with ⟨nx, dx, hxeq, hdx, hxv⟩
  have hnxv : MvPolynomial.eval (pt (k := k)) nx ≠ 0 := by
    rw [hxv]; exact mul_ne_zero (Rat.cast_ne_zero.mpr hq) hdx
  refine ⟨dx, nx, ?_, hnxv, ?_⟩
  · calc algebraMap (R k) (TorusFuncField k) nx * x⁻¹
        = (algebraMap (R k) (TorusFuncField k) dx * x) * x⁻¹ := by rw [hxeq]
      _ = algebraMap (R k) (TorusFuncField k) dx := mul_inv_cancel_right₀ hxne _
  · rw [hxv, Rat.cast_inv, ← mul_assoc, inv_mul_cancel₀ (Rat.cast_ne_zero.mpr hq), one_mul]

private lemma EvalAt.div [CharZero k] {x y : TorusFuncField k} {qx qy : ℚ}
    (hx : EvalAt x qx) (hy : EvalAt y qy) (hqy : qy ≠ 0) : EvalAt (x / y) (qx / qy) := by
  simpa [div_eq_mul_inv] using hx.mul (hy.inv hqy)

private lemma EvalAt.pow [CharZero k] {x : TorusFuncField k} {qx : ℚ}
    (hx : EvalAt x qx) : ∀ n : ℕ, EvalAt (x ^ n) (qx ^ n)
  | 0 => by simpa using EvalAt.one (k := k)
  | n + 1 => by simpa [pow_succ] using (hx.pow n).mul hx

private lemma EvalAt.eq_rat {x : TorusFuncField k} {q₁ q₂ : ℚ}
    (h : EvalAt x q₁) (heq : q₁ = q₂) : EvalAt x q₂ :=
  heq ▸ h

private lemma EvalAt.ne_of_ne [CharZero k] {x y : TorusFuncField k} {qx qy : ℚ}
    (hx : EvalAt x qx) (hy : EvalAt y qy) (hne : qx ≠ qy) : x ≠ y := by
  intro hxy
  subst hxy
  have h0 : EvalAt (x - x) (qx - qy) := hx.sub hy
  rw [sub_self] at h0
  exact h0.ne_zero (sub_ne_zero.mpr hne) rfl

private lemma evalAt_torusCoord [CharZero k] : ∀ i : Fin 4,
    EvalAt (torusCoord k i) (aVal i)
  | 0 => ⟨X 0, 1, by simp [torusCoord], by simp, by simp [pt, aVal]⟩
  | 1 => ⟨X 1, 1, by simp [torusCoord], by simp, by simp [pt, aVal]⟩
  | 2 => ⟨X 2, 1, by simp [torusCoord], by simp, by simp [pt, aVal]⟩
  | 3 => by
      have h0 : EvalAt (torusCoord k 0) (-3) := ⟨X 0, 1, by simp [torusCoord], by simp, by simp [pt]⟩
      have h1 : EvalAt (torusCoord k 1) (-2) := ⟨X 1, 1, by simp [torusCoord], by simp, by simp [pt]⟩
      have h2 : EvalAt (torusCoord k 2) 4 := ⟨X 2, 1, by simp [torusCoord], by simp, by simp [pt]⟩
      have h3 : torusCoord k 3 = (torusCoord k 0 * torusCoord k 1 * torusCoord k 2)⁻¹ := by
        simp [torusCoord, map_mul]
      rw [h3]
      exact ((h0.mul h1).mul h2).inv (by norm_num) |>.eq_rat (by norm_num [aVal])

end EvalAt

section Birational

variable (k : Type*) [Field k] [CharZero k]

private noncomputable def bCoord (i : Fin 4) : TorusFuncField k :=
  (torusCoord k i - 1) / (torusCoord k i + 1)

private noncomputable def Y0 : TorusFuncField k :=
  (bCoord k 0 + bCoord k 1 + bCoord k 2 + bCoord k 3) / 4

private noncomputable def Y1 : TorusFuncField k :=
  (bCoord k 0 + bCoord k 1 - bCoord k 2 - bCoord k 3) / 4

private noncomputable def Y2 : TorusFuncField k :=
  (bCoord k 0 - bCoord k 1 + bCoord k 2 - bCoord k 3) / 4

private noncomputable def Y3 : TorusFuncField k :=
  (bCoord k 0 - bCoord k 1 - bCoord k 2 + bCoord k 3) / 4

private noncomputable def v1 : TorusFuncField k := Y2 k * Y3 k / (Y0 k * Y1 k)
private noncomputable def v2 : TorusFuncField k := Y1 k * Y3 k / (Y0 k * Y2 k)
private noncomputable def v3 : TorusFuncField k := Y1 k * Y2 k / (Y0 k * Y3 k)

private noncomputable def e1 : TorusFuncField k := v1 k + v2 k + v3 k
private noncomputable def e2 : TorusFuncField k := v1 k * v2 k + v1 k * v3 k + v2 k * v3 k
private noncomputable def e3 : TorusFuncField k := v1 k * v2 k * v3 k

private noncomputable def Winv : TorusFuncField k :=
  (v1 k - v2 k) * (v1 k - v3 k) * (v2 k - v3 k) / Y0 k

private noncomputable def cInv : TorusFuncField k := e1 k / 3
private noncomputable def pInv : TorusFuncField k := e2 k - e1 k ^ 2 / 3
private noncomputable def qInv : TorusFuncField k := cInv k ^ 3 + cInv k * pInv k - e3 k
private noncomputable def tInv : TorusFuncField k := qInv k / pInv k
private noncomputable def Uinv : TorusFuncField k := Winv k / pInv k
private noncomputable def Rinv : TorusFuncField k := Uinv k / (-4 * pInv k - 27 * tInv k ^ 2)

/-! ### Nonvanishing of all denominators via specialization at `(-3, -2, 4)` -/

private lemma evalAt_bCoord : ∀ i : Fin 4, EvalAt (bCoord k i) (bVal i)
  | 0 => ((evalAt_torusCoord 0).sub .one).div ((evalAt_torusCoord 0).add .one) (by norm_num [aVal])
      |>.eq_rat (by norm_num [aVal, bVal])
  | 1 => ((evalAt_torusCoord 1).sub .one).div ((evalAt_torusCoord 1).add .one) (by norm_num [aVal])
      |>.eq_rat (by norm_num [aVal, bVal])
  | 2 => ((evalAt_torusCoord 2).sub .one).div ((evalAt_torusCoord 2).add .one) (by norm_num [aVal])
      |>.eq_rat (by norm_num [aVal, bVal])
  | 3 => ((evalAt_torusCoord 3).sub .one).div ((evalAt_torusCoord 3).add .one) (by norm_num [aVal])
      |>.eq_rat (by norm_num [aVal, bVal])

private lemma a_add_one_ne_zero (i : Fin 4) : torusCoord k i + 1 ≠ 0 := by
  match i with
  | 0 => exact ((evalAt_torusCoord (k := k) 0).add .one).ne_zero (by norm_num [aVal])
  | 1 => exact ((evalAt_torusCoord (k := k) 1).add .one).ne_zero (by norm_num [aVal])
  | 2 => exact ((evalAt_torusCoord (k := k) 2).add .one).ne_zero (by norm_num [aVal])
  | 3 => exact ((evalAt_torusCoord (k := k) 3).add .one).ne_zero (by norm_num [aVal])

private lemma one_sub_b_ne_zero (i : Fin 4) : 1 - bCoord k i ≠ 0 := by
  match i with
  | 0 => exact (EvalAt.one.sub (evalAt_bCoord k 0)).ne_zero (by norm_num [bVal])
  | 1 => exact (EvalAt.one.sub (evalAt_bCoord k 1)).ne_zero (by norm_num [bVal])
  | 2 => exact (EvalAt.one.sub (evalAt_bCoord k 2)).ne_zero (by norm_num [bVal])
  | 3 => exact (EvalAt.one.sub (evalAt_bCoord k 3)).ne_zero (by norm_num [bVal])

private lemma evalAt_Y0 : EvalAt (Y0 k) (117 / 100) :=
  ((((evalAt_bCoord k 0).add (evalAt_bCoord k 1)).add (evalAt_bCoord k 2)).add
    (evalAt_bCoord k 3)).div (EvalAt.ofNat 4) (by norm_num) |>.eq_rat (by norm_num [bVal])

private lemma evalAt_Y1 : EvalAt (Y1 k) (133 / 100) :=
  ((((evalAt_bCoord k 0).add (evalAt_bCoord k 1)).sub (evalAt_bCoord k 2)).sub
    (evalAt_bCoord k 3)).div (EvalAt.ofNat 4) (by norm_num) |>.eq_rat (by norm_num [bVal])

private lemma evalAt_Y2 : EvalAt (Y2 k) (13 / 100) :=
  ((((evalAt_bCoord k 0).sub (evalAt_bCoord k 1)).add (evalAt_bCoord k 2)).sub
    (evalAt_bCoord k 3)).div (EvalAt.ofNat 4) (by norm_num) |>.eq_rat (by norm_num [bVal])

private lemma evalAt_Y3 : EvalAt (Y3 k) (-63 / 100) :=
  ((((evalAt_bCoord k 0).sub (evalAt_bCoord k 1)).sub (evalAt_bCoord k 2)).add
    (evalAt_bCoord k 3)).div (EvalAt.ofNat 4) (by norm_num) |>.eq_rat (by norm_num [bVal])

private lemma Y0_ne_zero : Y0 k ≠ 0 := (evalAt_Y0 k).ne_zero (by norm_num)
private lemma Y1_ne_zero : Y1 k ≠ 0 := (evalAt_Y1 k).ne_zero (by norm_num)
private lemma Y2_ne_zero : Y2 k ≠ 0 := (evalAt_Y2 k).ne_zero (by norm_num)
private lemma Y3_ne_zero : Y3 k ≠ 0 := (evalAt_Y3 k).ne_zero (by norm_num)

private lemma evalAt_v1 : EvalAt (v1 k) (-1 / 19) :=
  ((evalAt_Y2 k).mul (evalAt_Y3 k)).div ((evalAt_Y0 k).mul (evalAt_Y1 k)) (by norm_num)
    |>.eq_rat (by norm_num)

private lemma evalAt_v2 : EvalAt (v2 k) (-931 / 169) :=
  ((evalAt_Y1 k).mul (evalAt_Y3 k)).div ((evalAt_Y0 k).mul (evalAt_Y2 k)) (by norm_num)
    |>.eq_rat (by norm_num)

private lemma evalAt_v3 : EvalAt (v3 k) (-19 / 81) :=
  ((evalAt_Y1 k).mul (evalAt_Y2 k)).div ((evalAt_Y0 k).mul (evalAt_Y3 k)) (by norm_num)
    |>.eq_rat (by norm_num)

private lemma evalAt_e1 : EvalAt (e1 k) (-1507507 / 260091) :=
  ((evalAt_v1 k).add (evalAt_v2 k)).add (evalAt_v3 k) |>.eq_rat (by norm_num)

private lemma evalAt_e2 : EvalAt (e2 k) (1679 / 1053) :=
  (((evalAt_v1 k).mul (evalAt_v2 k)).add ((evalAt_v1 k).mul (evalAt_v3 k))).add
    ((evalAt_v2 k).mul (evalAt_v3 k)) |>.eq_rat (by norm_num)

private lemma evalAt_e3 : EvalAt (e3 k) (-931 / 13689) :=
  ((evalAt_v1 k).mul (evalAt_v2 k)).mul (evalAt_v3 k) |>.eq_rat (by norm_num)

private lemma evalAt_Winv : EvalAt (Winv k) (-32704000000 / 7308160119) :=
  ((((evalAt_v1 k).sub (evalAt_v2 k)).mul ((evalAt_v1 k).sub (evalAt_v3 k))).mul
    ((evalAt_v2 k).sub (evalAt_v3 k))).div (evalAt_Y0 k) (by norm_num) |>.eq_rat (by norm_num)

private lemma Winv_ne_zero : Winv k ≠ 0 := (evalAt_Winv k).ne_zero (by norm_num)

private lemma evalAt_cInv : EvalAt (cInv k) (-1507507 / 780273) :=
  (evalAt_e1 k).div (EvalAt.ofNat 3) (by norm_num) |>.eq_rat (by norm_num)

private lemma evalAt_pInv : EvalAt (pInv k) (-1948987998400 / 202941984843) :=
  (evalAt_e2 k).sub (((evalAt_e1 k).pow 2).div (EvalAt.ofNat 3) (by norm_num))
    |>.eq_rat (by norm_num)

private lemma pInv_ne_zero : pInv k ≠ 0 := (evalAt_pInv k).ne_zero (by norm_num)

private lemma evalAt_qInv : EvalAt (qInv k) (5420721447663104000 / 475050454018206417) :=
  (((evalAt_cInv k).pow 3).add ((evalAt_cInv k).mul (evalAt_pInv k))).sub (evalAt_e3 k)
    |>.eq_rat (by norm_num)

private lemma evalAt_tInv : EvalAt (tInv k) (-3387950904789440 / 2851392585891681) :=
  (evalAt_qInv k).div (evalAt_pInv k) (by norm_num) |>.eq_rat (by norm_num)

private lemma evalAt_Uinv : EvalAt (Uinv k) (7378840000 / 15835527487) :=
  (evalAt_Winv k).div (evalAt_pInv k) (by norm_num) |>.eq_rat (by norm_num)

private lemma evalAt_discDen :
    EvalAt (-4 * pInv k - 27 * tInv k ^ 2) (441022965939360000 / 1483810241370015001) :=
  ((EvalAt.ofNat 4).neg.mul (evalAt_pInv k)).sub
    ((EvalAt.ofNat 27).mul ((evalAt_tInv k).pow 2)) |>.eq_rat (by norm_num)

private lemma discDen_ne_zero : -4 * pInv k - 27 * tInv k ^ 2 ≠ 0 :=
  (evalAt_discDen k).ne_zero (by norm_num)

private lemma evalAt_Rinv : EvalAt (Rinv k) (1218117499 / 776991852) :=
  (evalAt_Uinv k).div (evalAt_discDen k) (by norm_num) |>.eq_rat (by norm_num)

private lemma pDen_ne_zero : 1 - 2 * cInv k + 2 * tInv k + 4 * Rinv k ^ 2 ≠ 0 := by
  have h : EvalAt (1 - 2 * cInv k + 2 * tInv k + 4 * Rinv k ^ 2)
      (174216739797361890299364595 / 14142258381550275111756348) :=
    (((EvalAt.one.sub ((EvalAt.ofNat 2).mul (evalAt_cInv k))).add
      ((EvalAt.ofNat 2).mul (evalAt_tInv k))).add
      ((EvalAt.ofNat 4).mul ((evalAt_Rinv k).pow 2))) |>.eq_rat (by norm_num)
  exact h.ne_zero (by norm_num)

/-! ### Action of `S₄` on `bᵢ`, `Yᵢ`, `vᵢ`, and invariance of `c, t, R` -/

private lemma torusAct_bCoord (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    torusAct k σ (bCoord k i) = ((Equiv.Perm.sign σ : ℤ) : TorusFuncField k) * bCoord k (σ i) := by
  unfold bCoord
  rw [map_div₀, map_sub, map_add, map_one, torusAct_coord]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h]; simp
  · rw [h]
    have ha : torusCoord k (σ i) ≠ 0 := torusCoord_ne_zero k (σ i)
    have ha1 : torusCoord k (σ i) + 1 ≠ 0 := a_add_one_ne_zero k (σ i)
    have ha1' : 1 + torusCoord k (σ i) ≠ 0 := by rwa [add_comm]
    simp only [Units.val_neg, Units.val_one, zpow_neg_one, Int.cast_neg, Int.cast_one, neg_mul,
      one_mul]
    field_simp [ha, ha1, ha1']
    ring

private lemma swap01_b :
    torusAct k (Equiv.swap 0 1) (bCoord k 0) = -bCoord k 1 ∧
    torusAct k (Equiv.swap 0 1) (bCoord k 1) = -bCoord k 0 ∧
    torusAct k (Equiv.swap 0 1) (bCoord k 2) = -bCoord k 2 ∧
    torusAct k (Equiv.swap 0 1) (bCoord k 3) = -bCoord k 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [torusAct_bCoord, Equiv.Perm.sign_swap (by decide)]
    simp [Equiv.swap_apply_def]

private lemma swap12_b :
    torusAct k (Equiv.swap 1 2) (bCoord k 0) = -bCoord k 0 ∧
    torusAct k (Equiv.swap 1 2) (bCoord k 1) = -bCoord k 2 ∧
    torusAct k (Equiv.swap 1 2) (bCoord k 2) = -bCoord k 1 ∧
    torusAct k (Equiv.swap 1 2) (bCoord k 3) = -bCoord k 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [torusAct_bCoord, Equiv.Perm.sign_swap (by decide)]
    simp [Equiv.swap_apply_def]

private lemma swap23_b :
    torusAct k (Equiv.swap 2 3) (bCoord k 0) = -bCoord k 0 ∧
    torusAct k (Equiv.swap 2 3) (bCoord k 1) = -bCoord k 1 ∧
    torusAct k (Equiv.swap 2 3) (bCoord k 2) = -bCoord k 3 ∧
    torusAct k (Equiv.swap 2 3) (bCoord k 3) = -bCoord k 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [torusAct_bCoord, Equiv.Perm.sign_swap (by decide)]
    simp [Equiv.swap_apply_def]

private lemma swap01_Y :
    torusAct k (Equiv.swap 0 1) (Y0 k) = -Y0 k ∧
    torusAct k (Equiv.swap 0 1) (Y1 k) = -Y1 k ∧
    torusAct k (Equiv.swap 0 1) (Y2 k) = Y3 k ∧
    torusAct k (Equiv.swap 0 1) (Y3 k) = Y2 k := by
  rcases swap01_b k with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Y0, Y1, Y2, Y3, map_div₀, map_add, map_sub, map_ofNat, h0, h1, h2, h3]
    ring

private lemma swap12_Y :
    torusAct k (Equiv.swap 1 2) (Y0 k) = -Y0 k ∧
    torusAct k (Equiv.swap 1 2) (Y1 k) = -Y2 k ∧
    torusAct k (Equiv.swap 1 2) (Y2 k) = -Y1 k ∧
    torusAct k (Equiv.swap 1 2) (Y3 k) = -Y3 k := by
  rcases swap12_b k with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Y0, Y1, Y2, Y3, map_div₀, map_add, map_sub, map_ofNat, h0, h1, h2, h3]
    ring

private lemma swap23_Y :
    torusAct k (Equiv.swap 2 3) (Y0 k) = -Y0 k ∧
    torusAct k (Equiv.swap 2 3) (Y1 k) = -Y1 k ∧
    torusAct k (Equiv.swap 2 3) (Y2 k) = -Y3 k ∧
    torusAct k (Equiv.swap 2 3) (Y3 k) = -Y2 k := by
  rcases swap23_b k with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Y0, Y1, Y2, Y3, map_div₀, map_add, map_sub, map_ofNat, h0, h1, h2, h3]
    ring

private lemma swap01_v :
    torusAct k (Equiv.swap 0 1) (v1 k) = v1 k ∧
    torusAct k (Equiv.swap 0 1) (v2 k) = v3 k ∧
    torusAct k (Equiv.swap 0 1) (v3 k) = v2 k := by
  rcases swap01_Y k with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [v1, v2, v3, map_div₀, map_mul, h0, h1, h2, h3]
    ring

private lemma swap12_v :
    torusAct k (Equiv.swap 1 2) (v1 k) = v2 k ∧
    torusAct k (Equiv.swap 1 2) (v2 k) = v1 k ∧
    torusAct k (Equiv.swap 1 2) (v3 k) = v3 k := by
  rcases swap12_Y k with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [v1, v2, v3, map_div₀, map_mul, h0, h1, h2, h3]
    ring

private lemma swap23_v :
    torusAct k (Equiv.swap 2 3) (v1 k) = v1 k ∧
    torusAct k (Equiv.swap 2 3) (v2 k) = v3 k ∧
    torusAct k (Equiv.swap 2 3) (v3 k) = v2 k := by
  rcases swap23_Y k with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [v1, v2, v3, map_div₀, map_mul, h0, h1, h2, h3]
    ring

private lemma perm_fin4_closure_adjacent :
    Subgroup.closure ({Equiv.swap (0 : Fin 4) 1, Equiv.swap 1 2, Equiv.swap 2 3} :
      Set (Equiv.Perm (Fin 4))) = ⊤ := by
  set H := Subgroup.closure ({Equiv.swap (0 : Fin 4) 1, Equiv.swap 1 2, Equiv.swap 2 3} :
    Set (Equiv.Perm (Fin 4)))
  have h01 : Equiv.swap (0 : Fin 4) 1 ∈ H := Subgroup.subset_closure (by simp)
  have h12 : Equiv.swap (1 : Fin 4) 2 ∈ H := Subgroup.subset_closure (by simp)
  have h23 : Equiv.swap (2 : Fin 4) 3 ∈ H := Subgroup.subset_closure (by simp)
  have h02 : Equiv.swap (0 : Fin 4) 2 ∈ H := by
    have : Equiv.swap (0 : Fin 4) 2 = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    rw [this]; exact H.mul_mem (H.mul_mem h01 h12) h01
  have h13 : Equiv.swap (1 : Fin 4) 3 ∈ H := by
    have : Equiv.swap (1 : Fin 4) 3 = Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 := by decide
    rw [this]; exact H.mul_mem (H.mul_mem h12 h23) h12
  have h03 : Equiv.swap (0 : Fin 4) 3 ∈ H := by
    have : Equiv.swap (0 : Fin 4) 3 = Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 0 2 := by decide
    rw [this]; exact H.mul_mem (H.mul_mem h02 h23) h02
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨i, j, hij, rfl⟩
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact h01 | exact h12 | exact h23 | exact h02 | exact h13 | exact h03 |
      (rw [Equiv.swap_comm]; first | exact h01 | exact h12 | exact h23 | exact h02 | exact h13 | exact h03)

omit [CharZero k] in
private lemma inv_of_adjacent_swaps {x : TorusFuncField k}
    (h01 : torusAct k (Equiv.swap 0 1) x = x)
    (h12 : torusAct k (Equiv.swap 1 2) x = x)
    (h23 : torusAct k (Equiv.swap 2 3) x = x) :
    ∀ σ : Equiv.Perm (Fin 4), torusAct k σ x = x := by
  let stab : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := { σ | torusAct k σ x = x }
      mul_mem' := fun {σ τ} hσ hτ => by
        show torusAct k (σ * τ) x = x
        rw [map_mul, AlgEquiv.mul_apply, hτ, hσ]
      one_mem' := by show torusAct k 1 x = x; simp
      inv_mem' := fun {σ} hσ => by
        show torusAct k σ⁻¹ x = x
        have h := congrArg (torusAct k σ⁻¹) hσ.symm
        simpa [← AlgEquiv.mul_apply, ← map_mul] using h }
  have htop : stab = ⊤ := by
    rw [eq_top_iff, ← perm_fin4_closure_adjacent, Subgroup.closure_le]
    rintro σ (rfl | rfl | rfl)
    · exact h01
    · exact h12
    · exact h23
  intro σ
  have : σ ∈ stab := htop ▸ Subgroup.mem_top σ
  exact this

private lemma e1_inv (σ : Equiv.Perm (Fin 4)) : torusAct k σ (e1 k) = e1 k := by
  apply inv_of_adjacent_swaps k
  · rcases swap01_v k with ⟨h1, h2, h3⟩; unfold e1; simp only [map_add, h1, h2, h3]; ring
  · rcases swap12_v k with ⟨h1, h2, h3⟩; unfold e1; simp only [map_add, h1, h2, h3]; ring
  · rcases swap23_v k with ⟨h1, h2, h3⟩; unfold e1; simp only [map_add, h1, h2, h3]; ring

private lemma e2_inv (σ : Equiv.Perm (Fin 4)) : torusAct k σ (e2 k) = e2 k := by
  apply inv_of_adjacent_swaps k
  · rcases swap01_v k with ⟨h1, h2, h3⟩; unfold e2; simp only [map_add, map_mul, h1, h2, h3]; ring
  · rcases swap12_v k with ⟨h1, h2, h3⟩; unfold e2; simp only [map_add, map_mul, h1, h2, h3]; ring
  · rcases swap23_v k with ⟨h1, h2, h3⟩; unfold e2; simp only [map_add, map_mul, h1, h2, h3]; ring

private lemma e3_inv (σ : Equiv.Perm (Fin 4)) : torusAct k σ (e3 k) = e3 k := by
  apply inv_of_adjacent_swaps k
  · rcases swap01_v k with ⟨h1, h2, h3⟩; unfold e3; simp only [map_mul, h1, h2, h3]; ring
  · rcases swap12_v k with ⟨h1, h2, h3⟩; unfold e3; simp only [map_mul, h1, h2, h3]; ring
  · rcases swap23_v k with ⟨h1, h2, h3⟩; unfold e3; simp only [map_mul, h1, h2, h3]; ring

private lemma Winv_inv (σ : Equiv.Perm (Fin 4)) : torusAct k σ (Winv k) = Winv k := by
  apply inv_of_adjacent_swaps k
  · rcases swap01_v k with ⟨h1, h2, h3⟩; rcases swap01_Y k with ⟨h0, _, _, _⟩
    unfold Winv; simp only [map_div₀, map_mul, map_sub, h0, h1, h2, h3]; ring
  · rcases swap12_v k with ⟨h1, h2, h3⟩; rcases swap12_Y k with ⟨h0, _, _, _⟩
    unfold Winv; simp only [map_div₀, map_mul, map_sub, h0, h1, h2, h3]; ring
  · rcases swap23_v k with ⟨h1, h2, h3⟩; rcases swap23_Y k with ⟨h0, _, _, _⟩
    unfold Winv; simp only [map_div₀, map_mul, map_sub, h0, h1, h2, h3]; ring

private lemma cInv_inv (σ : Equiv.Perm (Fin 4)) : torusAct k σ (cInv k) = cInv k := by
  unfold cInv; simp [e1_inv, map_ofNat]

private lemma pInv_inv (σ : Equiv.Perm (Fin 4)) : torusAct k σ (pInv k) = pInv k := by
  unfold pInv; simp [e1_inv, e2_inv, map_ofNat]

private lemma qInv_inv (σ : Equiv.Perm (Fin 4)) : torusAct k σ (qInv k) = qInv k := by
  unfold qInv; simp [cInv_inv, pInv_inv, e3_inv]

private lemma tInv_inv (σ : Equiv.Perm (Fin 4)) : torusAct k σ (tInv k) = tInv k := by
  unfold tInv; simp [qInv_inv, pInv_inv]

private lemma Uinv_inv (σ : Equiv.Perm (Fin 4)) : torusAct k σ (Uinv k) = Uinv k := by
  unfold Uinv; simp [Winv_inv, pInv_inv]

private lemma Rinv_inv (σ : Equiv.Perm (Fin 4)) : torusAct k σ (Rinv k) = Rinv k := by
  unfold Rinv; simp [Uinv_inv, pInv_inv, tInv_inv, map_ofNat]

/-! ### Exact algebraic identities -/

private lemma a_eq_cayley_inv (i : Fin 4) :
    torusCoord k i = (1 + bCoord k i) / (1 - bCoord k i) := by
  unfold bCoord
  have ha1 : torusCoord k i + 1 ≠ 0 := a_add_one_ne_zero k i
  have hb1 : 1 - (torusCoord k i - 1) / (torusCoord k i + 1) ≠ 0 := one_sub_b_ne_zero k i
  field_simp [ha1, hb1]
  ring

private lemma b_from_Y :
    bCoord k 0 = Y0 k + Y1 k + Y2 k + Y3 k ∧
    bCoord k 1 = Y0 k + Y1 k - Y2 k - Y3 k ∧
    bCoord k 2 = Y0 k - Y1 k + Y2 k - Y3 k ∧
    bCoord k 3 = Y0 k - Y1 k - Y2 k + Y3 k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold Y0 Y1 Y2 Y3; field_simp; ring)

private lemma walsh_torus_eq :
    2 * Y1 k * Y2 k * Y3 k = Y0 k * (Y1 k ^ 2 + Y2 k ^ 2 + Y3 k ^ 2 - Y0 k ^ 2 - 1) := by
  have hprod := torusCoord_prod k
  rw [a_eq_cayley_inv k 0, a_eq_cayley_inv k 1, a_eq_cayley_inv k 2, a_eq_cayley_inv k 3] at hprod
  have h0 := one_sub_b_ne_zero k 0
  have h1 := one_sub_b_ne_zero k 1
  have h2 := one_sub_b_ne_zero k 2
  have h3 := one_sub_b_ne_zero k 3
  field_simp [h0, h1, h2, h3] at hprod
  rcases b_from_Y k with ⟨hb0, hb1, hb2, hb3⟩
  rw [hb0, hb1, hb2, hb3] at hprod
  have h8 : (8 : TorusFuncField k) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h8
  linear_combination hprod

private lemma Y1_sq : Y1 k ^ 2 = Y0 k ^ 2 * v2 k * v3 k := by
  unfold v2 v3
  have h0 := Y0_ne_zero k; have h2 := Y2_ne_zero k; have h3 := Y3_ne_zero k
  field_simp [h0, h2, h3]

private lemma Y2_sq : Y2 k ^ 2 = Y0 k ^ 2 * v1 k * v3 k := by
  unfold v1 v3
  have h0 := Y0_ne_zero k; have h1 := Y1_ne_zero k; have h3 := Y3_ne_zero k
  field_simp [h0, h1, h3]

private lemma Y3_sq : Y3 k ^ 2 = Y0 k ^ 2 * v1 k * v2 k := by
  unfold v1 v2
  have h0 := Y0_ne_zero k; have h1 := Y1_ne_zero k; have h2 := Y2_ne_zero k
  field_simp [h0, h1, h2]

private lemma Y123_prod : Y1 k * Y2 k * Y3 k = Y0 k ^ 3 * v1 k * v2 k * v3 k := by
  unfold v1 v2 v3
  have h0 := Y0_ne_zero k; have h1 := Y1_ne_zero k; have h2 := Y2_ne_zero k; have h3 := Y3_ne_zero k
  field_simp [h0, h1, h2, h3]

private lemma Y0_sq_eq : Y0 k ^ 2 * (e2 k - 2 * e3 k - 1) = 1 := by
  have h := walsh_torus_eq k
  rw [Y1_sq, Y2_sq, Y3_sq] at h
  have h123 : 2 * Y1 k * Y2 k * Y3 k = 2 * (Y0 k ^ 3 * v1 k * v2 k * v3 k) := by
    linear_combination 2 * Y123_prod k
  rw [h123] at h
  have h0 : Y0 k ≠ 0 := Y0_ne_zero k
  unfold e2 e3
  apply mul_left_cancel₀ h0
  linear_combination -h

private lemma disc_eq :
    ((v1 k - v2 k) * (v1 k - v3 k) * (v2 k - v3 k)) ^ 2 = -4 * pInv k ^ 3 - 27 * qInv k ^ 2 := by
  unfold qInv pInv cInv e1 e2 e3
  field_simp
  ring

private lemma Winv_sq :
    Winv k ^ 2 = (e2 k - 2 * e3 k - 1) * (-4 * pInv k ^ 3 - 27 * qInv k ^ 2) := by
  unfold Winv
  have h0 : Y0 k ≠ 0 := Y0_ne_zero k
  rw [div_pow, disc_eq]
  have hy := Y0_sq_eq k
  field_simp [h0]
  linear_combination (-4 * pInv k ^ 3 - 27 * qInv k ^ 2) * hy.symm

private lemma Uinv_rational : Uinv k = Rinv k * (-4 * pInv k - 27 * tInv k ^ 2) := by
  unfold Rinv
  exact (div_mul_cancel₀ (Uinv k) (discDen_ne_zero k)).symm

private lemma qInv_rational : qInv k = tInv k * pInv k := by
  unfold tInv
  exact (div_mul_cancel₀ (qInv k) (pInv_ne_zero k)).symm

private lemma Winv_rational : Winv k = pInv k * Uinv k := by
  unfold Uinv
  exact (mul_div_cancel₀ (Winv k) (pInv_ne_zero k)).symm

private lemma pInv_rational :
    pInv k =
      ((2 * cInv k + 1) * (cInv k - 1) ^ 2 - 27 * tInv k ^ 2 * Rinv k ^ 2) /
        (1 - 2 * cInv k + 2 * tInv k + 4 * Rinv k ^ 2) := by
  have hp : pInv k ≠ 0 := pInv_ne_zero k
  have hd : -4 * pInv k - 27 * tInv k ^ 2 ≠ 0 := discDen_ne_zero k
  have hden : 1 - 2 * cInv k + 2 * tInv k + 4 * Rinv k ^ 2 ≠ 0 := pDen_ne_zero k
  have hW := Winv_sq k
  have he23 : e2 k - 2 * e3 k - 1 =
      -(2 * cInv k + 1) * (cInv k - 1) ^ 2 + pInv k * (1 - 2 * cInv k) + 2 * qInv k := by
    unfold qInv pInv cInv
    field_simp
    ring
  rw [he23] at hW
  rw [Winv_rational, Uinv_rational, qInv_rational] at hW
  have hfact : pInv k ^ 2 * (-4 * pInv k - 27 * tInv k ^ 2) *
      (Rinv k ^ 2 * (-4 * pInv k - 27 * tInv k ^ 2) -
        (-(2 * cInv k + 1) * (cInv k - 1) ^ 2 + pInv k * (1 - 2 * cInv k) +
          2 * (tInv k * pInv k))) = 0 := by
    linear_combination hW
  have hzero : Rinv k ^ 2 * (-4 * pInv k - 27 * tInv k ^ 2) -
      (-(2 * cInv k + 1) * (cInv k - 1) ^ 2 + pInv k * (1 - 2 * cInv k) +
        2 * (tInv k * pInv k)) = 0 :=
    (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero (pow_ne_zero 2 hp) hd)
  rw [eq_div_iff hden]
  linear_combination -hzero

private lemma e1_rational : e1 k = 3 * cInv k := by unfold cInv; field_simp
private lemma e2_rational : e2 k = 3 * cInv k ^ 2 + pInv k := by unfold pInv cInv; field_simp; ring
omit [CharZero k] in
private lemma e3_rational : e3 k = cInv k ^ 3 + cInv k * pInv k - qInv k := by unfold qInv; ring

end Birational

section FieldTheory

universe u
variable (k : Type u) [Field k] [CharZero k]

private noncomputable def genVec : Fin 3 → TorusFuncField k := ![cInv k, tInv k, Rinv k]

private noncomputable def FBase : IntermediateField k (TorusFuncField k) :=
  IntermediateField.adjoin k (Set.range (genVec k))

omit [CharZero k] in
private lemma cInv_mem_FBase : cInv k ∈ FBase k :=
  IntermediateField.subset_adjoin k _ ⟨0, rfl⟩

omit [CharZero k] in
private lemma tInv_mem_FBase : tInv k ∈ FBase k :=
  IntermediateField.subset_adjoin k _ ⟨1, rfl⟩

omit [CharZero k] in
private lemma Rinv_mem_FBase : Rinv k ∈ FBase k :=
  IntermediateField.subset_adjoin k _ ⟨2, rfl⟩

private lemma pInv_mem_FBase : pInv k ∈ FBase k := by
  rw [pInv_rational]
  have hc := cInv_mem_FBase k
  have ht := tInv_mem_FBase k
  have hR := Rinv_mem_FBase k
  refine div_mem (sub_mem (mul_mem (add_mem (mul_mem (ofNat_mem _ 2) hc) (one_mem _))
      (pow_mem (sub_mem hc (one_mem _)) 2))
    (mul_mem (mul_mem (ofNat_mem _ 27) (pow_mem ht 2)) (pow_mem hR 2))) ?_
  exact add_mem (add_mem (sub_mem (one_mem _) (mul_mem (ofNat_mem _ 2) hc))
    (mul_mem (ofNat_mem _ 2) ht)) (mul_mem (ofNat_mem _ 4) (pow_mem hR 2))

private lemma qInv_mem_FBase : qInv k ∈ FBase k := by
  rw [qInv_rational]; exact mul_mem (tInv_mem_FBase k) (pInv_mem_FBase k)

private lemma Uinv_mem_FBase : Uinv k ∈ FBase k := by
  rw [Uinv_rational]
  exact mul_mem (Rinv_mem_FBase k)
    (sub_mem (mul_mem (neg_mem (ofNat_mem _ 4)) (pInv_mem_FBase k))
      (mul_mem (ofNat_mem _ 27) (pow_mem (tInv_mem_FBase k) 2)))

private lemma Winv_mem_FBase : Winv k ∈ FBase k := by
  rw [Winv_rational]; exact mul_mem (pInv_mem_FBase k) (Uinv_mem_FBase k)

private lemma e1_mem_FBase : e1 k ∈ FBase k := by
  rw [e1_rational]; exact mul_mem (ofNat_mem _ 3) (cInv_mem_FBase k)

private lemma e2_mem_FBase : e2 k ∈ FBase k := by
  rw [e2_rational]
  exact add_mem (mul_mem (ofNat_mem _ 3) (pow_mem (cInv_mem_FBase k) 2)) (pInv_mem_FBase k)

private lemma e3_mem_FBase : e3 k ∈ FBase k := by
  rw [e3_rational]
  exact sub_mem (add_mem (pow_mem (cInv_mem_FBase k) 3)
    (mul_mem (cInv_mem_FBase k) (pInv_mem_FBase k))) (qInv_mem_FBase k)

private lemma finrank_adjoin_simple_le_of_root {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x : E) (P : Polynomial K) (hP_ne : P ≠ 0) (hP_root : Polynomial.aeval x P = 0) :
    FiniteDimensional K (IntermediateField.adjoin K ({x} : Set E)) ∧
    Module.finrank K (IntermediateField.adjoin K ({x} : Set E)) ≤ P.natDegree := by
  have hint : IsIntegral K x := IsAlgebraic.isIntegral ⟨P, hP_ne, hP_root⟩
  refine ⟨IntermediateField.adjoin.finiteDimensional hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K x hP_root) hP_ne

private lemma cubic_root_finrank {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x a1 a2 a3 : E) (ha1 : a1 ∈ (⊥ : IntermediateField K E))
    (ha2 : a2 ∈ (⊥ : IntermediateField K E)) (ha3 : a3 ∈ (⊥ : IntermediateField K E))
    (hroot : x ^ 3 - a1 * x ^ 2 + a2 * x - a3 = 0) :
    FiniteDimensional K (IntermediateField.adjoin K ({x} : Set E)) ∧
    Module.finrank K (IntermediateField.adjoin K ({x} : Set E)) ≤ 3 := by
  rcases IntermediateField.mem_bot.mp ha1 with ⟨c1, rfl⟩
  rcases IntermediateField.mem_bot.mp ha2 with ⟨c2, rfl⟩
  rcases IntermediateField.mem_bot.mp ha3 with ⟨c3, rfl⟩
  let P : Polynomial K :=
    Polynomial.X ^ 3 - Polynomial.C c1 * Polynomial.X ^ 2 +
    Polynomial.C c2 * Polynomial.X - Polynomial.C c3
  have hP_monic : P.Monic := by
    have heq : P = Polynomial.X ^ 3 -
        (Polynomial.C c1 * Polynomial.X ^ 2 -
          Polynomial.C c2 * Polynomial.X + Polynomial.C c3) := by dsimp only [P]; ring
    have hdeg : (Polynomial.C c1 * Polynomial.X ^ 2 -
        Polynomial.C c2 * Polynomial.X + Polynomial.C c3).degree <
        (Polynomial.X ^ 3 : Polynomial K).degree := by
      compute_degree!
    rw [heq]
    exact (Polynomial.monic_X_pow 3).sub_of_left hdeg
  have hP_root : Polynomial.aeval x P = 0 := by
    simp only [P, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact hroot
  have hP_deg : P.natDegree ≤ 3 := by dsimp only [P]; compute_degree!
  obtain ⟨hfd, hfr⟩ := finrank_adjoin_simple_le_of_root x P hP_monic.ne_zero hP_root
  exact ⟨hfd, hfr.trans hP_deg⟩

private lemma quad_root_finrank {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x b1 b2 : E) (hb1 : b1 ∈ (⊥ : IntermediateField K E))
    (hb2 : b2 ∈ (⊥ : IntermediateField K E))
    (hroot : x ^ 2 + b1 * x + b2 = 0) :
    FiniteDimensional K (IntermediateField.adjoin K ({x} : Set E)) ∧
    Module.finrank K (IntermediateField.adjoin K ({x} : Set E)) ≤ 2 := by
  rcases IntermediateField.mem_bot.mp hb1 with ⟨c1, rfl⟩
  rcases IntermediateField.mem_bot.mp hb2 with ⟨c2, rfl⟩
  let P : Polynomial K := Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2
  have hP_monic : P.Monic := by
    have heq : P = Polynomial.X ^ 2 + (Polynomial.C c1 * Polynomial.X + Polynomial.C c2) := by
      dsimp only [P]; ring
    have hdeg : (Polynomial.C c1 * Polynomial.X + Polynomial.C c2).degree <
        (Polynomial.X ^ 2 : Polynomial K).degree := by
      compute_degree!
    rw [heq]
    exact (Polynomial.monic_X_pow 2).add_of_left hdeg
  have hP_root : Polynomial.aeval x P = 0 := by
    simp only [P, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact hroot
  have hP_deg : P.natDegree ≤ 2 := by dsimp only [P]; compute_degree!
  obtain ⟨hfd, hfr⟩ := finrank_adjoin_simple_le_of_root x P hP_monic.ne_zero hP_root
  exact ⟨hfd, hfr.trans hP_deg⟩

private noncomputable def F1 : IntermediateField (FBase k) (TorusFuncField k) :=
  IntermediateField.adjoin (FBase k) {v1 k}

private noncomputable def F2 : IntermediateField (F1 k) (TorusFuncField k) :=
  IntermediateField.adjoin (F1 k) {v2 k}

private noncomputable def F3 : IntermediateField (F2 k) (TorusFuncField k) :=
  IntermediateField.adjoin (F2 k) {Y1 k}

private noncomputable def F4 : IntermediateField (F3 k) (TorusFuncField k) :=
  IntermediateField.adjoin (F3 k) {Y2 k}

private lemma F1_finrank :
    FiniteDimensional (FBase k) (F1 k) ∧ Module.finrank (FBase k) (F1 k) ≤ 3 :=
  cubic_root_finrank (K := FBase k) (E := TorusFuncField k) (v1 k) (e1 k) (e2 k) (e3 k)
    (IntermediateField.mem_bot.mpr ⟨⟨e1 k, e1_mem_FBase k⟩, rfl⟩)
    (IntermediateField.mem_bot.mpr ⟨⟨e2 k, e2_mem_FBase k⟩, rfl⟩)
    (IntermediateField.mem_bot.mpr ⟨⟨e3 k, e3_mem_FBase k⟩, rfl⟩)
    (by unfold e1 e2 e3; ring)

omit [CharZero k] in
private lemma hv1_F1 : v1 k ∈ F1 k := IntermediateField.mem_adjoin_simple_self (FBase k) (v1 k)
private lemma he1_F1 : e1 k ∈ F1 k := (F1 k).algebraMap_mem ⟨e1 k, e1_mem_FBase k⟩
private lemma he2_F1 : e2 k ∈ F1 k := (F1 k).algebraMap_mem ⟨e2 k, e2_mem_FBase k⟩
private lemma hW_F1 : Winv k ∈ F1 k := (F1 k).algebraMap_mem ⟨Winv k, Winv_mem_FBase k⟩

private lemma F2_finrank :
    FiniteDimensional (F1 k) (F2 k) ∧ Module.finrank (F1 k) (F2 k) ≤ 2 :=
  quad_root_finrank (K := F1 k) (E := TorusFuncField k) (v2 k)
    (v1 k - e1 k) (v1 k ^ 2 - e1 k * v1 k + e2 k)
    (IntermediateField.mem_bot.mpr ⟨⟨v1 k - e1 k, sub_mem (hv1_F1 k) (he1_F1 k)⟩, rfl⟩)
    (IntermediateField.mem_bot.mpr ⟨⟨v1 k ^ 2 - e1 k * v1 k + e2 k,
      add_mem (sub_mem (pow_mem (hv1_F1 k) 2) (mul_mem (he1_F1 k) (hv1_F1 k))) (he2_F1 k)⟩, rfl⟩)
    (by unfold e1 e2; ring)

omit [CharZero k] in
private lemma hv1_F2 : v1 k ∈ F2 k := (F2 k).algebraMap_mem ⟨v1 k, hv1_F1 k⟩
omit [CharZero k] in
private lemma hv2_F2 : v2 k ∈ F2 k := IntermediateField.mem_adjoin_simple_self (F1 k) (v2 k)
private lemma he1_F2 : e1 k ∈ F2 k := (F2 k).algebraMap_mem ⟨e1 k, he1_F1 k⟩
private lemma hW_F2 : Winv k ∈ F2 k := (F2 k).algebraMap_mem ⟨Winv k, hW_F1 k⟩

private lemma hv3_F2 : v3 k ∈ F2 k := by
  have : v3 k = e1 k - v1 k - v2 k := by unfold e1; ring
  rw [this]; exact sub_mem (sub_mem (he1_F2 k) (hv1_F2 k)) (hv2_F2 k)

private lemma hY0_F2 : Y0 k ∈ F2 k := by
  have : Y0 k = (v1 k - v2 k) * (v1 k - v3 k) * (v2 k - v3 k) / Winv k := by
    rw [eq_div_iff (Winv_ne_zero k)]
    unfold Winv
    rw [mul_div_cancel₀ _ (Y0_ne_zero k)]
  rw [this]
  exact div_mem (mul_mem (mul_mem (sub_mem (hv1_F2 k) (hv2_F2 k)) (sub_mem (hv1_F2 k) (hv3_F2 k)))
    (sub_mem (hv2_F2 k) (hv3_F2 k))) (hW_F2 k)

private lemma F3_finrank :
    FiniteDimensional (F2 k) (F3 k) ∧ Module.finrank (F2 k) (F3 k) ≤ 2 :=
  quad_root_finrank (K := F2 k) (E := TorusFuncField k) (Y1 k)
    0 (-(Y0 k ^ 2 * v2 k * v3 k))
    (IntermediateField.mem_bot.mpr ⟨0, map_zero _⟩)
    (IntermediateField.mem_bot.mpr ⟨⟨-(Y0 k ^ 2 * v2 k * v3 k),
      neg_mem (mul_mem (mul_mem (pow_mem (hY0_F2 k) 2) (hv2_F2 k)) (hv3_F2 k))⟩, rfl⟩)
    (by rw [zero_mul, add_zero, Y1_sq]; ring)

omit [CharZero k] in
private lemma hv1_F3 : v1 k ∈ F3 k := (F3 k).algebraMap_mem ⟨v1 k, hv1_F2 k⟩
omit [CharZero k] in
private lemma hv2_F3 : v2 k ∈ F3 k := (F3 k).algebraMap_mem ⟨v2 k, hv2_F2 k⟩
private lemma hv3_F3 : v3 k ∈ F3 k := (F3 k).algebraMap_mem ⟨v3 k, hv3_F2 k⟩
private lemma hY0_F3 : Y0 k ∈ F3 k := (F3 k).algebraMap_mem ⟨Y0 k, hY0_F2 k⟩
omit [CharZero k] in
private lemma hY1_F3 : Y1 k ∈ F3 k := IntermediateField.mem_adjoin_simple_self (F2 k) (Y1 k)

private lemma F4_finrank :
    FiniteDimensional (F3 k) (F4 k) ∧ Module.finrank (F3 k) (F4 k) ≤ 2 :=
  quad_root_finrank (K := F3 k) (E := TorusFuncField k) (Y2 k)
    0 (-(Y0 k ^ 2 * v1 k * v3 k))
    (IntermediateField.mem_bot.mpr ⟨0, map_zero _⟩)
    (IntermediateField.mem_bot.mpr ⟨⟨-(Y0 k ^ 2 * v1 k * v3 k),
      neg_mem (mul_mem (mul_mem (pow_mem (hY0_F3 k) 2) (hv1_F3 k)) (hv3_F3 k))⟩, rfl⟩)
    (by rw [zero_mul, add_zero, Y2_sq]; ring)

private lemma F4_eq_top : F4 k = ⊤ := by
  have hv1_F4 : v1 k ∈ F4 k := (F4 k).algebraMap_mem ⟨v1 k, hv1_F3 k⟩
  have hv2_F4 : v2 k ∈ F4 k := (F4 k).algebraMap_mem ⟨v2 k, hv2_F3 k⟩
  have hv3_F4 : v3 k ∈ F4 k := (F4 k).algebraMap_mem ⟨v3 k, hv3_F3 k⟩
  have hY0_F4 : Y0 k ∈ F4 k := (F4 k).algebraMap_mem ⟨Y0 k, hY0_F3 k⟩
  have hY1_F4 : Y1 k ∈ F4 k := (F4 k).algebraMap_mem ⟨Y1 k, hY1_F3 k⟩
  have hY2_F4 : Y2 k ∈ F4 k := IntermediateField.mem_adjoin_simple_self (F3 k) (Y2 k)
  have hY3_F4 : Y3 k ∈ F4 k := by
    have : Y3 k = Y0 k ^ 3 * v1 k * v2 k * v3 k / (Y1 k * Y2 k) := by
      have h12 : Y1 k * Y2 k ≠ 0 := mul_ne_zero (Y1_ne_zero k) (Y2_ne_zero k)
      rw [eq_div_iff h12]
      linear_combination Y123_prod k
    rw [this]
    exact div_mem (mul_mem (mul_mem (mul_mem (pow_mem hY0_F4 3) hv1_F4) hv2_F4) hv3_F4)
      (mul_mem hY1_F4 hY2_F4)
  have hb_F4 : ∀ i : Fin 4, bCoord k i ∈ F4 k := by
    rcases b_from_Y k with ⟨hb0, hb1, hb2, hb3⟩
    intro i
    match i with
    | 0 => rw [hb0]; exact add_mem (add_mem (add_mem hY0_F4 hY1_F4) hY2_F4) hY3_F4
    | 1 => rw [hb1]; exact sub_mem (sub_mem (add_mem hY0_F4 hY1_F4) hY2_F4) hY3_F4
    | 2 => rw [hb2]; exact sub_mem (add_mem (sub_mem hY0_F4 hY1_F4) hY2_F4) hY3_F4
    | 3 => rw [hb3]; exact add_mem (sub_mem (sub_mem hY0_F4 hY1_F4) hY2_F4) hY3_F4
  have ha_F4 : ∀ j : Fin 3, torusCoord k j.castSucc ∈ F4 k := by
    intro j
    rw [a_eq_cayley_inv]
    exact div_mem (add_mem (one_mem _) (hb_F4 j.castSucc)) (sub_mem (one_mem _) (hb_F4 j.castSucc))
  have hpoly_F4 : ∀ r : R k, algebraMap (R k) (TorusFuncField k) r ∈ F4 k := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap k (TorusFuncField k) c ∈ FBase k := (FBase k).algebraMap_mem c
      have hc1 : algebraMap k (TorusFuncField k) c ∈ F1 k := (F1 k).algebraMap_mem ⟨_, hc⟩
      have hc2 : algebraMap k (TorusFuncField k) c ∈ F2 k := (F2 k).algebraMap_mem ⟨_, hc1⟩
      have hc3 : algebraMap k (TorusFuncField k) c ∈ F3 k := (F3 k).algebraMap_mem ⟨_, hc2⟩
      exact (F4 k).algebraMap_mem ⟨_, hc3⟩
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, ← torusCoord_castSucc]
      exact mul_mem hp (ha_F4 j)
  rw [eq_top_iff]
  intro x _
  obtain ⟨num, den, _, rfl⟩ := IsFractionRing.div_surjective (A := R k) x
  exact div_mem (hpoly_F4 num) (hpoly_F4 den)

private lemma FBase_finite_and_finrank_le :
    FiniteDimensional (FBase k) (TorusFuncField k) ∧
    Module.finrank (FBase k) (TorusFuncField k) ≤ 24 := by
  have h1 := F1_finrank k
  have h2 := F2_finrank k
  have h3 := F3_finrank k
  have h4 := F4_finrank k
  have : FiniteDimensional (FBase k) (F1 k) := h1.1
  have : FiniteDimensional (F1 k) (F2 k) := h2.1
  have : FiniteDimensional (F2 k) (F3 k) := h3.1
  have : FiniteDimensional (F3 k) (F4 k) := h4.1
  have eTop : F4 k ≃ₗ[F3 k] TorusFuncField k :=
    ((IntermediateField.equivOfEq (F4_eq_top k)).trans IntermediateField.topEquiv).toLinearEquiv
  have : FiniteDimensional (F3 k) (TorusFuncField k) := Module.Finite.equiv eTop
  have hfr3 : Module.finrank (F3 k) (TorusFuncField k) ≤ 2 := eTop.finrank_eq ▸ h4.2
  have : FiniteDimensional (F2 k) (TorusFuncField k) := Module.Finite.trans (F3 k) (TorusFuncField k)
  have hfr2 : Module.finrank (F2 k) (TorusFuncField k) ≤ 4 := by
    rw [← Module.finrank_mul_finrank (F2 k) (F3 k) (TorusFuncField k)]
    have := h3.2; nlinarith
  have : FiniteDimensional (F1 k) (TorusFuncField k) := Module.Finite.trans (F2 k) (TorusFuncField k)
  have hfr1 : Module.finrank (F1 k) (TorusFuncField k) ≤ 8 := by
    rw [← Module.finrank_mul_finrank (F1 k) (F2 k) (TorusFuncField k)]
    have := h2.2; nlinarith
  have hfd0 : FiniteDimensional (FBase k) (TorusFuncField k) :=
    Module.Finite.trans (F1 k) (TorusFuncField k)
  have hfr0 : Module.finrank (FBase k) (TorusFuncField k) ≤ 24 := by
    rw [← Module.finrank_mul_finrank (FBase k) (F1 k) (TorusFuncField k)]
    have := h1.2; nlinarith
  exact ⟨hfd0, hfr0⟩

private lemma aVal_injective : ∀ a b : Fin 4, a ≠ b → aVal a ≠ aVal b := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num [aVal]

private lemma aVal_inv_ne : ∀ a b : Fin 4, (aVal a)⁻¹ ≠ aVal b := by
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [aVal]

private lemma aVal_ne_zero : ∀ a : Fin 4, aVal a ≠ 0 := by
  intro a
  fin_cases a <;> norm_num [aVal]

private lemma torusAct_faithful :
    ∀ σ : Equiv.Perm (Fin 4), (∀ x : TorusFuncField k, torusAct k σ x = x) → σ = 1 := by
  intro σ hσ
  apply Equiv.ext
  intro i
  have hi := hσ (torusCoord k i)
  rw [torusAct_coord] at hi
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, Units.val_one, zpow_one] at hi
    by_contra hne
    have h1 := evalAt_torusCoord (k := k) (σ i)
    have h2 := evalAt_torusCoord (k := k) i
    exact h1.ne_of_ne h2 (aVal_injective (σ i) i hne) hi
  · rw [hs, Units.val_neg, Units.val_one, zpow_neg_one] at hi
    have h1 := (evalAt_torusCoord (k := k) (σ i)).inv (aVal_ne_zero (σ i))
    have h2 := evalAt_torusCoord (k := k) i
    exact False.elim (h1.ne_of_ne h2 (aVal_inv_ne (σ i) i) hi)

private lemma FBase_eq_fixedSubfield :
    (FBase k).toSubalgebra = FixedSubfield k (torusAct k) := by
  let actRing : Equiv.Perm (Fin 4) →* (TorusFuncField k ≃+* TorusFuncField k) :=
    { toFun := fun σ => (torusAct k σ).toRingEquiv
      map_one' := by ext x; simp
      map_mul' := fun σ τ => by ext x; simp }
  let : MulSemiringAction (Equiv.Perm (Fin 4)) (TorusFuncField k) :=
    MulSemiringAction.compHom (TorusFuncField k) actRing
  have : FaithfulSMul (Equiv.Perm (Fin 4)) (TorusFuncField k) := by
    refine ⟨fun {σ τ} h => ?_⟩
    have h1 : σ⁻¹ * τ = 1 := torusAct_faithful k (σ⁻¹ * τ) (fun x => by
      rw [map_mul, AlgEquiv.mul_apply]
      have hx : torusAct k τ x = torusAct k σ x := (h x).symm
      rw [hx, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply])
    exact inv_mul_eq_one.mp h1
  have hcard : Module.finrank (FixedPoints.subfield (Equiv.Perm (Fin 4)) (TorusFuncField k))
      (TorusFuncField k) = 24 := by
    rw [FixedPoints.finrank_eq_card (Equiv.Perm (Fin 4)) (TorusFuncField k),
      Fintype.card_perm, Fintype.card_fin]
    rfl
  let FixedIF : IntermediateField k (TorusFuncField k) :=
    { toSubalgebra := FixedSubfield k (torusAct k)
      inv_mem' := fun {x} hx σ => by rw [map_inv₀, hx σ] }
  have hle : FBase k ≤ FixedIF := by
    rw [FBase, IntermediateField.adjoin_le_iff]
    rintro x ⟨i, rfl⟩ σ
    fin_cases i
    · exact cInv_inv k σ
    · exact tInv_inv k σ
    · exact Rinv_inv k σ
  have hfr_fixed : Module.finrank FixedIF (TorusFuncField k) = 24 := by
    let e : FixedIF ≃+* FixedPoints.subfield (Equiv.Perm (Fin 4)) (TorusFuncField k) :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun y => ⟨y.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    have hlin : Module.finrank FixedIF (TorusFuncField k) =
        Module.finrank (FixedPoints.subfield (Equiv.Perm (Fin 4)) (TorusFuncField k))
          (TorusFuncField k) := by
      let : Algebra FixedIF (FixedPoints.subfield (Equiv.Perm (Fin 4)) (TorusFuncField k)) :=
        e.toRingHom.toAlgebra
      have : IsScalarTower FixedIF
          (FixedPoints.subfield (Equiv.Perm (Fin 4)) (TorusFuncField k)) (TorusFuncField k) :=
        ⟨fun x y z => show (x.1 * y.1) * z = x.1 * (y.1 * z) from mul_assoc _ _ _⟩
      have h1 : Module.finrank FixedIF
          (FixedPoints.subfield (Equiv.Perm (Fin 4)) (TorusFuncField k)) = 1 :=
        (LinearEquiv.ofBijective (Algebra.linearMap FixedIF _)
          ⟨e.injective, e.surjective⟩).finrank_eq.symm.trans (Module.finrank_self FixedIF)
      have hmul := Module.finrank_mul_finrank FixedIF
        (FixedPoints.subfield (Equiv.Perm (Fin 4)) (TorusFuncField k)) (TorusFuncField k)
      rw [h1, one_mul] at hmul
      exact hmul.symm
    exact hlin.trans hcard
  obtain ⟨hfd, hfr_le⟩ := FBase_finite_and_finrank_le k
  have : FiniteDimensional (FBase k) (TorusFuncField k) := hfd
  let : Algebra (FBase k) FixedIF :=
    (Subalgebra.inclusion (show (FBase k).toSubalgebra ≤ FixedIF.toSubalgebra from hle)).toRingHom.toAlgebra
  have : IsScalarTower (FBase k) FixedIF (TorusFuncField k) :=
    ⟨fun x y z => show (x.1 * y.1) * z = x.1 * (y.1 * z) from mul_assoc _ _ _⟩
  have : FiniteDimensional (FBase k) FixedIF :=
    Module.Finite.of_injective
      (IsScalarTower.toAlgHom (FBase k) FixedIF (TorusFuncField k)).toLinearMap
      (algebraMap FixedIF (TorusFuncField k)).injective
  have hmul : Module.finrank (FBase k) FixedIF * Module.finrank FixedIF (TorusFuncField k) =
      Module.finrank (FBase k) (TorusFuncField k) :=
    Module.finrank_mul_finrank (FBase k) FixedIF (TorusFuncField k)
  rw [hfr_fixed] at hmul
  have hpos : 0 < Module.finrank (FBase k) FixedIF := Module.finrank_pos
  have h1 : Module.finrank (FBase k) FixedIF = 1 := by omega
  have heq : FBase k = FixedIF := by
    apply le_antisymm hle
    intro x hx
    have hspan : Submodule.span (FBase k) {(1 : FixedIF)} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton (one_ne_zero : (1 : FixedIF) ≠ 0), h1]
    have hmem : (⟨x, hx⟩ : FixedIF) ∈ Submodule.span (FBase k) {(1 : FixedIF)} :=
      hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨a, ha⟩
    have hval : (a : TorusFuncField k) = x := by
      have := congrArg Subtype.val ha
      change a.1 * 1 = x at this
      simpa using this
    exact hval ▸ a.2
  exact congrArg IntermediateField.toSubalgebra heq

private lemma genVec_algebraicIndependent : AlgebraicIndependent k (genVec k) := by
  have hindX : AlgebraicIndependent k (fun j : Fin 3 => torusCoord k j.castSucc) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have haeval : MvPolynomial.aeval (fun j : Fin 3 => torusCoord k j.castSucc) =
        IsScalarTower.toAlgHom k (R k) (TorusFuncField k) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [aeval_X, IsScalarTower.toAlgHom_apply]
      fin_cases j <;> rfl
    rw [haeval]
    exact IsFractionRing.injective (R k) (TorusFuncField k)
  have hindX' : AlgebraicIndependent k (fun j : ULift.{u} (Fin 3) => torusCoord k j.down.castSucc) :=
    hindX.comp ULift.down ULift.down_injective
  have htrdeg : Cardinal.lift.{u} (Cardinal.mk (Fin 3)) ≤
      Cardinal.lift.{0} (Algebra.trdeg k (TorusFuncField k)) := by
    have h1 := hindX'.cardinalMk_le_trdeg
    rw [Cardinal.mk_uLift] at h1
    simpa using Cardinal.lift_le.{0}.mpr h1
  set S : Subalgebra k (TorusFuncField k) := Algebra.adjoin k (Set.range (genVec k))
  have hSF : S ≤ (FBase k).toSubalgebra :=
    Algebra.adjoin_le (fun y hy => IntermediateField.subset_adjoin k _ hy)
  let : Algebra S (FBase k) := (Subalgebra.inclusion hSF).toRingHom.toAlgebra
  have : IsScalarTower S (FBase k) (TorusFuncField k) := ⟨fun _ _ _ => mul_assoc _ _ _⟩
  have halg_F : ∀ y ∈ FBase k, IsAlgebraic S y := by
    let A : IntermediateField k (TorusFuncField k) :=
      { carrier := { y | IsAlgebraic S y }
        mul_mem' := fun {x y} hx hy => hx.mul hy
        one_mem' := isAlgebraic_one
        add_mem' := fun {x y} hx hy => hx.add hy
        zero_mem' := isAlgebraic_zero
        algebraMap_mem' := fun c => isAlgebraic_algebraMap (algebraMap k S c)
        inv_mem' := fun {x} hx => hx.inv }
    have hle : FBase k ≤ A := by
      rw [FBase, IntermediateField.adjoin_le_iff]
      intro y hy
      exact isAlgebraic_algebraMap (⟨y, Algebra.subset_adjoin hy⟩ : S)
    exact fun y hy => hle hy
  obtain ⟨hfd, _⟩ := FBase_finite_and_finrank_le k
  have : FiniteDimensional (FBase k) (TorusFuncField k) := hfd
  have : Algebra.IsAlgebraic S (FBase k) := ⟨fun y => by
    obtain ⟨p, hp0, hpeval⟩ := halg_F y.1 y.2
    refine ⟨p, hp0, ?_⟩
    apply (algebraMap (FBase k) (TorusFuncField k)).injective
    rw [map_zero]
    change (IsScalarTower.toAlgHom S (FBase k) (TorusFuncField k)) (Polynomial.aeval y p) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact hpeval⟩
  have : Algebra.IsAlgebraic (FBase k) (TorusFuncField k) := Algebra.IsIntegral.isAlgebraic
  have : Algebra.IsAlgebraic S (TorusFuncField k) :=
    Algebra.IsAlgebraic.trans S (FBase k) (TorusFuncField k)
  have htb : IsTranscendenceBasis k (genVec k) :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k (genVec k) htrdeg
  exact htb.1

private noncomputable def fixedEquivTorus :
    FixedSubfield k (torusAct k) ≃ₐ[k] TorusFuncField k :=
  let e1 : TorusFuncField k ≃ₐ[k] FBase k :=
    (genVec_algebraicIndependent k).aevalEquivField
  let e2 : FBase k ≃ₐ[k] FixedSubfield k (torusAct k) :=
    Subalgebra.equivOfEq (FBase k).toSubalgebra (FixedSubfield k (torusAct k))
      (FBase_eq_fixedSubfield k)
  (e1.trans e2).symm

end FieldTheory

end OMA.P_mo_307706

theorem OMA.solution : type_of% @OMA.S_mo_307706.main := by
  intro k _ _
  refine ⟨OMA.P_mo_307706.torusAct k, OMA.P_mo_307706.torusAct_coord k,
    OMA.P_mo_307706.torusAct_unique k, ⟨OMA.P_mo_307706.fixedEquivTorus k⟩⟩
