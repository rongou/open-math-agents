import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Equiv

/-!
# Reconstruction of Noncommutative Rings from Module Categories

MathOverflow 153528: *Reconstruction of noncommutative scheme*.

While a commutative ring `R` is uniquely determined up to ring isomorphism by its category of
left modules `R-Mod` (via the center `Z(R) ≅ End(Id_{R-Mod})`), this fails for noncommutative
rings due to Morita equivalence (`R-Mod ≃ M_2(R)-Mod` while `R ≇ M_2(R)` for any nontrivial
commutative ring `R`).

A general (possibly noncommutative) ring `R` is uniquely reconstructed up to ring isomorphism
by supplementing `R-Mod` with either:
1. the distinguished regular object `R ∈ R-Mod` (via `End_{R-Mod}(R) ≅ Rᵒᵖ`), or
2. the forgetful fiber functor `U_R : R-Mod → Ab` (via `End(U_R) ≅ R`).
-/

namespace OMA.S_mo_153528

/-- A bundled left `R`-module in `Type 0`. -/
structure LeftModule (R : Type 0) [Ring R] where
  carrier : Type 0
  add : AddCommGroup carrier
  mod : @Module R carrier _ add.toAddCommMonoid

instance {R : Type 0} [Ring R] (M : LeftModule R) : AddCommGroup M.carrier := M.add

instance {R : Type 0} [Ring R] (M : LeftModule R) : Module R M.carrier := M.mod

/-- The regular left `R`-module `R`. -/
abbrev regularMod (R : Type 0) [Ring R] : LeftModule R where
  carrier := R
  add := inferInstance
  mod := inferInstance

/-- An isomorphism of left `R`-modules. -/
structure ModIso {R : Type 0} [Ring R] (M N : LeftModule R) where
  toFun : M.carrier →ₗ[R] N.carrier
  invFun : N.carrier →ₗ[R] M.carrier
  left_inv : ∀ x : M.carrier, invFun (toFun x) = x
  right_inv : ∀ y : N.carrier, toFun (invFun y) = y

/-- An additive equivalence between the categories of left `R`-modules and left `S`-modules. -/
structure ModEquiv (R S : Type 0) [Ring R] [Ring S] where
  toFun : LeftModule R → LeftModule S
  invFun : LeftModule S → LeftModule R
  map : ∀ {M N : LeftModule R}, (M.carrier →ₗ[R] N.carrier) →+
    ((toFun M).carrier →ₗ[S] (toFun N).carrier)
  map_id : ∀ (M : LeftModule R) (x : (toFun M).carrier), map LinearMap.id x = x
  map_comp : ∀ {L M N : LeftModule R} (g : M.carrier →ₗ[R] N.carrier)
    (f : L.carrier →ₗ[R] M.carrier) (x : (toFun L).carrier),
    map (g.comp f) x = map g (map f x)
  invMap : ∀ {M N : LeftModule S}, (M.carrier →ₗ[S] N.carrier) →+
    ((invFun M).carrier →ₗ[R] (invFun N).carrier)
  invMap_id : ∀ (M : LeftModule S) (x : (invFun M).carrier), invMap LinearMap.id x = x
  invMap_comp : ∀ {L M N : LeftModule S} (g : M.carrier →ₗ[S] N.carrier)
    (f : L.carrier →ₗ[S] M.carrier) (x : (invFun L).carrier),
    invMap (g.comp f) x = invMap g (invMap f x)
  unit : ∀ M : LeftModule R, ModIso (invFun (toFun M)) M
  unit_nat : ∀ {M N : LeftModule R} (f : M.carrier →ₗ[R] N.carrier)
    (x : (invFun (toFun M)).carrier),
    (unit N).toFun (invMap (map f) x) = f ((unit M).toFun x)
  counit : ∀ N : LeftModule S, ModIso (toFun (invFun N)) N
  counit_nat : ∀ {M N : LeftModule S} (g : M.carrier →ₗ[S] N.carrier)
    (y : (toFun (invFun M)).carrier),
    (counit N).toFun (map (invMap g) y) = g ((counit M).toFun y)

/-- `2 × 2` matrices over a ring `R`. -/
structure Mat2 (R : Type 0) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

instance {R : Type 0} [Ring R] : Ring (Mat2 R) where
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 1⟩
  add A B := ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩
  neg A := ⟨-A.a11, -A.a12, -A.a21, -A.a22⟩
  mul A B :=
    ⟨A.a11 * B.a11 + A.a12 * B.a21, A.a11 * B.a12 + A.a12 * B.a22,
     A.a21 * B.a11 + A.a22 * B.a21, A.a21 * B.a12 + A.a22 * B.a22⟩
  nsmul n A := ⟨n • A.a11, n • A.a12, n • A.a21, n • A.a22⟩
  zsmul n A := ⟨n • A.a11, n • A.a12, n • A.a21, n • A.a22⟩
  add_assoc A B C := by
    cases A; cases B; cases C
    change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
    congr 1 <;> exact add_assoc _ _ _
  zero_add A := by
    cases A; change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
    congr 1 <;> exact zero_add _
  add_zero A := by
    cases A; change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
    congr 1 <;> exact add_zero _
  nsmul_zero A := by
    cases A; change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
    congr 1 <;> exact zero_nsmul _
  nsmul_succ n A := by
    cases A; change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
    congr 1 <;> exact succ_nsmul _ n
  zsmul_zero' A := by
    cases A; change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
    congr 1 <;> exact zero_zsmul _
  zsmul_succ' n A := by
    cases A; change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
    congr 1 <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n A := by
    cases A; change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
    congr 1 <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel A := by
    cases A; change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
    congr 1 <;> exact neg_add_cancel _
  add_comm A B := by
    cases A; cases B; change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
    congr 1 <;> exact add_comm _ _
  mul_assoc A B C := by
    cases A with
    | mk a11 a12 a21 a22 =>
      cases B with
      | mk b11 b12 b21 b22 =>
        cases C with
        | mk c11 c12 c21 c22 =>
          change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
          congr 1
          · change (a11 * b11 + a12 * b21) * c11 + (a11 * b12 + a12 * b22) * c21 =
              a11 * (b11 * c11 + b12 * c21) + a12 * (b21 * c11 + b22 * c21)
            simp only [add_mul, mul_add, mul_assoc, add_assoc]
            exact congrArg (a11 * (b11 * c11) + ·) (add_left_comm _ _ _)
          · change (a11 * b11 + a12 * b21) * c12 + (a11 * b12 + a12 * b22) * c22 =
              a11 * (b11 * c12 + b12 * c22) + a12 * (b21 * c12 + b22 * c22)
            simp only [add_mul, mul_add, mul_assoc, add_assoc]
            exact congrArg (a11 * (b11 * c12) + ·) (add_left_comm _ _ _)
          · change (a21 * b11 + a22 * b21) * c11 + (a21 * b12 + a22 * b22) * c21 =
              a21 * (b11 * c11 + b12 * c21) + a22 * (b21 * c11 + b22 * c21)
            simp only [add_mul, mul_add, mul_assoc, add_assoc]
            exact congrArg (a21 * (b11 * c11) + ·) (add_left_comm _ _ _)
          · change (a21 * b11 + a22 * b21) * c12 + (a21 * b12 + a22 * b22) * c22 =
              a21 * (b11 * c12 + b12 * c22) + a22 * (b21 * c12 + b22 * c22)
            simp only [add_mul, mul_add, mul_assoc, add_assoc]
            exact congrArg (a21 * (b11 * c12) + ·) (add_left_comm _ _ _)
  one_mul A := by
    cases A with
    | mk a11 a12 a21 a22 =>
      change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
      congr 1
      · change 1 * a11 + 0 * a21 = a11; rw [one_mul, zero_mul, add_zero]
      · change 1 * a12 + 0 * a22 = a12; rw [one_mul, zero_mul, add_zero]
      · change 0 * a11 + 1 * a21 = a21; rw [zero_mul, one_mul, zero_add]
      · change 0 * a12 + 1 * a22 = a22; rw [zero_mul, one_mul, zero_add]
  mul_one A := by
    cases A with
    | mk a11 a12 a21 a22 =>
      change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
      congr 1
      · change a11 * 1 + a12 * 0 = a11; rw [mul_one, mul_zero, add_zero]
      · change a11 * 0 + a12 * 1 = a12; rw [mul_zero, mul_one, zero_add]
      · change a21 * 1 + a22 * 0 = a21; rw [mul_one, mul_zero, add_zero]
      · change a21 * 0 + a22 * 1 = a22; rw [mul_zero, mul_one, zero_add]
  left_distrib A B C := by
    cases A with
    | mk a11 a12 a21 a22 =>
      cases B with
      | mk b11 b12 b21 b22 =>
        cases C with
        | mk c11 c12 c21 c22 =>
          change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
          congr 1
          · change a11 * (b11 + c11) + a12 * (b21 + c21) =
              (a11 * b11 + a12 * b21) + (a11 * c11 + a12 * c21)
            simp only [mul_add, add_assoc]
            exact congrArg (a11 * b11 + ·) (add_left_comm _ _ _)
          · change a11 * (b12 + c12) + a12 * (b22 + c22) =
              (a11 * b12 + a12 * b22) + (a11 * c12 + a12 * c22)
            simp only [mul_add, add_assoc]
            exact congrArg (a11 * b12 + ·) (add_left_comm _ _ _)
          · change a21 * (b11 + c11) + a22 * (b21 + c21) =
              (a21 * b11 + a22 * b21) + (a21 * c11 + a22 * c21)
            simp only [mul_add, add_assoc]
            exact congrArg (a21 * b11 + ·) (add_left_comm _ _ _)
          · change a21 * (b12 + c12) + a22 * (b22 + c22) =
              (a21 * b12 + a22 * b22) + (a21 * c12 + a22 * c22)
            simp only [mul_add, add_assoc]
            exact congrArg (a21 * b12 + ·) (add_left_comm _ _ _)
  right_distrib A B C := by
    cases A with
    | mk a11 a12 a21 a22 =>
      cases B with
      | mk b11 b12 b21 b22 =>
        cases C with
        | mk c11 c12 c21 c22 =>
          change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
          congr 1
          · change (a11 + b11) * c11 + (a12 + b12) * c21 =
              (a11 * c11 + a12 * c21) + (b11 * c11 + b12 * c21)
            simp only [add_mul, add_assoc]
            exact congrArg (a11 * c11 + ·) (add_left_comm _ _ _)
          · change (a11 + b11) * c12 + (a12 + b12) * c22 =
              (a11 * c12 + a12 * c22) + (b11 * c12 + b12 * c22)
            simp only [add_mul, add_assoc]
            exact congrArg (a11 * c12 + ·) (add_left_comm _ _ _)
          · change (a21 + b21) * c11 + (a22 + b22) * c21 =
              (a21 * c11 + a22 * c21) + (b21 * c11 + b22 * c21)
            simp only [add_mul, add_assoc]
            exact congrArg (a21 * c11 + ·) (add_left_comm _ _ _)
          · change (a21 + b21) * c12 + (a22 + b22) * c22 =
              (a21 * c12 + a22 * c22) + (b21 * c12 + b22 * c22)
            simp only [add_mul, add_assoc]
            exact congrArg (a21 * c12 + ·) (add_left_comm _ _ _)
  zero_mul A := by
    cases A with
    | mk a11 a12 a21 a22 =>
      change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
      congr 1
      · change 0 * a11 + 0 * a21 = 0; rw [zero_mul, zero_mul, add_zero]
      · change 0 * a12 + 0 * a22 = 0; rw [zero_mul, zero_mul, add_zero]
      · change 0 * a11 + 0 * a21 = 0; rw [zero_mul, zero_mul, add_zero]
      · change 0 * a12 + 0 * a22 = 0; rw [zero_mul, zero_mul, add_zero]
  mul_zero A := by
    cases A with
    | mk a11 a12 a21 a22 =>
      change Mat2.mk _ _ _ _ = Mat2.mk _ _ _ _
      congr 1
      · change a11 * 0 + a12 * 0 = 0; rw [mul_zero, mul_zero, add_zero]
      · change a11 * 0 + a12 * 0 = 0; rw [mul_zero, mul_zero, add_zero]
      · change a21 * 0 + a22 * 0 = 0; rw [mul_zero, mul_zero, add_zero]
      · change a21 * 0 + a22 * 0 = 0; rw [mul_zero, mul_zero, add_zero]

/-- The center `Z(R)` of a ring `R`. -/
structure RingCenter (R : Type 0) [Ring R] where
  val : R
  comm : ∀ x : R, val * x = x * val

instance {R : Type 0} [Ring R] : Ring (RingCenter R) where
  zero := ⟨0, fun x => by simp only [zero_mul, mul_zero]⟩
  one := ⟨1, fun x => by simp only [one_mul, mul_one]⟩
  add a b := ⟨a.val + b.val, fun x => by rw [add_mul, mul_add, a.comm x, b.comm x]⟩
  neg a := ⟨-a.val, fun x => by rw [neg_mul, mul_neg, a.comm x]⟩
  mul a b := ⟨a.val * b.val, fun x => by rw [mul_assoc, b.comm x, ← mul_assoc, a.comm x, mul_assoc]⟩
  nsmul n a := ⟨n • a.val, fun x => by rw [smul_mul_assoc, a.comm x, mul_smul_comm]⟩
  zsmul n a := ⟨n • a.val, fun x => by rw [smul_mul_assoc, a.comm x, mul_smul_comm]⟩
  add_assoc a b c := by
    cases a; cases b; cases c; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact add_assoc _ _ _
  zero_add a := by
    cases a; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact zero_add _
  add_zero a := by
    cases a; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact add_zero _
  nsmul_zero a := by
    cases a; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact zero_nsmul _
  nsmul_succ n a := by
    cases a; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact succ_nsmul _ n
  zsmul_zero' a := by
    cases a; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact zero_zsmul _
  zsmul_succ' n a := by
    cases a; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by
    cases a; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by
    cases a; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact neg_add_cancel _
  add_comm a b := by
    cases a; cases b; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact add_comm _ _
  mul_assoc a b c := by
    cases a; cases b; cases c; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact mul_assoc _ _ _
  one_mul a := by
    cases a; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact one_mul _
  mul_one a := by
    cases a; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact mul_one _
  left_distrib a b c := by
    cases a; cases b; cases c; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact mul_add _ _ _
  right_distrib a b c := by
    cases a; cases b; cases c; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact add_mul _ _ _
  zero_mul a := by
    cases a; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact zero_mul _
  mul_zero a := by
    cases a; change RingCenter.mk _ _ = RingCenter.mk _ _; congr 1; exact mul_zero _

/-- Natural endomorphisms of the identity functor `Id_{R-Mod}`. -/
structure EndId (R : Type 0) [Ring R] where
  app : ∀ M : LeftModule R, M.carrier →ₗ[R] M.carrier
  naturality : ∀ {M N : LeftModule R} (f : M.carrier →ₗ[R] N.carrier) (m : M.carrier),
    app N (f m) = f (app M m)

instance {R : Type 0} [Ring R] : Ring (EndId R) where
  zero := {
    app := fun _ => 0
    naturality := fun f _ => by simp only [LinearMap.zero_apply, map_zero]
  }
  one := {
    app := fun _ => LinearMap.id
    naturality := fun _ _ => rfl
  }
  add η θ := {
    app := fun M => η.app M + θ.app M
    naturality := fun f m => by
      simp only [LinearMap.add_apply, η.naturality, θ.naturality, map_add]
  }
  neg η := {
    app := fun M => -η.app M
    naturality := fun f m => by
      simp only [LinearMap.neg_apply, η.naturality, map_neg]
  }
  mul η θ := {
    app := fun M => (η.app M).comp (θ.app M)
    naturality := fun f m => by
      change η.app _ (θ.app _ (f m)) = f (η.app _ (θ.app _ m))
      rw [θ.naturality, η.naturality]
  }
  nsmul n η := {
    app := fun M => n • η.app M
    naturality := fun f m => by
      change n • η.app _ (f m) = f (n • η.app _ m)
      rw [η.naturality, map_nsmul]
  }
  zsmul n η := {
    app := fun M => n • η.app M
    naturality := fun f m => by
      change n • η.app _ (f m) = f (n • η.app _ m)
      rw [η.naturality, map_zsmul]
  }
  add_assoc a b c := by
    cases a; cases b; cases c; change EndId.mk _ _ = EndId.mk _ _
    congr 1; funext M; exact add_assoc _ _ _
  zero_add a := by
    cases a; change EndId.mk _ _ = EndId.mk _ _; congr 1; funext M; exact zero_add _
  add_zero a := by
    cases a; change EndId.mk _ _ = EndId.mk _ _; congr 1; funext M; exact add_zero _
  nsmul_zero a := by
    cases a; change EndId.mk _ _ = EndId.mk _ _; congr 1; funext M; exact zero_nsmul _
  nsmul_succ n a := by
    cases a; change EndId.mk _ _ = EndId.mk _ _; congr 1; funext M; exact succ_nsmul _ n
  zsmul_zero' a := by
    cases a; change EndId.mk _ _ = EndId.mk _ _; congr 1; funext M; exact zero_zsmul _
  zsmul_succ' n a := by
    cases a; change EndId.mk _ _ = EndId.mk _ _; congr 1; funext M; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by
    cases a; change EndId.mk _ _ = EndId.mk _ _; congr 1; funext M; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by
    cases a; change EndId.mk _ _ = EndId.mk _ _; congr 1; funext M; exact neg_add_cancel _
  add_comm a b := by
    cases a; cases b; change EndId.mk _ _ = EndId.mk _ _; congr 1; funext M; exact add_comm _ _
  mul_assoc a b c := by
    cases a; cases b; cases c; rfl
  one_mul a := by
    cases a; rfl
  mul_one a := by
    cases a; rfl
  left_distrib a b c := by
    cases a with
    | mk appA natA =>
      cases b; cases c; change EndId.mk _ _ = EndId.mk _ _
      congr 1; funext M; apply LinearMap.ext; intro m
      exact (appA M).map_add _ _
  right_distrib a b c := by
    cases a; cases b; cases c; rfl
  zero_mul a := by
    cases a; rfl
  mul_zero a := by
    cases a with
    | mk appA natA =>
      change EndId.mk _ _ = EndId.mk _ _
      congr 1; funext M; apply LinearMap.ext; intro m
      exact (appA M).map_zero

/-- Canonical evaluation ring homomorphism `End(Id_{R-Mod}) →+* Z(R)`, `η ↦ η_R(1)`. -/
def endIdToCenter (R : Type 0) [Ring R] : EndId R →+* RingCenter R where
  toFun η := {
    val := η.app (regularMod R) (1 : R)
    comm := fun x => by
      let rMul : (regularMod R).carrier →ₗ[R] (regularMod R).carrier := {
        toFun := fun y => y * x
        map_add' := fun y₁ y₂ => add_mul y₁ y₂ x
        map_smul' := fun r y => by
          change (r * y) * x = r * (y * x)
          exact mul_assoc r y x
      }
      have hnat := η.naturality (M := regularMod R) (N := regularMod R) rMul (1 : R)
      have hlin := map_smul (η.app (regularMod R)) x (1 : R)
      change η.app (regularMod R) (1 * x) = η.app (regularMod R) 1 * x at hnat
      change η.app (regularMod R) (x * 1) = x * η.app (regularMod R) 1 at hlin
      rw [one_mul] at hnat
      rw [mul_one] at hlin
      exact hnat.symm.trans hlin
  }
  map_one' := rfl
  map_mul' η θ := by
    change RingCenter.mk _ _ = RingCenter.mk _ _
    congr 1
    have h := map_smul (η.app (regularMod R)) (θ.app (regularMod R) 1) (1 : R)
    change η.app (regularMod R) (θ.app (regularMod R) 1 * 1) =
      θ.app (regularMod R) 1 * η.app (regularMod R) 1 at h
    rw [mul_one] at h
    have hcomm : η.app (regularMod R) 1 * θ.app (regularMod R) 1 =
        θ.app (regularMod R) 1 * η.app (regularMod R) 1 := by
      let rMul : (regularMod R).carrier →ₗ[R] (regularMod R).carrier := {
        toFun := fun y => y * θ.app (regularMod R) 1
        map_add' := fun y₁ y₂ => add_mul y₁ y₂ _
        map_smul' := fun r y => mul_assoc r y _
      }
      have hnat := η.naturality (M := regularMod R) (N := regularMod R) rMul (1 : R)
      change η.app (regularMod R) (1 * θ.app (regularMod R) 1) =
        η.app (regularMod R) 1 * θ.app (regularMod R) 1 at hnat
      rw [one_mul] at hnat
      exact hnat.symm.trans h
    exact h.trans hcomm.symm
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Natural endomorphisms of the forgetful functor `U_R : R-Mod → Ab`. -/
structure EndForget (R : Type 0) [Ring R] where
  app : ∀ M : LeftModule R, M.carrier →+ M.carrier
  naturality : ∀ {M N : LeftModule R} (f : M.carrier →ₗ[R] N.carrier) (m : M.carrier),
    app N (f m) = f (app M m)

instance {R : Type 0} [Ring R] : Ring (EndForget R) where
  zero := {
    app := fun _ => 0
    naturality := fun f _ => by simp only [AddMonoidHom.zero_apply, map_zero]
  }
  one := {
    app := fun _ => AddMonoidHom.id _
    naturality := fun _ _ => rfl
  }
  add η θ := {
    app := fun M => η.app M + θ.app M
    naturality := fun f m => by
      simp only [AddMonoidHom.add_apply, η.naturality, θ.naturality, map_add]
  }
  neg η := {
    app := fun M => -η.app M
    naturality := fun f m => by
      simp only [AddMonoidHom.neg_apply, η.naturality, map_neg]
  }
  mul η θ := {
    app := fun M => (η.app M).comp (θ.app M)
    naturality := fun f m => by
      change η.app _ (θ.app _ (f m)) = f (η.app _ (θ.app _ m))
      rw [θ.naturality, η.naturality]
  }
  nsmul n η := {
    app := fun M => n • η.app M
    naturality := fun f m => by
      change n • η.app _ (f m) = f (n • η.app _ m)
      rw [η.naturality, map_nsmul]
  }
  zsmul n η := {
    app := fun M => n • η.app M
    naturality := fun f m => by
      change n • η.app _ (f m) = f (n • η.app _ m)
      rw [η.naturality, map_zsmul]
  }
  add_assoc a b c := by
    cases a; cases b; cases c; change EndForget.mk _ _ = EndForget.mk _ _
    congr 1; funext M; exact add_assoc _ _ _
  zero_add a := by
    cases a; change EndForget.mk _ _ = EndForget.mk _ _; congr 1; funext M; exact zero_add _
  add_zero a := by
    cases a; change EndForget.mk _ _ = EndForget.mk _ _; congr 1; funext M; exact add_zero _
  nsmul_zero a := by
    cases a; change EndForget.mk _ _ = EndForget.mk _ _; congr 1; funext M; exact zero_nsmul _
  nsmul_succ n a := by
    cases a; change EndForget.mk _ _ = EndForget.mk _ _; congr 1; funext M; exact succ_nsmul _ n
  zsmul_zero' a := by
    cases a; change EndForget.mk _ _ = EndForget.mk _ _; congr 1; funext M; exact zero_zsmul _
  zsmul_succ' n a := by
    cases a; change EndForget.mk _ _ = EndForget.mk _ _; congr 1; funext M; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by
    cases a; change EndForget.mk _ _ = EndForget.mk _ _; congr 1; funext M; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by
    cases a; change EndForget.mk _ _ = EndForget.mk _ _; congr 1; funext M; exact neg_add_cancel _
  add_comm a b := by
    cases a; cases b; change EndForget.mk _ _ = EndForget.mk _ _; congr 1; funext M; exact add_comm _ _
  mul_assoc a b c := by
    cases a; cases b; cases c; rfl
  one_mul a := by
    cases a; rfl
  mul_one a := by
    cases a; rfl
  left_distrib a b c := by
    cases a with
    | mk appA natA =>
      cases b; cases c; change EndForget.mk _ _ = EndForget.mk _ _
      congr 1; funext M; apply AddMonoidHom.ext; intro m
      exact (appA M).map_add _ _
  right_distrib a b c := by
    cases a; cases b; cases c; rfl
  zero_mul a := by
    cases a; rfl
  mul_zero a := by
    cases a with
    | mk appA natA =>
      change EndForget.mk _ _ = EndForget.mk _ _
      congr 1; funext M; apply AddMonoidHom.ext; intro m
      exact (appA M).map_zero

/-- Canonical evaluation ring homomorphism `End(U_R) →+* R`, `η ↦ η_R(1)`. -/
def endForgetToRing (R : Type 0) [Ring R] : EndForget R →+* R where
  toFun η := η.app (regularMod R) (1 : R)
  map_one' := rfl
  map_mul' η θ := by
    let rMul : (regularMod R).carrier →ₗ[R] (regularMod R).carrier := {
      toFun := fun y => y * θ.app (regularMod R) (1 : R)
      map_add' := fun y₁ y₂ => add_mul y₁ y₂ _
      map_smul' := fun r y => mul_assoc r y _
    }
    have hnat := η.naturality (M := regularMod R) (N := regularMod R) rMul (1 : R)
    change η.app (regularMod R) (1 * θ.app (regularMod R) 1) =
      η.app (regularMod R) 1 * θ.app (regularMod R) 1 at hnat
    rw [one_mul] at hnat
    exact hnat
  map_zero' := rfl
  map_add' _ _ := rfl

/-- An equivalence of module categories `R-Mod ≃ S-Mod` compatible with the forgetful
fiber functors to `Ab`. -/
structure ForgetEquiv (R S : Type 0) [Ring R] [Ring S] where
  toEquiv : ModEquiv R S
  iso : ∀ M : LeftModule R, (toEquiv.toFun M).carrier ≃+ M.carrier
  iso_nat : ∀ {M N : LeftModule R} (f : M.carrier →ₗ[R] N.carrier)
    (x : (toEquiv.toFun M).carrier),
    iso N (toEquiv.map f x) = f (iso M x)

/-- Main theorem for MO 153528 (*Reconstruction of noncommutative scheme*):
1. **Center and commutative reconstruction**: For every ring `R`, `End(Id_{R-Mod}) →+* Z(R)`
   is a ring isomorphism; hence any additive equivalence `R-Mod ≃ S-Mod` between commutative
   rings yields a ring isomorphism `R ≃+* S`.
2. **Morita obstruction for noncommutative rings**: For every ring `R`, there is an additive
   equivalence `R-Mod ≃ M_2(R)-Mod`, yet for every nontrivial commutative ring `R`,
   `R` and `M_2(R)` are not isomorphic as rings.
3. **Reconstruction with a distinguished regular object `(R-Mod, R)`**: For any rings `R, S`,
   if an additive equivalence `E : R-Mod ≃ S-Mod` satisfies `E(R) ≅ S`, then `R ≃+* S`.
4. **Reconstruction with the forgetful fiber functor `(R-Mod, U_R)`**: For every ring `R`,
   `End(U_R) →+* R` is a ring isomorphism; hence any equivalence `R-Mod ≃ S-Mod` commuting
   with the forgetful functors to `Ab` yields a ring isomorphism `R ≃+* S`. -/
theorem main :
    (∀ (R : Type 0) [Ring R], Function.Bijective (endIdToCenter R)) ∧
    (∀ (R S : Type 0) [CommRing R] [CommRing S],
      Nonempty (ModEquiv R S) → Nonempty (R ≃+* S)) ∧
    (∀ (R : Type 0) [Ring R], Nonempty (ModEquiv R (Mat2 R))) ∧
    (∀ (R : Type 0) [CommRing R] [Nontrivial R], IsEmpty (R ≃+* Mat2 R)) ∧
    (∀ (R S : Type 0) [Ring R] [Ring S] (E : ModEquiv R S),
      Nonempty (ModIso (E.toFun (regularMod R)) (regularMod S)) → Nonempty (R ≃+* S)) ∧
    (∀ (R : Type 0) [Ring R], Function.Bijective (endForgetToRing R)) ∧
    (∀ (R S : Type 0) [Ring R] [Ring S],
      Nonempty (ForgetEquiv R S) → Nonempty (R ≃+* S)) := by
  sorry

end OMA.S_mo_153528
