import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Star.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Relation between half-twists, star structures, and bar involutions on Hopf algebras

Formalization of MathOverflow 216256:
What is the precise relation between star structures, half-twists, and bar involutions on
Hopf algebras?

Let `R` be a commutative ring with involution (`StarRing R`), and let `H` be a Hopf algebra
over `R` equipped with a quasitriangular `R`-matrix `qt` and a half-twist (half-ribbon element)
`X : Hˣ` satisfying:
- `X⁻²` is central in `H`,
- `(X⁻¹ ⊗ X⁻¹) * Δ(X) = R`,
- `ε(X) = 1`.

Define the half-twist conjugation `C_X(h) = X⁻¹ * h * X`.

We establish the complete algebraic relation in five parts:
1. **Non-commutativity obstruction**: A Type I Hopf `*`-structure (antilinear involutive
   algebra antiautomorphism and coalgebra homomorphism) can equal the naive 2-fold composite
   `C_X ∘ β` or `β ∘ C_X` with a bar involution `β` (antilinear involutive Hopf algebra
   automorphism) if and only if `H` is commutative. Thus the antipode `S` is essential on any
   non-commutative Hopf algebra.
2. **Involutive structure of `C_X` and `S ∘ *`**: For every half-twist `X`, `C_X` is an
   involutive `R`-linear algebra automorphism and coalgebra antiautomorphism (`C_X(h) = X * h * X⁻¹`),
   forcing the antipode `S` to be bijective with inverse `S⁻¹ = C_X ∘ S ∘ C_X`. Likewise, for any
   Type I Hopf `*`-structure `s`, `S ∘ s` is an involutive antilinear algebra automorphism and
   coalgebra antiautomorphism, with `S⁻¹ = s ∘ S ∘ s`.
3. **Exact general law and bijection (`β = C_X ∘ S ∘ *`)**: For every Type I Hopf `*`-structure
   `s`, the triple composite `β = C_X ∘ S ∘ s` is always an antilinear Hopf algebra automorphism
   (preserving multiplication, unit, comultiplication, counit, and commuting with `S`). Moreover,
   `β` is an involution (`β ∘ β = id`) if and only if `X * S(s(X⁻¹))` is central in `H`
   (equivalently `C_X` commutes with `S ∘ s`). Fixing `X`, the symmetric assignment
   `f ↦ C_X ∘ S ∘ f` defines an explicit bijection (`Equiv`) between `X`-compatible Type I Hopf
   `*`-structures and `X`-compatible bar involutions.
4. **Type II star structures (`Δ ∘ * = (* ⊗ *) ∘ Δᵒᵖ`)**: For a Type II Hopf `*`-structure `s₂`,
   `S ∘ s₂` is already an antilinear bialgebra endomorphism (preserving `Δ`), whereas
   `C_X ∘ S ∘ s₂` is a coalgebra antihomomorphism.
5. **Non-commutative witness with multiple star structures and bar involutions**: On the
   non-commutative group Hopf algebra `H = (ℤ√(-1))[DihedralGroup 4]` with nontrivial
   complex-conjugation `StarRing` on `ℤ√(-1)`, there exist a quasitriangular structure `qt` and
   a nontrivial half-twist `X` (`∃ h, C_X h ≠ h`) admitting two distinct `X`-compatible Type I
   Hopf `*`-structures `s₁ ≠ s₂` whose corresponding bar involutions `b₁ ≠ b₂` are distinct,
   with `X * S(s₂(X⁻¹)) ≠ 1` a nontrivial central element, and with `∃ h, s₁ h ≠ C_X (b₁ h)`.
-/

namespace OMA.S_mo_216256

open scoped TensorProduct
open Coalgebra Bialgebra HopfAlgebra

/-- Wrapper equipping an `R`-module `M` with the conjugate `R`-action `r • ⟨m⟩ = ⟨star r • m⟩`. -/
structure ConjMod (R : Type*) (M : Type*) where
  val : M

section ConjModInstances

variable {R : Type*} {M : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]

instance : AddCommGroup (ConjMod R M) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg ConjMod.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg ConjMod.mk (zero_add x.val)
  add_zero x := congrArg ConjMod.mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg ConjMod.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg ConjMod.mk (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg ConjMod.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg ConjMod.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg ConjMod.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg ConjMod.mk (neg_add_cancel x.val)
  add_comm x y := congrArg ConjMod.mk (add_comm x.val y.val)

instance : Module R (ConjMod R M) where
  smul r x := ⟨star r • x.val⟩
  one_smul x := congrArg ConjMod.mk (by rw [star_one, one_smul])
  mul_smul r s x := congrArg ConjMod.mk (by rw [star_mul, mul_comm (star s), mul_smul]; rfl)
  smul_zero r := congrArg ConjMod.mk (smul_zero (star r))
  smul_add r x y := congrArg ConjMod.mk (smul_add (star r) x.val y.val)
  add_smul r s x := congrArg ConjMod.mk (by rw [star_add, add_smul]; rfl)
  zero_smul x := congrArg ConjMod.mk (by rw [star_zero, zero_smul])

end ConjModInstances

section Definitions

variable (R : Type*) (H : Type*)
variable [CommRing R] [StarRing R] [Ring H] [HopfAlgebra R H]

/-- Bilinear helper lifting an antilinear endomorphism `f` to `H ⊗[R] H → ConjMod R (H ⊗[R] H)`. -/
def tensorMap₂Aux (f : H →ₛₗ[starRingEnd R] H) : H →ₗ[R] H →ₗ[R] ConjMod R (H ⊗[R] H) where
  toFun a :=
    { toFun := fun b => ⟨f a ⊗ₜ[R] f b⟩
      map_add' := fun b₁ b₂ => congrArg ConjMod.mk (by rw [map_add, TensorProduct.tmul_add])
      map_smul' := fun r b => congrArg ConjMod.mk (by
        change f a ⊗ₜ[R] f (r • b) = star r • (f a ⊗ₜ[R] f b)
        rw [map_smulₛₗ, starRingEnd_apply, TensorProduct.tmul_smul]) }
  map_add' a₁ a₂ := by
    ext b
    exact congrArg ConjMod.mk (by rw [map_add, TensorProduct.add_tmul]; rfl)
  map_smul' r a := by
    ext b
    exact congrArg ConjMod.mk (by
      change f (r • a) ⊗ₜ[R] f b = star r • (f a ⊗ₜ[R] f b)
      rw [map_smulₛₗ, starRingEnd_apply, TensorProduct.smul_tmul'])

/-- Tensor square `f ⊗ f` of an antilinear endomorphism `f : H →ₛₗ[starRingEnd R] H`. -/
def tensorMap₂ (f : H →ₛₗ[starRingEnd R] H) :
    (H ⊗[R] H) →ₛₗ[starRingEnd R] (H ⊗[R] H) where
  toFun t := (TensorProduct.lift (tensorMap₂Aux R H f) t).val
  map_add' t₁ t₂ := congrArg ConjMod.val (map_add (TensorProduct.lift (tensorMap₂Aux R H f)) t₁ t₂)
  map_smul' r t := congrArg ConjMod.val (map_smul (TensorProduct.lift (tensorMap₂Aux R H f)) r t)

/-- Type I Hopf `*`-structure on `H`: an antilinear involutive algebra antiautomorphism that is
a coalgebra homomorphism (`Δ ∘ * = (* ⊗ *) ∘ Δ` and `ε ∘ * = star ∘ ε`). -/
structure HopfStarStructure where
  toFun : H →ₛₗ[starRingEnd R] H
  involutive : ∀ x : H, toFun (toFun x) = x
  map_one' : toFun 1 = 1
  map_mul' : ∀ x y : H, toFun (x * y) = toFun y * toFun x
  comul_map : ∀ x : H, comul (R := R) (toFun x) = tensorMap₂ R H toFun (comul (R := R) x)
  counit_map : ∀ x : H, counit (R := R) (toFun x) = star (counit (R := R) x)

/-- Type II Hopf `*`-structure on `H`: an antilinear involutive algebra antiautomorphism that is
a coalgebra antihomomorphism (`Δ ∘ * = (* ⊗ *) ∘ Δᵒᵖ` and `ε ∘ * = star ∘ ε`). -/
structure HopfStarStructureTypeII where
  toFun : H →ₛₗ[starRingEnd R] H
  involutive : ∀ x : H, toFun (toFun x) = x
  map_one' : toFun 1 = 1
  map_mul' : ∀ x y : H, toFun (x * y) = toFun y * toFun x
  comul_map : ∀ x : H,
    comul (R := R) (toFun x) = tensorMap₂ R H toFun (TensorProduct.comm R H H (comul (R := R) x))
  counit_map : ∀ x : H, counit (R := R) (toFun x) = star (counit (R := R) x)

/-- Antilinear Hopf algebra endomorphism (preserving `1`, `*`, `Δ`, `ε`, and commuting with `S`). -/
structure AntilinearHopfEnd where
  toFun : H →ₛₗ[starRingEnd R] H
  map_one' : toFun 1 = 1
  map_mul' : ∀ x y : H, toFun (x * y) = toFun x * toFun y
  comul_map : ∀ x : H, comul (R := R) (toFun x) = tensorMap₂ R H toFun (comul (R := R) x)
  counit_map : ∀ x : H, counit (R := R) (toFun x) = star (counit (R := R) x)
  antipode_comm : ∀ x : H, toFun (antipode R x) = antipode R (toFun x)

/-- Bar involution on a Hopf algebra `H`: an involutive antilinear Hopf algebra automorphism. -/
structure BarInvolution extends AntilinearHopfEnd R H where
  involutive : ∀ x : H, toFun (toFun x) = x

/-- Quasitriangular `R`-matrix on `H`: an invertible element `Rmat ∈ (H ⊗[R] H)ˣ` intertwining
`Δ` and `Δᵒᵖ`. -/
structure QuasitriangularStruct where
  Rmat : (H ⊗[R] H)ˣ
  intertwine : ∀ h : H,
    (Rmat : H ⊗[R] H) * comul (R := R) h =
      TensorProduct.comm R H H (comul (R := R) h) * (Rmat : H ⊗[R] H)

/-- Half-twist (half-ribbon element) `X ∈ Hˣ` implementing the quasitriangular `R`-matrix:
`X⁻²` is central in `H`, `(X⁻¹ ⊗ X⁻¹) * Δ(X) = Rmat`, and `ε(X) = 1`. -/
structure HalfTwist (qt : QuasitriangularStruct R H) where
  val : Hˣ
  sq_inv_central : ∀ h : H, ((val⁻¹ : Hˣ) : H) ^ 2 * h = h * ((val⁻¹ : Hˣ) : H) ^ 2
  r_matrix_eq :
    (((val⁻¹ : Hˣ) : H) ⊗ₜ[R] ((val⁻¹ : Hˣ) : H)) * comul (R := R) (val : H) =
      (qt.Rmat : H ⊗[R] H)
  counit_val : counit (R := R) (val : H) = 1

/-- Conjugation by a half-twist: `C_X(h) = X⁻¹ * h * X`. -/
def halfTwistConj {qt : QuasitriangularStruct R H} (X : HalfTwist R H qt) : H →ₗ[R] H where
  toFun h := ((X.val⁻¹ : Hˣ) : H) * h * (X.val : H)
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' r x := by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, RingHom.id_apply]

/-- Type I Hopf `*`-structures compatible with a half-twist `X`, i.e., `C_X` commutes with `S ∘ *`. -/
def CompatibleStar (qt : QuasitriangularStruct R H) (X : HalfTwist R H qt) : Type _ :=
  { s : HopfStarStructure R H //
    ∀ h : H,
      halfTwistConj R H X (antipode R (s.toFun h)) =
        antipode R (s.toFun (halfTwistConj R H X h)) }

/-- Bar involutions compatible with a half-twist `X`, i.e., `C_X` commutes with `β`. -/
def CompatibleBar (qt : QuasitriangularStruct R H) (X : HalfTwist R H qt) : Type _ :=
  { b : BarInvolution R H //
    ∀ h : H, halfTwistConj R H X (b.toFun h) = b.toFun (halfTwistConj R H X h) }

end Definitions

/-- Main theorem resolving MathOverflow 216256: the exact algebraic relation between half-twists,
Type I / Type II Hopf `*`-structures, and bar involutions on Hopf algebras. -/
theorem main :
    -- Part 1: Naive 2-fold composition without the antipode forces commutativity.
    (∀ (R : Type) (H : Type) [CommRing R] [StarRing R] [Ring H] [HopfAlgebra R H]
        (qt : QuasitriangularStruct R H) (X : HalfTwist R H qt)
        (s : HopfStarStructure R H) (b : BarInvolution R H),
        ((∀ h : H, s.toFun h = halfTwistConj R H X (b.toFun h)) ∨
         (∀ h : H, s.toFun h = b.toFun (halfTwistConj R H X h))) →
        ∀ x y : H, x * y = y * x) ∧
    -- Part 2: Structural properties of C_X and automatic bijectivity of S.
    (∀ (R : Type) (H : Type) [CommRing R] [StarRing R] [Ring H] [HopfAlgebra R H]
        (qt : QuasitriangularStruct R H) (X : HalfTwist R H qt),
        (∀ h : H, halfTwistConj R H X h = (X.val : H) * h * ((X.val⁻¹ : Hˣ) : H)) ∧
        (∀ h : H, halfTwistConj R H X (halfTwistConj R H X h) = h) ∧
        (∀ x y : H, halfTwistConj R H X (x * y) =
          halfTwistConj R H X x * halfTwistConj R H X y) ∧
        (∀ h : H, comul (R := R) (halfTwistConj R H X h) =
          TensorProduct.map (halfTwistConj R H X) (halfTwistConj R H X)
            (TensorProduct.comm R H H (comul (R := R) h))) ∧
        (∀ h : H, counit (R := R) (halfTwistConj R H X h) = counit (R := R) h) ∧
        (∀ h : H, antipode R (halfTwistConj R H X (antipode R (halfTwistConj R H X h))) = h) ∧
        (∀ h : H, halfTwistConj R H X (antipode R (halfTwistConj R H X (antipode R h))) = h)) ∧
    -- Part 3: Exact general law β = C_X ∘ S ∘ *, centrality criterion for involutivity,
    -- and symmetric bijection between X-compatible Type I star structures and bar involutions.
    (∀ (R : Type) (H : Type) [CommRing R] [StarRing R] [Ring H] [HopfAlgebra R H]
        (qt : QuasitriangularStruct R H) (X : HalfTwist R H qt),
        (∀ s : HopfStarStructure R H,
          (∃ β : AntilinearHopfEnd R H,
            ∀ h : H, β.toFun h = halfTwistConj R H X (antipode R (s.toFun h))) ∧
          ((∀ h : H,
              halfTwistConj R H X
                (antipode R (s.toFun (halfTwistConj R H X (antipode R (s.toFun h))))) = h) ↔
            ∀ z : H,
              ((X.val : H) * antipode R (s.toFun ((X.val⁻¹ : Hˣ) : H))) * z =
                z * ((X.val : H) * antipode R (s.toFun ((X.val⁻¹ : Hˣ) : H)))) ∧
          (∀ h : H, antipode R (s.toFun (antipode R (s.toFun h))) = h)) ∧
        (∃ e : CompatibleStar R H qt X ≃ CompatibleBar R H qt X,
          (∀ (s : CompatibleStar R H qt X) (h : H),
            (e s).1.toFun h = halfTwistConj R H X (antipode R (s.1.toFun h))) ∧
          (∀ (b : CompatibleBar R H qt X) (h : H),
            (e.symm b).1.toFun h = halfTwistConj R H X (antipode R (b.1.toFun h))))) ∧
    -- Part 4: Contrast with Type II Hopf *-structures (Δ ∘ * = (* ⊗ *) ∘ Δᵒᵖ).
    (∀ (R : Type) (H : Type) [CommRing R] [StarRing R] [Ring H] [HopfAlgebra R H]
        (qt : QuasitriangularStruct R H) (X : HalfTwist R H qt)
        (s₂ : HopfStarStructureTypeII R H),
        (∃ φ : AntilinearHopfEnd R H, ∀ h : H, φ.toFun h = antipode R (s₂.toFun h)) ∧
        (∀ h : H,
          comul (R := R) (halfTwistConj R H X (antipode R (s₂.toFun h))) =
            tensorMap₂ R H ((halfTwistConj R H X).comp ((antipode R).comp s₂.toFun))
              (TensorProduct.comm R H H (comul (R := R) h)))) ∧
    -- Part 5: Concrete non-commutative witness over ℤ√(-1)[D_4] with nontrivial half-twist,
    -- two distinct X-compatible star structures and bar involutions, nontrivial central
    -- obstruction X * S(s₂(X⁻¹)) ≠ 1, and failure of naive 2-fold composition.
    (∃ (qt : QuasitriangularStruct (ℤ√(-1)) (MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4)))
       (X : HalfTwist (ℤ√(-1)) (MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4)) qt)
       (s₁ s₂ : CompatibleStar (ℤ√(-1)) (MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4)) qt X)
       (b₁ b₂ : CompatibleBar (ℤ√(-1)) (MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4)) qt X),
        (∃ x y : MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4), x * y ≠ y * x) ∧
        (∃ h : MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4),
          halfTwistConj (ℤ√(-1)) (MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4)) X h ≠ h) ∧
        (∀ h, b₁.1.toFun h =
          halfTwistConj (ℤ√(-1)) (MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4)) X
            (antipode (ℤ√(-1)) (s₁.1.toFun h))) ∧
        (∀ h, b₂.1.toFun h =
          halfTwistConj (ℤ√(-1)) (MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4)) X
            (antipode (ℤ√(-1)) (s₂.1.toFun h))) ∧
        (∃ h, s₁.1.toFun h ≠ s₂.1.toFun h) ∧
        (∃ h, b₁.1.toFun h ≠ b₂.1.toFun h) ∧
        ((X.val : MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4)) *
          antipode (ℤ√(-1)) (s₂.1.toFun ((X.val⁻¹ : (MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4))ˣ) :
            MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4))) ≠ 1) ∧
        (∃ h, s₁.1.toFun h ≠
          halfTwistConj (ℤ√(-1)) (MonoidAlgebra (ℤ√(-1)) (DihedralGroup 4)) X (b₁.1.toFun h))) := by
  sorry

end OMA.S_mo_216256
