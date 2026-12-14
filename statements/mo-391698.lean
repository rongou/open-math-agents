import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Primitive elements in Hopf algebras over the integers (MO 391698)

Let `H` be a cocommutative, `ℕ`-graded, connected (`H₀ = ℤ`), degree-1-generated Hopf algebra
over `ℤ`, and let `P(H)` denote its Lie algebra of primitive elements. We formalize:
1. Automatic degree-1 primitivity and surjectivity of `Φ : U(P(H)) → H`;
2. When `H` is `ℤ`-torsion-free, the exact kernel characterization `ker Φ = Tors_ℤ(U(P(H)))`
   and the equivalence `Bijective Φ ↔ Module.IsTorsionFree ℤ (U(P(H)))`;
3. The natural sufficient condition that `H` is `ℤ`-torsion-free and `P(H)` is `ℤ`-free
   implies `Φ : U(P(H)) → H` is a `ℤ`-algebra isomorphism;
4. Necessity of torsion-freeness via a commutative, cocommutative, `ℕ`-graded, connected,
   degree-1-generated Hopf algebra over `ℤ` not isomorphic as a `ℤ`-algebra to `U(L)`
   for any Lie algebra `L` over `ℤ`.
-/

open scoped TensorProduct

namespace OMA.S_mo_391698

/-- An element `x` of a Hopf algebra `H` over `ℤ` is primitive if `Δ(x) = x ⊗ 1 + 1 ⊗ x`. -/
def IsPrimitive (H : Type*) [Semiring H] [HopfAlgebra ℤ H] (x : H) : Prop :=
  Coalgebra.comul (R := ℤ) x = x ⊗ₜ[ℤ] (1 : H) + (1 : H) ⊗ₜ[ℤ] x

/-- Primitive elements form a `ℤ`-submodule of `H`. -/
def primitiveSubmodule (H : Type*) [Semiring H] [HopfAlgebra ℤ H] : Submodule ℤ H where
  carrier := {x : H | IsPrimitive H x}
  zero_mem' := by
    change IsPrimitive H 0
    simp [IsPrimitive]
  add_mem' {x y} hx hy := by
    change IsPrimitive H x at hx
    change IsPrimitive H y at hy
    change IsPrimitive H (x + y)
    simp only [IsPrimitive] at hx hy ⊢
    rw [map_add, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add]
    rw [add_add_add_comm]
  smul_mem' c {x} hx := by
    change IsPrimitive H x at hx
    change IsPrimitive H (c • x)
    simp only [IsPrimitive] at hx ⊢
    rw [map_smul, hx, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- The subtype of primitive elements of a Hopf algebra `H` over `ℤ`. -/
abbrev Primitives (H : Type*) [Semiring H] [HopfAlgebra ℤ H] : Type _ :=
  primitiveSubmodule H

instance (H : Type*) [Semiring H] [HopfAlgebra ℤ H] : AddCommGroup (Primitives H) :=
  Module.addCommMonoidToAddCommGroup ℤ

instance (H : Type*) [Semiring H] [HopfAlgebra ℤ H] : Bracket (Primitives H) (Primitives H) where
  bracket x y := ⟨x.1 * y.1 + (-1 : ℤ) • (y.1 * x.1), by
    have hx : IsPrimitive H x.1 := x.2
    have hy : IsPrimitive H y.1 := y.2
    change IsPrimitive H (x.1 * y.1 + (-1 : ℤ) • (y.1 * x.1))
    simp only [IsPrimitive] at hx hy ⊢
    rw [map_add, map_smul, Bialgebra.comul_mul, Bialgebra.comul_mul, hx, hy]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      smul_add, TensorProduct.smul_tmul', TensorProduct.add_tmul, TensorProduct.tmul_add]
    have hcancel : ∀ a : H ⊗[ℤ] H, a + (-1 : ℤ) • a = 0 := fun a => by
      calc a + (-1 : ℤ) • a = (1 : ℤ) • a + (-1 : ℤ) • a := by rw [one_smul]
        _ = ((1 : ℤ) + (-1 : ℤ)) • a := (add_smul (1 : ℤ) (-1 : ℤ) a).symm
        _ = 0 := by simp
    have h1 : x.1 ⊗ₜ[ℤ] y.1 + ((-1 : ℤ) • x.1) ⊗ₜ[ℤ] y.1 = 0 := by
      rw [← TensorProduct.smul_tmul']; exact hcancel _
    have h2 : y.1 ⊗ₜ[ℤ] x.1 + ((-1 : ℤ) • y.1) ⊗ₜ[ℤ] x.1 = 0 := by
      rw [← TensorProduct.smul_tmul']; exact hcancel _
    have eq1 : (x.1 * y.1) ⊗ₜ[ℤ] (1 : H) + y.1 ⊗ₜ[ℤ] x.1 +
        (x.1 ⊗ₜ[ℤ] y.1 + (1 : H) ⊗ₜ[ℤ] (x.1 * y.1)) +
        (((-1 : ℤ) • (y.1 * x.1)) ⊗ₜ[ℤ] (1 : H) + ((-1 : ℤ) • x.1) ⊗ₜ[ℤ] y.1 +
        (((-1 : ℤ) • y.1) ⊗ₜ[ℤ] x.1 + ((-1 : ℤ) • (1 : H)) ⊗ₜ[ℤ] (y.1 * x.1))) =
        ((x.1 * y.1) ⊗ₜ[ℤ] (1 : H) + ((-1 : ℤ) • (y.1 * x.1)) ⊗ₜ[ℤ] (1 : H)) +
        ((1 : H) ⊗ₜ[ℤ] (x.1 * y.1) + ((-1 : ℤ) • (1 : H)) ⊗ₜ[ℤ] (y.1 * x.1)) +
        ((x.1 ⊗ₜ[ℤ] y.1 + ((-1 : ℤ) • x.1) ⊗ₜ[ℤ] y.1) +
        (y.1 ⊗ₜ[ℤ] x.1 + ((-1 : ℤ) • y.1) ⊗ₜ[ℤ] x.1)) := by ac_rfl
    rw [eq1, h1, h2, add_zero, add_zero]
    simp only [TensorProduct.smul_tmul]⟩

instance (H : Type*) [Semiring H] [HopfAlgebra ℤ H] : LieRing (Primitives H) where
  add_lie x y z := Subtype.ext (by
    change (x.1 + y.1) * z.1 + (-1 : ℤ) • (z.1 * (x.1 + y.1)) =
      (x.1 * z.1 + (-1 : ℤ) • (z.1 * x.1)) + (y.1 * z.1 + (-1 : ℤ) • (z.1 * y.1))
    simp only [add_mul, mul_add, smul_add]
    ac_rfl)
  lie_add x y z := Subtype.ext (by
    change x.1 * (y.1 + z.1) + (-1 : ℤ) • ((y.1 + z.1) * x.1) =
      (x.1 * y.1 + (-1 : ℤ) • (y.1 * x.1)) + (x.1 * z.1 + (-1 : ℤ) • (z.1 * x.1))
    simp only [add_mul, mul_add, smul_add]
    ac_rfl)
  lie_self x := Subtype.ext (by
    change x.1 * x.1 + (-1 : ℤ) • (x.1 * x.1) = 0
    calc x.1 * x.1 + (-1 : ℤ) • (x.1 * x.1)
        = (1 : ℤ) • (x.1 * x.1) + (-1 : ℤ) • (x.1 * x.1) := by rw [one_smul]
      _ = ((1 : ℤ) + (-1 : ℤ)) • (x.1 * x.1) := (add_smul (1 : ℤ) (-1 : ℤ) _).symm
      _ = 0 := by simp)
  leibniz_lie x y z := Subtype.ext (by
    change x.1 * (y.1 * z.1 + (-1 : ℤ) • (z.1 * y.1)) +
      (-1 : ℤ) • ((y.1 * z.1 + (-1 : ℤ) • (z.1 * y.1)) * x.1) =
      (x.1 * y.1 + (-1 : ℤ) • (y.1 * x.1)) * z.1 +
      (-1 : ℤ) • (z.1 * (x.1 * y.1 + (-1 : ℤ) • (y.1 * x.1))) +
      (y.1 * (x.1 * z.1 + (-1 : ℤ) • (z.1 * x.1)) +
      (-1 : ℤ) • ((x.1 * z.1 + (-1 : ℤ) • (z.1 * x.1)) * y.1))
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul,
      neg_mul, one_mul, neg_neg, one_smul, mul_assoc]
    have hzero : ∀ a : H, a + (-1 : ℤ) • a = 0 := fun a => by
      calc a + (-1 : ℤ) • a = (1 : ℤ) • a + (-1 : ℤ) • a := by rw [one_smul]
        _ = ((1 : ℤ) + (-1 : ℤ)) • a := (add_smul (1 : ℤ) (-1 : ℤ) a).symm
        _ = 0 := by simp
    have eqR : x.1 * (y.1 * z.1) + (-1 : ℤ) • (y.1 * (x.1 * z.1)) +
        ((-1 : ℤ) • (z.1 * (x.1 * y.1)) + z.1 * (y.1 * x.1)) +
        (y.1 * (x.1 * z.1) + (-1 : ℤ) • (y.1 * (z.1 * x.1)) +
        ((-1 : ℤ) • (x.1 * (z.1 * y.1)) + z.1 * (x.1 * y.1))) =
        x.1 * (y.1 * z.1) + (-1 : ℤ) • (x.1 * (z.1 * y.1)) +
        ((-1 : ℤ) • (y.1 * (z.1 * x.1)) + z.1 * (y.1 * x.1)) +
        ((y.1 * (x.1 * z.1) + (-1 : ℤ) • (y.1 * (x.1 * z.1))) +
        (z.1 * (x.1 * y.1) + (-1 : ℤ) • (z.1 * (x.1 * y.1)))) := by ac_rfl
    rw [eqR, hzero, hzero, add_zero, add_zero])

instance (H : Type*) [Semiring H] [HopfAlgebra ℤ H] : LieAlgebra ℤ (Primitives H) where
  lie_smul c x y := Subtype.ext (by
    change x.1 * (c • y.1) + (-1 : ℤ) • ((c • y.1) * x.1) =
      c • (x.1 * y.1 + (-1 : ℤ) • (y.1 * x.1))
    rw [mul_smul_comm, smul_mul_assoc, smul_add, smul_comm])

/-- The canonical `ℤ`-algebra homomorphism `U(P(H)) → H` induced by `P(H) ↪ H`. -/
noncomputable def canonicalEnvelopingHom (H : Type*) [Semiring H] [HopfAlgebra ℤ H] :
    UniversalEnvelopingAlgebra ℤ (Primitives H) →ₐ[ℤ] H :=
  letI : Ring H := { (inferInstance : Semiring H), Module.addCommMonoidToAddCommGroup ℤ with }
  letI : LieRing H := LieRing.ofAssociativeRing
  letI : LieAlgebra ℤ H := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℤ
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        change c • x.1 = (RingHom.id ℤ c) • x.1
        rfl
      map_lie' := fun {x y} => by
        change x.1 * y.1 + (-1 : ℤ) • (y.1 * x.1) = x.1 * y.1 + (-1 : ℤ) • (y.1 * x.1)
        rfl }

/-- A Hopf algebra `H` over `ℤ` is cocommutative if `τ ∘ Δ = Δ`. -/
def IsCocommutative (H : Type*) [Semiring H] [HopfAlgebra ℤ H] : Prop :=
  ∀ x : H, TensorProduct.comm ℤ H H (Coalgebra.comul (R := ℤ) x) = Coalgebra.comul (R := ℤ) x

/-- `H` is an `ℕ`-graded, connected (`H₀ = ℤ · 1`), degree-1-generated Hopf algebra over `ℤ`. -/
structure IsGradedConnectedGenDegOne (H : Type*) [Semiring H] [HopfAlgebra ℤ H]
    (A : ℕ → Submodule ℤ H) : Prop where
  isInternal : DirectSum.IsInternal A
  mul_mem : ∀ {m n : ℕ} {x y : H}, x ∈ A m → y ∈ A n → x * y ∈ A (m + n)
  one_mem : (1 : H) ∈ A 0
  connected : ∀ x ∈ A 0, ∃ c : ℤ, x = c • (1 : H)
  comul_graded : ∀ n : ℕ, ∀ x ∈ A n,
    Coalgebra.comul (R := ℤ) x ∈ Submodule.span ℤ
      {z : H ⊗[ℤ] H | ∃ i j : ℕ, i + j = n ∧ ∃ a ∈ A i, ∃ b ∈ A j, z = a ⊗ₜ[ℤ] b}
  gen_deg_one : Algebra.adjoin ℤ (A 1 : Set H) = ⊤

theorem main :
    (∀ (H : Type) [Semiring H] [HopfAlgebra ℤ H] (A : ℕ → Submodule ℤ H),
      IsCocommutative H → IsGradedConnectedGenDegOne H A →
        (∀ x ∈ A 1, IsPrimitive H x) ∧
        Function.Surjective (canonicalEnvelopingHom H)) ∧
    (∀ (H : Type) [Semiring H] [HopfAlgebra ℤ H] (A : ℕ → Submodule ℤ H),
      IsCocommutative H → IsGradedConnectedGenDegOne H A → Module.IsTorsionFree ℤ H →
        (∀ u : UniversalEnvelopingAlgebra ℤ (Primitives H),
          canonicalEnvelopingHom H u = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ n • u = 0) ∧
        (Function.Bijective (canonicalEnvelopingHom H) ↔
          Module.IsTorsionFree ℤ (UniversalEnvelopingAlgebra ℤ (Primitives H)))) ∧
    (∀ (H : Type) [Semiring H] [HopfAlgebra ℤ H] (A : ℕ → Submodule ℤ H),
      IsCocommutative H → IsGradedConnectedGenDegOne H A →
      Module.IsTorsionFree ℤ H → Module.Free ℤ (Primitives H) →
        Function.Bijective (canonicalEnvelopingHom H)) ∧
    (∃ (H : Type) (_ : CommSemiring H) (_ : HopfAlgebra ℤ H) (A : ℕ → Submodule ℤ H),
      IsCocommutative H ∧ IsGradedConnectedGenDegOne H A ∧
        ∀ (L : Type) [LieRing L] [LieAlgebra ℤ L],
          IsEmpty (UniversalEnvelopingAlgebra ℤ L ≃ₐ[ℤ] H)) := by
  sorry

end OMA.S_mo_391698
