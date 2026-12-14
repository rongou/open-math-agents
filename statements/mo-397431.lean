import Mathlib.RingTheory.Derivation.Lie
import Mathlib.LinearAlgebra.TensorProduct.Basic

open scoped TensorProduct

namespace OMA.S_mo_397431

universe u

/-- A left `D`-module structure on an `A`-module `M` over a commutative `k`-algebra `A`,
equivalently a flat `k`-connection along the tangent Lie-Rinehart algebra `Derivation k A A`. -/
structure LeftDModule (k A M : Type*) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] where
  act : Derivation k A A → M → M
  act_add_left : ∀ D₁ D₂ m, act (D₁ + D₂) m = act D₁ m + act D₂ m
  act_smul_left : ∀ (a : A) (D : Derivation k A A) (m : M), act (a • D) m = a • act D m
  act_add_right : ∀ D m₁ m₂, act D (m₁ + m₂) = act D m₁ + act D m₂
  leibniz : ∀ (D : Derivation k A A) (a : A) (m : M), act D (a • m) = D a • m + a • act D m
  flat : ∀ (D₁ D₂ : Derivation k A A) (m : M),
    act ⁅D₁, D₂⁆ m = act D₁ (act D₂ m) - act D₂ (act D₁ m)

/-- A morphism of left `D`-modules: an `A`-linear map commuting with the action of derivations. -/
structure DModuleHom {k A M N : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (dM : LeftDModule k A M) (dN : LeftDModule k A N) extends M →ₗ[A] N where
  map_act : ∀ (D : Derivation k A A) (m : M), toLinearMap (dM.act D m) = dN.act D (toLinearMap m)

/-- An isomorphism of left `D`-modules: an `A`-linear equivalence commuting with derivations. -/
structure DModuleIso {k A M N : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (dM : LeftDModule k A M) (dN : LeftDModule k A N) extends M ≃ₗ[A] N where
  map_act : ∀ (D : Derivation k A A) (m : M), toLinearEquiv (dM.act D m) = dN.act D (toLinearEquiv m)

/-- Predicate asserting that `dT` is the Leibniz tensor product `D`-module structure on `M ⊗[A] N`. -/
def IsLeibnizTensor {k A M N : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (dM : LeftDModule k A M) (dN : LeftDModule k A N)
    (dT : LeftDModule k A (M ⊗[A] N)) : Prop :=
  ∀ (D : Derivation k A A) (m : M) (n : N),
    dT.act D (m ⊗ₜ[A] n) = dM.act D m ⊗ₜ[A] n + m ⊗ₜ[A] dN.act D n

/-- Predicate asserting that `dH` is the commutator/adjoint internal hom `D`-module structure on
`N →ₗ[A] P`, with `(D • f)(n) = D • f(n) - f(D • n)`. -/
def IsInternalHom {k A N P : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (dN : LeftDModule k A N) (dP : LeftDModule k A P)
    (dH : LeftDModule k A (N →ₗ[A] P)) : Prop :=
  ∀ (D : Derivation k A A) (f : N →ₗ[A] P) (n : N),
    dH.act D f n = dP.act D (f n) - f (dN.act D n)

/-- Predicate asserting that `dO` is the canonical unit left `D`-module structure on `A`. -/
def IsUnitDModule {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (dO : LeftDModule k A A) : Prop :=
  ∀ (D : Derivation k A A) (a : A), dO.act D a = D a

/--
MO 397431 (Tensor-hom adjunction for D-modules):
For left `D`-modules over a commutative `k`-algebra `A` (modeling `O_X` on a smooth scheme):
1. Every pair `(dM, dN)` admits a unique Leibniz tensor product left `D`-module structure on
   `M ⊗[A] N`, and every pair `(dN, dP)` admits a unique commutator/adjoint internal hom left
   `D`-module structure on `N →ₗ[A] P` (with no `ω_X^∨` twist).
2. Tensor-hom adjunction: for any Leibniz tensor `dT` on `M ⊗[A] N` and internal hom `dH` on
   `N →ₗ[A] P`, `TensorProduct.curry` restricts to a bijection between `D`-module morphisms
   `M ⊗[A] N → P` and `D`-module morphisms `M → (N →ₗ[A] P)`.
3. Horizontal sections and unit identification: for the unit left `D`-module `dO` on `A`,
   `DModuleHom dO dH` is canonically in bijection with `DModuleHom dN dP` (via evaluation at `1`),
   and the internal hom from `dO` to `dP` is isomorphic as a left `D`-module to `dP`.
4. Uniqueness of the right adjoint and refutation of the `ω_X^∨` twist: any left `D`-module `dH'`
   naturally representing `M ↦ DModuleHom (M ⊗[A] N) P` is isomorphic as a left `D`-module to `dH`;
   in particular, twisting the internal hom by any non-trivial left `D`-module `dL` (not isomorphic
   to `dO`, such as `ω_X^∨` when `ω_X^∨ ≇ O_X`) yields an object not isomorphic to `dH` at `(dO, dO)`.
-/
theorem main :
    ∀ (k A : Type u) [CommRing k] [CommRing A] [Algebra k A],
    (∀ (M N : Type u) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
        (dM : LeftDModule k A M) (dN : LeftDModule k A N),
        ∃! dT : LeftDModule k A (M ⊗[A] N), IsLeibnizTensor dM dN dT) ∧
    (∀ (N P : Type u) [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
        (dN : LeftDModule k A N) (dP : LeftDModule k A P),
        ∃! dH : LeftDModule k A (N →ₗ[A] P), IsInternalHom dN dP dH) ∧
    (∀ (M N P : Type u) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
        [AddCommGroup P] [Module A P]
        (dM : LeftDModule k A M) (dN : LeftDModule k A N) (dP : LeftDModule k A P)
        (dT : LeftDModule k A (M ⊗[A] N)) (dH : LeftDModule k A (N →ₗ[A] P)),
        IsLeibnizTensor dM dN dT → IsInternalHom dN dP dH →
        ∀ (α : M ⊗[A] N →ₗ[A] P),
          (∀ D x, α (dT.act D x) = dP.act D (α x)) ↔
          (∀ D m, TensorProduct.curry α (dM.act D m) = dH.act D (TensorProduct.curry α m))) ∧
    (∃! dO : LeftDModule k A A, IsUnitDModule dO) ∧
    (∀ (N P : Type u) [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
        (dO : LeftDModule k A A) (dN : LeftDModule k A N) (dP : LeftDModule k A P)
        (dH : LeftDModule k A (N →ₗ[A] P)),
        IsUnitDModule dO → IsInternalHom dN dP dH →
        Nonempty (DModuleHom dO dH ≃ DModuleHom dN dP)) ∧
    (∀ (P : Type u) [AddCommGroup P] [Module A P]
        (dO : LeftDModule k A A) (dP : LeftDModule k A P)
        (dH : LeftDModule k A (A →ₗ[A] P)),
        IsUnitDModule dO → IsInternalHom dO dP dH →
        Nonempty (DModuleIso dH dP)) ∧
    (∀ (N P H' : Type u) [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
        [AddCommGroup H'] [Module A H']
        (dN : LeftDModule k A N) (dP : LeftDModule k A P)
        (dH : LeftDModule k A (N →ₗ[A] P)) (dH' : LeftDModule k A H'),
        IsInternalHom dN dP dH →
        (∃ Φ : ∀ (M : Type u) [AddCommGroup M] [Module A M]
              (dM : LeftDModule k A M) (dT : LeftDModule k A (M ⊗[A] N)),
              IsLeibnizTensor dM dN dT → (DModuleHom dT dP ≃ DModuleHom dM dH'),
          ∀ (M₁ M₂ : Type u) [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
              (dM₁ : LeftDModule k A M₁) (dM₂ : LeftDModule k A M₂)
              (dT₁ : LeftDModule k A (M₁ ⊗[A] N)) (dT₂ : LeftDModule k A (M₂ ⊗[A] N))
              (hT₁ : IsLeibnizTensor dM₁ dN dT₁) (hT₂ : IsLeibnizTensor dM₂ dN dT₂)
              (f : DModuleHom dM₁ dM₂) (α₁ : DModuleHom dT₁ dP) (α₂ : DModuleHom dT₂ dP),
              (∀ m₁ n, α₁.toLinearMap (m₁ ⊗ₜ[A] n) = α₂.toLinearMap (f.toLinearMap m₁ ⊗ₜ[A] n)) →
              ∀ m₁, (Φ M₁ dM₁ dT₁ hT₁ α₁).toLinearMap m₁ =
                (Φ M₂ dM₂ dT₂ hT₂ α₂).toLinearMap (f.toLinearMap m₁)) →
        Nonempty (DModuleIso dH' dH)) ∧
    (∀ (L : Type u) [AddCommGroup L] [Module A L]
        (dO : LeftDModule k A A) (dL : LeftDModule k A L)
        (dH : LeftDModule k A (A →ₗ[A] A))
        (dLH : LeftDModule k A (L ⊗[A] (A →ₗ[A] A))),
        IsUnitDModule dO → IsInternalHom dO dO dH → IsLeibnizTensor dL dH dLH →
        IsEmpty (DModuleIso dL dO) → IsEmpty (DModuleIso dLH dH)) := by
  sorry

end OMA.S_mo_397431
