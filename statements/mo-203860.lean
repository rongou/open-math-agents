import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Module.Defs

/-!
# Gromov Geometric Structures and Killing Fields (`mo-203860`)

Let `M` be a smooth manifold, `F^k(M)` its `k`-th order frame bundle with structure group
`GL^k(m)`, and `σ : F^k(M) -> Z` a `GL^k(m)`-equivariant Gromov geometric structure. A
vector field `X` on `M` is a Killing field of `σ` if its `k`-th order prolongation `X_{(k)}`
on `F^k(M)` satisfies `(dσ)(X_{(k)}) = 0`, equivalently `X_{(k)}(f ∘ σ) = 0` for all
functions `f` on `Z`.

Because prolongation `X ↦ X_{(k)}` is a Lie algebra homomorphism into the Lie algebra of
`GL^k(m)`-invariant derivations on `C^∞(F^k(M))`, the Killing fields of any Gromov
geometric structure form a Lie subalgebra of the vector fields on `M`.

This file formalizes:
1. `Der_R(A)` is closed under commutator `[D₁, D₂] = D₁ ∘ D₂ - D₂ ∘ D₁` and satisfies
   antisymmetry and the Jacobi identity.
2. The kernel of any `R`-derivation is an `R`-subalgebra of `A` (closed under `0`, `1`,
   `+`, `•`, and `*`).
3. For any prolongation Lie homomorphism `prolong : X -> Der_R(A)` (`X ↦ X_{(k)}`), the
   Killing fields of `σStar : B -> A` form a Lie subalgebra of `X` (closed under `0`, `+`,
   `•`, `-`, and `br`).
4. For a `G`-action (modeling `GL^k(m)`) on `A` and `B` with `G`-equivariant `σStar`,
   `G`-invariant derivations are closed under commutator, and annihilation of `σStar f`
   propagates to the entire `G`-orbit `σStar (actB g f)`.
-/

namespace OMA.S_mo_203860

/-- An `R`-linear derivation on an `R`-algebra `A`. -/
def IsDerivation (R : Type) {A : Type} [CommRing R] [Ring A] [Module R A]
    (D : A → A) : Prop :=
  (∀ u v : A, D (u + v) = D u + D v) ∧
  (∀ c : R, ∀ u : A, D (c • u) = c • D u) ∧
  (∀ u v : A, D (u * v) = D u * v + u * D v)

/-- Commutator bracket `[D₁, D₂](u) = D₁(D₂ u) - D₂(D₁ u)` of endomorphisms of `A`. -/
def commBracket {A : Type} [AddCommGroup A] (D₁ D₂ : A → A) : A → A :=
  fun u => D₁ (D₂ u) - D₂ (D₁ u)

/-- A prolongation Lie algebra homomorphism `prolong : X -> Der_R(A)` (`X ↦ X_{(k)}`). -/
def IsProlongationHom (R : Type) {X A : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [Ring A] [Module R A] (br : X → X → X) (prolong : X → A → A) : Prop :=
  (∀ x : X, IsDerivation R (prolong x)) ∧
  (∀ x y : X, ∀ u : A, prolong (x + y) u = prolong x u + prolong y u) ∧
  (∀ c : R, ∀ x : X, ∀ u : A, prolong (c • x) u = c • prolong x u) ∧
  (∀ x y : X, ∀ u : A, prolong (br x y) u = commBracket (prolong x) (prolong y) u)

/-- Killing field predicate for a Gromov geometric structure with pullback `σStar : B -> A`:
`X_{(k)}(σStar f) = 0` for all `f : B`. -/
def IsKillingField {X A B : Type} [Ring A]
    (prolong : X → A → A) (σStar : B → A) (x : X) : Prop :=
  ∀ f : B, prolong x (σStar f) = 0

/-- `G`-invariance of a derivation `D : A -> A` with respect to an action `actA : G -> A -> A`. -/
def IsGInvariant {G A : Type} (actA : G → A → A) (D : A → A) : Prop :=
  ∀ g : G, ∀ u : A, D (actA g u) = actA g (D u)

/-- Main theorem: derivations form a Lie algebra, the Killing fields of any Gromov geometric
structure `σ` form a Lie subalgebra of `X`, and `GL^k`-invariance of prolonged fields
propagates the Killing condition along `GL^k`-orbits. -/
theorem main :
    ∀ {R A B X G : Type} [CommRing R] [Ring A] [Module R A]
      [AddCommGroup X] [Module R X]
      (br : X → X → X) (prolong : X → A → A) (σStar : B → A)
      (actA : G → A → A) (actB : G → B → B),
    IsProlongationHom R br prolong →
    (∀ g : G, ∀ u v : A, actA g (u + v) = actA g u + actA g v) →
    (∀ g : G, ∀ f : B, σStar (actB g f) = actA g (σStar f)) →
    -- (1) Commutator of derivations is a derivation, with antisymmetry and Jacobi identity
    ((∀ D₁ D₂ : A → A, IsDerivation R D₁ → IsDerivation R D₂ →
        IsDerivation R (commBracket D₁ D₂)) ∧
     (∀ D : A → A, ∀ u : A, commBracket D D u = 0) ∧
     (∀ D₁ D₂ D₃ : A → A, IsDerivation R D₁ → IsDerivation R D₂ → IsDerivation R D₃ →
        ∀ u : A,
          commBracket D₁ (commBracket D₂ D₃) u +
          commBracket D₂ (commBracket D₃ D₁) u +
          commBracket D₃ (commBracket D₁ D₂) u = 0)) ∧
    -- (2) Kernel of a derivation is a subalgebra (closed under 0, 1, +, •, *)
    (∀ D : A → A, IsDerivation R D →
      D 0 = 0 ∧ D 1 = 0 ∧
      (∀ u v : A, D u = 0 → D v = 0 → D (u + v) = 0 ∧ D (u * v) = 0) ∧
      (∀ c : R, ∀ u : A, D u = 0 → D (c • u) = 0)) ∧
    -- (3) Killing fields of a Gromov geometric structure form a Lie subalgebra of X
    (IsKillingField prolong σStar 0 ∧
     (∀ x y : X, IsKillingField prolong σStar x → IsKillingField prolong σStar y →
        IsKillingField prolong σStar (x + y)) ∧
     (∀ c : R, ∀ x : X, IsKillingField prolong σStar x →
        IsKillingField prolong σStar (c • x)) ∧
     (∀ x : X, IsKillingField prolong σStar x →
        IsKillingField prolong σStar (-x)) ∧
     (∀ x y : X, IsKillingField prolong σStar x → IsKillingField prolong σStar y →
        IsKillingField prolong σStar (br x y))) ∧
    -- (4) G-invariance closure under commutator and orbit propagation along σStar
    ((∀ D₁ D₂ : A → A, IsGInvariant actA D₁ → IsGInvariant actA D₂ →
        IsGInvariant actA (commBracket D₁ D₂)) ∧
     (∀ D : A → A, IsGInvariant actA D →
        ∀ f : B, D (σStar f) = 0 → ∀ g : G, D (σStar (actB g f)) = 0)) := by
  sorry

end OMA.S_mo_203860
