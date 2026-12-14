import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Module categories with finitely many bricks (mo-205998)

A nonzero module $M$ over a $K$-algebra $A$ is called a **brick** (or endotrivial /
Schur module) if $\mathrm{End}_A(M) = K \cdot \mathrm{id}_M$.

We prove four core structural results addressing which module categories have
finitely many bricks up to isomorphism:
1. Every brick is indecomposable (hence representation-finite algebras are brick-finite).
2. Every $1$-dimensional $A$-module is a brick (Schur's lemma).
3. For any commutative split-local $K$-algebra $A$ with nilpotent maximal ideal
   $\mathfrak{m}$ ($A/\mathfrak{m} \cong K$, $\mathfrak{m}^r = 0$), a finite-dimensional
   $A$-module $M$ is a brick if and only if $\dim_K M = 1$, and every brick is
   isomorphic to $A/\mathfrak{m}$ (so $A$ is brick-finite with a unique brick).
4. Over any field $K$, the $3$-dimensional commutative local $K$-algebra
   $A = K[x,y]/(x^2,xy,y^2) \cong \mathrm{TrivSqZeroExt}\,K\,(K \times K)$ has a
   unique brick up to isomorphism, yet admits a $K$-indexed family of pairwise
   non-isomorphic $2$-dimensional indecomposable modules (demonstrating that
   brick-finite algebras can be representation-infinite over any infinite field).
-/

namespace OMA.S_mo_205998

/-- A nonzero $A$-module $M$ over a $K$-algebra $A$ is a brick if every $A$-linear
endomorphism of $M$ is a $K$-scalar multiple of the identity. -/
def IsBrick (K A M : Type) [Field K] [Ring A] [AddCommGroup M]
    [Module K M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ f : M →ₗ[A] M, ∃ c : K, ∀ x : M, f x = c • x

/-- A nonzero $A$-module $M$ is indecomposable if it admits no nontrivial direct sum
decomposition into $A$-submodules. -/
def IsIndecomposable (A M : Type) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ U V : Submodule A M, IsCompl U V → U = ⊥ ∨ V = ⊥

theorem main :
    (∀ (K A M : Type) [Field K] [Ring A] [AddCommGroup M] [Module K M] [Module A M],
      IsBrick K A M → IsIndecomposable A M) ∧
    (∀ (K A M : Type) [Field K] [Ring A] [Algebra K A] [AddCommGroup M]
        [Module K M] [Module A M] [IsScalarTower K A M],
      Module.finrank K M = 1 → IsBrick K A M) ∧
    (∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] (m : Ideal A),
      m ≠ ⊤ →
      (∀ a : A, ∃ c : K, a - algebraMap K A c ∈ m) →
      (∃ r : ℕ, m ^ r = ⊥) →
      IsBrick K A (A ⧸ m) ∧
      ∀ (M : Type) [AddCommGroup M] [Module K M] [Module A M]
        [IsScalarTower K A M] [Module.Finite K M],
        (IsBrick K A M ↔ Module.finrank K M = 1) ∧
        (IsBrick K A M → Nonempty (M ≃ₗ[A] A ⧸ m))) ∧
    (∀ (K : Type) [Field K],
      Module.finrank K (TrivSqZeroExt K (K × K)) = 3 ∧
      (∃ m : Ideal (TrivSqZeroExt K (K × K)),
        m ≠ ⊤ ∧
        m ^ 2 = ⊥ ∧
        ∀ a : TrivSqZeroExt K (K × K),
          ∃ c : K, a - algebraMap K (TrivSqZeroExt K (K × K)) c ∈ m) ∧
      ∃ (F : K → Type) (_ : ∀ μ, AddCommGroup (F μ)) (_ : ∀ μ, Module K (F μ))
        (_ : ∀ μ, Module (TrivSqZeroExt K (K × K)) (F μ)),
        (∀ μ, IsScalarTower K (TrivSqZeroExt K (K × K)) (F μ)) ∧
        (∀ μ, Module.finrank K (F μ) = 2) ∧
        (∀ μ, IsIndecomposable (TrivSqZeroExt K (K × K)) (F μ)) ∧
        (∀ μ ν, μ ≠ ν → ¬ Nonempty (F μ ≃ₗ[TrivSqZeroExt K (K × K)] F ν))) := by
  sorry

end OMA.S_mo_205998
