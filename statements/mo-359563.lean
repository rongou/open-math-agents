import Mathlib

/-!
# Global splitting fields of representation-infinite algebras

Source: https://mathoverflow.net/questions/359563

Let `A` be a finite-dimensional algebra over a field `k`. The field `k` is a splitting field for
an indecomposable `A`-module `M` if the local algebra `End_A(M) / rad(End_A(M))` is
one-dimensional over `k`, and `k` is a global splitting field for `A` if it is a splitting field
for every indecomposable `A`-module. The source first asks for a representation-infinite algebra
over a finite field for which the field is a global splitting field; an answer by Jeremy Rickard
shows that there is none. This motivates the follow-up question of the source, which is still
open:

**Question.** Is a field `k` algebraically closed if and only if it is a global splitting field
of some representation-infinite finite-dimensional `k`-algebra `A`?

`main` states yes. Over an algebraically closed field every finite-dimensional division algebra
is `k` itself, so every representation-infinite algebra, such as the Kronecker algebra, has `k`
as a global splitting field. The open content is the converse: a disproof is a field `k` that is
not algebraically closed together with a representation-infinite finite-dimensional `k`-algebra
all of whose finite-dimensional indecomposable modules split.

Formalization. `A` is a `k`-algebra with `FiniteDimensional k A`, and modules are
finite-dimensional, as in the source: an `A`-module `M` carries the compatible `k`-module
structure (`IsScalarTower k A M`) and `Module.Finite k M`. `M` is indecomposable if it is nonzero
and whenever two submodules are complementary one of them is zero. `End_A(M)` is the ring
`Module.End A M` and its radical is `Ideal.jacobson ⊥`, the intersection of the maximal left
ideals, which is the two-sided Jacobson radical. For an indecomposable `M` the algebra
`End_A(M)` is local and its radical does not contain the identity, so the quotient is
one-dimensional exactly when every endomorphism differs from a scalar `c • 1` with `c : k` by an
element of the radical. `A` is representation-infinite if there are infinitely many pairwise
non-isomorphic finite-dimensional indecomposable `A`-modules, encoded as an infinite family of
such modules no two of which are isomorphic. All types live in `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_359563

def IsIndecomposable (A M : Type) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule A M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

def Splits (k A M : Type) [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module A M]
    [Module k M] [IsScalarTower k A M] : Prop :=
  ∀ f : Module.End A M, ∃ c : k,
    f - c • (1 : Module.End A M) ∈ Ideal.jacobson (⊥ : Ideal (Module.End A M))

def IsGlobalSplittingField (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    [Module.Finite k M], IsIndecomposable A M → Splits k A M

def IsRepresentationInfinite (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ (ι : Type) (_ : Infinite ι) (M : ι → Type) (_ : ∀ i, AddCommGroup (M i))
    (_ : ∀ i, Module A (M i)) (_ : ∀ i, Module k (M i)) (_ : ∀ i, IsScalarTower k A (M i))
    (_ : ∀ i, Module.Finite k (M i)),
    (∀ i, IsIndecomposable A (M i)) ∧ ∀ i j, i ≠ j → IsEmpty (M i ≃ₗ[A] M j)

theorem main : ∀ (k : Type) [Field k], IsAlgClosed k ↔
    ∃ (A : Type) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A),
      IsRepresentationInfinite k A ∧ IsGlobalSplittingField k A := by
  sorry

end OMA.S_mo_359563
