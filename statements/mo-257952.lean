import Mathlib

/-!
# Representation-finiteness of `End_A(A ⊕ M)` when `M` has self-extensions

Source: https://mathoverflow.net/questions/257952

**Question.** Let `A` be a non-local selfinjective connected quiver algebra and let `M` be an
indecomposable `A`-module with `Ext¹_A(M, M) ≠ 0`. Can `B = End_A(A ⊕ M)` be
representation-finite? The post adds that the answer is no when `A` is additionally symmetric.

The post has no answer. `main` states that the answer is no in general: `B` is never
representation-finite. A disproof is an algebra `A` and a module `M` as above with `B`
representation-finite.

Formalization.
* `A` is a finite dimensional algebra over a field `K`. A quiver algebra `KQ/I` (`I` admissible)
  is the same as a finite dimensional algebra that is basic and split, i.e. `A / J ≅ K × ⋯ × K`
  for the Jacobson radical `J` (Gabriel). `IsQuiverAlgebra K A` expresses this by a complete set
  of nonzero orthogonal idempotents `e 0, …, e (m-1)` with `e i * A * e i ⊆ K • e i + J` and
  `e j * A * e i ⊆ J` for `i ≠ j`.
* Connected means that `0` and `1` are the only central idempotents of `A` (and `A ≠ 0`); for a
  quiver algebra this says that its quiver is connected. Non-local is `¬ IsLocalRing A`, and
  selfinjective means that `A` is injective as a left module over itself.
* Modules are left modules. `M` is finitely generated and indecomposable, and
  `Ext¹_A(M, M) ≠ 0` means that there is a non-split short exact sequence `0 → M → E → M → 0`.
* `B = Module.End A (A × M)`, the endomorphism ring of the left module `A ⊕ M`.
  `RepFinite B` says that there are finitely many finitely generated indecomposable `B`-modules
  up to isomorphism (this does not depend on the side, by duality over the field `K`).
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_257952

/-- `A` is a quiver algebra `KQ/I`, i.e. finite dimensional, basic and split: a complete set of
nonzero orthogonal idempotents with `e i * A * e i ⊆ K • e i + J` and `e j * A * e i ⊆ J` for
`i ≠ j`. -/
def IsQuiverAlgebra (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  FiniteDimensional K A ∧
    ∃ (m : ℕ) (e : Fin m → A), (∀ i, IsIdempotentElem (e i) ∧ e i ≠ 0) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧ ∑ i, e i = 1 ∧
      (∀ i (a : A), ∃ c : K, e i * a * e i - c • e i ∈ Ring.jacobson A) ∧
      ∀ i j, i ≠ j → ∀ a : A, e j * a * e i ∈ Ring.jacobson A

/-- `A` is connected: it is nonzero and `0`, `1` are its only central idempotents. -/
def IsConnected (A : Type) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ c : A, IsIdempotentElem c → (∀ a : A, c * a = a * c) → c = 0 ∨ c = 1

/-- A nonzero module that is not the direct sum of two nonzero submodules. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule A M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

/-- `Ext¹(M, M) ≠ 0`: there is a non-split short exact sequence `0 → M → E → M → 0`. -/
def HasSelfExtension (A : Type) [Ring A] (M : ModuleCat.{0} A) : Prop :=
  ∃ (E : ModuleCat.{0} A) (f : M →ₗ[A] E) (g : E →ₗ[A] M), Function.Injective f ∧
    LinearMap.range f = LinearMap.ker g ∧ Function.Surjective g ∧
      ¬ ∃ s : M →ₗ[A] E, g.comp s = LinearMap.id

/-- Finitely many finitely generated indecomposable modules up to isomorphism. -/
def RepFinite (B : Type) [Ring B] : Prop :=
  ∃ (n : ℕ) (X : Fin n → ModuleCat.{0} B), ∀ N : ModuleCat.{0} B, Module.Finite B N →
    IsIndecomposable B N → ∃ i, Nonempty (N ≃ₗ[B] X i)

/-- For a non-local selfinjective connected quiver algebra `A` and an indecomposable module `M`
with `Ext¹(M, M) ≠ 0`, the algebra `End_A(A ⊕ M)` is representation-infinite. -/
theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A], IsQuiverAlgebra K A → IsConnected A →
      ¬ IsLocalRing A → Module.Injective A A →
        ∀ M : ModuleCat.{0} A, Module.Finite A M → IsIndecomposable A M → HasSelfExtension A M →
          ¬ RepFinite (Module.End A (A × M)) := by
  sorry

end OMA.S_mo_257952
