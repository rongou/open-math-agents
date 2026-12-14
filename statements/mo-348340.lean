import Mathlib

/-!
# Quiver algebras of finite representation type and finite global dimension

Source: https://mathoverflow.net/questions/348340

**Question.** Fix a connected quiver `Q`. Are there only finitely many quiver algebras `KQ/I`
(`I` an admissible ideal) up to isomorphism which have finite representation type and finite
global dimension?

In the comments the author confirms that `I` is required to be admissible (without this, the
quotients of `ℚ[x]` by the ideals of finite field extensions give infinitely many examples). The
post has no answer. The field `K` is not fixed in the post, so `main` states the positive answer
for every field `K` and every finite connected quiver `Q`; a disproof is a field and a connected
quiver with infinitely many pairwise non-isomorphic such algebras.

Formalization.
* A finite quiver `Q` with vertices `0, …, n-1` is given by the numbers `a i j` of arrows from
  `i` to `j`. It is connected when any two vertices are joined by a path in the underlying
  undirected graph, which has an edge between `x` and `y` when `a x y + a y x > 0`.
* By Gabriel's theorem the algebras `KQ/I` with `I` admissible are, up to isomorphism, exactly
  the finite dimensional `K`-algebras `A` that are basic and split (`A / J ≅ K × ⋯ × K` for the
  Jacobson radical `J`) and whose Gabriel quiver is `Q`. `HasQuiver K A a` expresses this: there
  is a complete set of nonzero orthogonal idempotents `e 0, …, e (n-1)` (the vertices) with
  `e i * A * e i ⊆ K • e i + J` and `e j * A * e i ⊆ J` for `i ≠ j`, and the number of arrows
  from `i` to `j` is `dim_K (e j * (J / J²) * e i) = dim_K (e j * J * e i) - dim_K (e j * J² * e i)`.
  (With the opposite convention for the direction of arrows the set of algebras with quiver `Q`
  becomes the set of algebras with quiver `Q^op`; since `main` quantifies over all connected
  quivers, this does not change the statement.)
* Modules are left modules. `RepFinite A` says that there are finitely many finitely generated
  indecomposable `A`-modules up to isomorphism, and finite global dimension says that there is a
  `d` such that every finitely generated module has projective dimension at most `d` (Mathlib's
  `HasProjectiveDimensionLE` in `ModuleCat A`).
* Finitely many up to isomorphism: there is a finite list `B 0, …, B (N-1)` of `K`-algebras such
  that every such `A` is isomorphic to one of them as a `K`-algebra.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_348340

open CategoryTheory

/-- The quiver with arrow numbers `a` is connected. -/
def QuiverConnected {n : ℕ} (a : Fin n → Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (fun x y => 0 < a x y + a y x) i j

/-- The `K`-subspace `e j * V * e i` of `A`. -/
def corner (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A] (e f : A)
    (V : Submodule K A) : Submodule K A :=
  V.map ((LinearMap.mulLeft K e).comp (LinearMap.mulRight K f))

/-- The Jacobson radical `J` as a `K`-subspace. -/
def radK (K A : Type) [Field K] [Ring A] [Algebra K A] : Submodule K A :=
  (Ring.jacobson A).restrictScalars K

/-- `J²` as a `K`-subspace: the span of all products of two elements of `J`. -/
def radSqK (K A : Type) [Field K] [Ring A] [Algebra K A] : Submodule K A :=
  Submodule.span K (Set.image2 (fun y z => y * z) (Ring.jacobson A : Set A)
    (Ring.jacobson A : Set A))

/-- `A` is basic and split with Gabriel quiver `a` (vertices `Fin n`, `a i j` arrows from `i` to
`j`), i.e. `A ≅ KQ/I` for an admissible ideal `I`. -/
def HasQuiver (K A : Type) [Field K] [Ring A] [Algebra K A] {n : ℕ} (a : Fin n → Fin n → ℕ) :
    Prop :=
  ∃ e : Fin n → A, (∀ i, IsIdempotentElem (e i) ∧ e i ≠ 0) ∧
    (∀ i j, i ≠ j → e i * e j = 0) ∧ ∑ i, e i = 1 ∧
    (∀ i (x : A), ∃ c : K, e i * x * e i - c • e i ∈ Ring.jacobson A) ∧
    (∀ i j, i ≠ j → ∀ x : A, e j * x * e i ∈ Ring.jacobson A) ∧
    ∀ i j, Module.finrank K (corner K (e j) (e i) (radK K A)) -
      Module.finrank K (corner K (e j) (e i) (radSqK K A)) = a i j

/-- A nonzero module that is not the direct sum of two nonzero submodules. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule A M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

/-- Finitely many finitely generated indecomposable modules up to isomorphism. -/
def RepFinite (A : Type) [Ring A] : Prop :=
  ∃ (n : ℕ) (X : Fin n → ModuleCat.{0} A), ∀ M : ModuleCat.{0} A, Module.Finite A M →
    IsIndecomposable A M → ∃ i, Nonempty (M ≃ₗ[A] X i)

/-- Every finitely generated left `A`-module has projective dimension at most `d`. -/
def GlDimLE (A : Type) [Ring A] (d : ℕ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
    HasProjectiveDimensionLE (ModuleCat.of A M) d

/-- For every field `K` and every finite connected quiver `Q`, there are only finitely many
algebras `KQ/I` (`I` admissible) of finite representation type and finite global dimension, up to
isomorphism. -/
theorem main :
    ∀ (K : Type) [Field K] (n : ℕ) (a : Fin n → Fin n → ℕ), QuiverConnected a →
      ∃ (N : ℕ) (B : Fin N → AlgCat.{0} K),
        ∀ (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A], HasQuiver K A a →
          RepFinite A → (∃ d : ℕ, GlDimLE A d) → ∃ k, Nonempty (A ≃ₐ[K] B k) := by
  sorry

end OMA.S_mo_348340
