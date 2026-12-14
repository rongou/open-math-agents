import Mathlib

/-!
# Representation-finiteness and vanishing of `τ⁻ⁿ(A)`

Source: https://mathoverflow.net/questions/423819

**Question.** Let `A = KQ/I` be a quiver algebra with acyclic quiver `Q` (and admissible ideal `I`)
over a field `K`, and let `τ` be the Auslander-Reiten translate of `A`. Is `A`
representation-finite if and only if `τ⁻ⁿ(A) = 0` for some `n ≥ 1`?

The post notes that this is true when `A` is hereditary, or more generally when `A` has a
postprojective component, and has no answer. `main` states the positive answer; a disproof is an
algebra of this kind for which the equivalence fails.

Formalization.
* Modules are left modules; `RepFinite A` says that there are finitely many finitely generated
  indecomposable `A`-modules up to isomorphism.
* `IsAcyclicQuiverAlgebra K A`: `A` is finite dimensional and has a complete set of nonzero
  orthogonal idempotents `e 0, …, e (m-1)` (summing to `1`) with `e i * A * e i = K • e i` and
  `e j * A * e i = 0` for `j < i`. These are exactly the algebras `KQ/I` with `Q` acyclic and `I`
  admissible: for such `KQ/I` take the trivial paths in a topological order of `Q`; conversely the
  conditions make `J = ⨁_{i < j} e j * A * e i` a nilpotent ideal with `A/J ≅ K^m`, so `A` is
  basic and split with Jacobson radical `J`, and its Gabriel quiver only has arrows between
  idempotents `e i`, `e j` with `i < j`, so it is acyclic.
* `IsAlmostSplit f g` says that `0 → X → E → N → 0` is an almost split (Auslander-Reiten)
  sequence of finitely generated modules: exact, `X` and `N` indecomposable, and `g` right almost
  split (not a split epimorphism, and every map from a finitely generated module to `N` that is
  not a split epimorphism factors through `g`). For an indecomposable non-injective module `X`
  the right end of the almost split sequence starting in `X` is `τ⁻¹(X) = Tr D X`, and `τ⁻¹`
  vanishes on injective modules (Auslander-Reiten-Smalø, Chapter V).
* `TauInvVanishes A n X` says `τ⁻ⁿ(X) = 0` for an indecomposable module `X`: either `n > 0` and
  `X` is injective, or `n > 0` and `τ⁻¹(X)` (the right end of an almost split sequence starting
  in `X`) satisfies `τ^{-(n-1)}(τ⁻¹(X)) = 0`. Since `τ⁻¹` is additive and every finitely
  generated indecomposable projective module is a direct summand of `A`, `τ⁻ⁿ(A) = 0` holds
  exactly when `TauInvVanishes A n P` holds for every finitely generated indecomposable
  projective module `P`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_423819

/-- `A` is a quiver algebra `KQ/I` with `Q` acyclic: a complete set of nonzero orthogonal
idempotents with `e i * A * e i = K • e i` and `e j * A * e i = 0` for `j < i`. -/
def IsAcyclicQuiverAlgebra (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  FiniteDimensional K A ∧
    ∃ (m : ℕ) (e : Fin m → A), (∀ i, IsIdempotentElem (e i) ∧ e i ≠ 0) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧ ∑ i, e i = 1 ∧
      (∀ i (a : A), ∃ c : K, e i * a * e i = c • e i) ∧
      ∀ i j, j < i → ∀ a : A, e j * a * e i = 0

/-- A nonzero module that is not the direct sum of two nonzero submodules. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule A M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

/-- Finitely many finitely generated indecomposable modules up to isomorphism. -/
def RepFinite (A : Type) [Ring A] : Prop :=
  ∃ (n : ℕ) (X : Fin n → ModuleCat.{0} A), ∀ M : ModuleCat.{0} A, Module.Finite A M →
    IsIndecomposable A M → ∃ i, Nonempty (M ≃ₗ[A] X i)

/-- `g` is a split epimorphism: it has a right inverse. -/
def IsSplitEpi {A : Type} [Ring A] {E N : Type} [AddCommGroup E] [Module A E] [AddCommGroup N]
    [Module A N] (g : E →ₗ[A] N) : Prop :=
  ∃ s : N →ₗ[A] E, g.comp s = LinearMap.id

/-- `g` is right almost split in the category of finitely generated modules. -/
def IsRightAlmostSplit {A : Type} [Ring A] {E N : Type} [AddCommGroup E] [Module A E]
    [AddCommGroup N] [Module A N] (g : E →ₗ[A] N) : Prop :=
  ¬ IsSplitEpi g ∧
    ∀ (Y : Type) [AddCommGroup Y] [Module A Y] [Module.Finite A Y] (h : Y →ₗ[A] N),
      ¬ IsSplitEpi h → ∃ t : Y →ₗ[A] E, g.comp t = h

/-- `0 → X → E → N → 0` is an almost split sequence of finitely generated modules. -/
def IsAlmostSplit {A : Type} [Ring A] {X E N : Type} [AddCommGroup X] [Module A X]
    [AddCommGroup E] [Module A E] [AddCommGroup N] [Module A N] (f : X →ₗ[A] E)
    (g : E →ₗ[A] N) : Prop :=
  Function.Injective f ∧ LinearMap.range f = LinearMap.ker g ∧ Function.Surjective g ∧
    Module.Finite A E ∧ IsIndecomposable A X ∧ IsIndecomposable A N ∧ IsRightAlmostSplit g

/-- `τ⁻ⁿ(X) = 0` for an indecomposable module `X`. -/
def TauInvVanishes (A : Type) [Ring A] : ℕ → ModuleCat.{0} A → Prop
  | 0, _ => False
  | n + 1, X => Module.Injective A X ∨
      ∃ (E N : ModuleCat.{0} A) (f : X →ₗ[A] E) (g : E →ₗ[A] N),
        IsAlmostSplit f g ∧ TauInvVanishes A n N

/-- A quiver algebra with acyclic quiver is representation-finite if and only if `τ⁻ⁿ(A) = 0`
for some `n ≥ 1`. -/
theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A], IsAcyclicQuiverAlgebra K A →
      (RepFinite A ↔ ∃ n : ℕ, 1 ≤ n ∧ ∀ P : ModuleCat.{0} A, Module.Projective A P →
        Module.Finite A P → IsIndecomposable A P → TauInvVanishes A n P) := by
  sorry

end OMA.S_mo_423819
