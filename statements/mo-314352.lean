import Mathlib

/-!
# Artin algebras with `Ω²(S) ≅ τ(S)` for every simple module

Source: https://mathoverflow.net/questions/314352

**Question.** Let `A` be an Artin algebra with `Ω²(S) ≅ τ(S)` for each simple module `S`, where
`Ω²` is the second syzygy and `τ` the Auslander-Reiten translate. Is `A` a quasi-Frobenius
(= selfinjective) algebra?

The post notes that `Ω²(S) ≅ τ(S)` always holds over symmetric algebras, and mentions as a further
variant the same question with `ν Ω²(S) ≅ τ(S)` (`ν` the Nakayama functor); that variant is not
part of this statement. The post has no answer. `main` states the positive answer to the main
question; a disproof is an Artin algebra that is not selfinjective but has `Ω²(S) ≅ τ(S)` for
every simple module `S`.

Formalization.
* An Artin algebra is an `R`-algebra `A`, finitely generated as an `R`-module, over a commutative
  artinian ring `R`. Modules are left modules; all modules below are finitely generated.
* `IsProjectiveCover p`: `p : P → M` is onto, `P` is finitely generated projective and the kernel
  of `p` is superfluous (`N ⊔ ker p = ⊤` forces `N = ⊤`). Projective covers are unique up to
  isomorphism, so with projective covers `p₀ : P₀ → S` and `p₁ : P₁ → ker p₀`, the module
  `ker p₁` is the second syzygy `Ω²(S)`.
* `IsAlmostSplit f g` says that `0 → X → E → N → 0` (with `f : X → E`, `g : E → N`) is an
  almost split (Auslander-Reiten) sequence: it is exact, `X` and `N` are indecomposable, `E` is
  finitely generated, and `g` is right almost split, that is `g` is not a split epimorphism and
  every map `h : Y → N` from a finitely generated module that is not a split epimorphism factors
  through `g`. By the existence and uniqueness of almost split sequences over Artin algebras
  (Auslander-Reiten-Smalø, Chapter V), for an indecomposable non-projective module `N` the
  left end of the almost split sequence ending in `N` is `τ(N) = D Tr N`, and conversely the left
  end of any almost split sequence ending in `N` is isomorphic to `τ(N)`.
* For a simple projective module `S` both `Ω²(S)` and `τ(S)` are zero, so the condition holds.
  For a simple non-projective module `S`, `Ω²(S) ≅ τ(S)` says exactly that the module
  `ker p₁ = Ω²(S)` is the left end of an almost split sequence ending in `S`
  (`OmegaTwoIsTau A S`).
* Selfinjective means that `A` is injective as a left module over itself; for Artin algebras this
  is equivalent to being quasi-Frobenius and to right selfinjectivity.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_314352

/-- `p` is a projective cover: an onto map from a finitely generated projective module whose
kernel is superfluous. -/
def IsProjectiveCover {A : Type} [Ring A] {P M : Type} [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] (p : P →ₗ[A] M) : Prop :=
  Module.Projective A P ∧ Module.Finite A P ∧ Function.Surjective p ∧
    ∀ N : Submodule A P, N ⊔ LinearMap.ker p = ⊤ → N = ⊤

/-- A nonzero module that is not the direct sum of two nonzero submodules. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ N₁ N₂ : Submodule A M, IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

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

/-- `Ω²(S) ≅ τ(S)` for a non-projective module `S`: with projective covers `p₀ : P₀ → S` and
`p₁ : P₁ → ker p₀`, the second syzygy `ker p₁` is the left end of an almost split sequence
ending in `S`. -/
def OmegaTwoIsTau (A : Type) [Ring A] (S : ModuleCat.{0} A) : Prop :=
  ∃ (P₀ P₁ E : ModuleCat.{0} A) (p₀ : P₀ →ₗ[A] S) (p₁ : P₁ →ₗ[A] LinearMap.ker p₀)
    (f : LinearMap.ker p₁ →ₗ[A] E) (g : E →ₗ[A] S),
    IsProjectiveCover p₀ ∧ IsProjectiveCover p₁ ∧ IsAlmostSplit f g

/-- An Artin algebra with `Ω²(S) ≅ τ(S)` for every simple module `S` is selfinjective. -/
theorem main :
    ∀ (R A : Type) [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A] [Module.Finite R A],
      (∀ S : ModuleCat.{0} A, IsSimpleModule A S → Module.Projective A S ∨ OmegaTwoIsTau A S) →
        Module.Injective A A := by
  sorry

end OMA.S_mo_314352
