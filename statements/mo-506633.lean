import Mathlib

/-!
# MathOverflow 506633

Source: https://mathoverflow.net/questions/506633

Let `A` be a finite-dimensional algebra over a field `K`, with Cartan
matrix `C`. Assume `A` has a simple-preserving duality and has finite
global dimension (so `C` is an invertible symmetric matrix). Is `C`
positive definite?
-/

open CategoryTheory ModuleCat Matrix Module

namespace OMA.S_mo_506633

variable {A : Type} [Ring A]

/-- An epimorphism is essential when a morphism is an epimorphism as soon as
its composite with it is an epimorphism. -/
def IsEssentialEpi {X Y : ModuleCat.{0} A} (f : X ⟶ Y) : Prop :=
  Epi f ∧ ∀ {Z : ModuleCat.{0} A} (g : Z ⟶ X), Epi (g ≫ f) → Epi g

/-- A projective cover of a module is a projective module equipped with an
essential epimorphism onto it. -/
def IsProjectiveCover {P S : ModuleCat.{0} A} (π : P ⟶ S) : Prop :=
  Projective P ∧ IsEssentialEpi π

/-- A simple-preserving duality is a contravariant equivalence of the module
category that sends simple modules to simple modules. -/
structure SimplePreservingDuality (K A : Type) [Field K] [Ring A] [Algebra K A] where
  D : ModuleCat.{0} A ⥤ (ModuleCat.{0} A)ᵒᵖ
  is_equivalence : D.IsEquivalence
  preserves_simple : ∀ (M : ModuleCat.{0} A), Simple M → Simple (D.obj M).unop

/-- Finite global dimension: a uniform bound on the projective dimension of
every finitely generated left module. -/
def HasFiniteGlobalDimension (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ n : ℕ, ∀ (M : ModuleCat.{0} A), Module.Finite K M → HasProjectiveDimensionLE M n

/-- The Cartan matrix relative to a complete family of simples and chosen
projective covers, with entries the `K`-dimension of `Hom(P i, S j)`.
When `K` is a splitting field this is the usual composition-multiplicity
Cartan matrix; in general it is a positive-integer multiple of it on each
column, which does not affect positive-definiteness. -/
noncomputable def cartanMatrix {K A ι : Type} [Field K] [Ring A] [Algebra K A]
    [Fintype ι] [DecidableEq ι]
    (S P : ι → ModuleCat.{0} A) : Matrix ι ι ℝ :=
  fun i j => (finrank K (P i ⟶ S j) : ℝ)

theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      HasFiniteGlobalDimension K A →
      Nonempty (SimplePreservingDuality K A) →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (S P : ι → ModuleCat.{0} A) (π : ∀ i, P i ⟶ S i),
        (∀ i, Simple (S i)) →
        (Pairwise fun i j => IsEmpty (S i ≅ S j)) →
        (∀ (M : ModuleCat.{0} A), Simple M → ∃ i, Nonempty (M ≅ S i)) →
        (∀ i, IsProjectiveCover (π i)) →
        (cartanMatrix (K := K) S P).PosDef := by
  sorry

end OMA.S_mo_506633
