import Mathlib

/-!
# Almost split sequences for symmetric algebras

Source: https://mathoverflow.net/questions/448422
Asked by sola.
Settled by Dave Benson: https://mathoverflow.net/questions/448422#comment1158761_448422

For a nonprojective indecomposable right module X over a symmetric algebra over an
algebraically closed field, choose projective covers of X and its first syzygy.
Pull back the second cover along a representative of a generator of the socle
of stable Hom from X to its first syzygy. Is the resulting short exact
sequence ending at X almost split?

The opening sentence uses the finite-dimensional representation-theoretic
meaning of symmetric algebra, as in Benson's reference in the first comment.
Symmetry is expressed by a symmetrizing trace, and the right modules in the
opening paragraph and in the almost split property are finitely generated.
Right A-modules are represented by left modules over the opposite ring.
The sentence beginning with the projective cover of Ω(X), and its following
exact sequence, specify Ω(X) as the target of p. The displayed Ω(M) is read
as Ω(X). Both syzygies are the kernels of the indicated projective covers.
A projective cover is a surjection from a projective with superfluous kernel.

The sentence choosing ξ is read using the socle for precomposition by
endomorphisms of X, as in Benson's comment identifying it with the simple
socle of the dual of the stable endomorphism ring. The action factors through
the stable endomorphism ring, so its submodules can be taken over the ordinary
endomorphism ring acting by precomposition. Every representative of the
specified stable class can be used in the pullback.

In the question's last sentence, an almost split sequence is a short exact
sequence whose first map is left almost split and whose second map is right
almost split, with both factorization tests over finitely generated modules.

Numerical controls used the models 𝔽₂[t]/(tⁿ) for n = 2, 3, 4 and all six
nonprojective indecomposable cyclic modules. For each, the calculation checked
the stable socle generator and pullback exactness. For cyclic test modules of
every length from 1 through n, it compared the maps that factor through the
pullback arrows with the nonsections and nonretractions, respectively. All
64 tests in each direction agreed. These computations used a finite field.
-/

namespace OMA.S_mo_448422

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u

def IsSymmetricAlgebra (k A : Type u) [Field k] [Ring A] [Algebra k A] : Prop :=
  Module.Finite k A ∧
    ∃ τ : A →ₗ[k] k, (∀ a b : A, τ (a * b) = τ (b * a)) ∧
      ∀ a : A, (∀ b : A, τ (a * b) = 0) → a = 0

section Modules

variable {R : Type u} [Ring R]

def IsProjectiveCover {P Y : ModuleCat.{u} R} (p : P ⟶ Y) : Prop :=
  Projective P ∧ Epi p ∧
    ∀ S : Submodule R P, S ⊔ p.hom.ker = ⊤ → S = ⊤

def projectiveMaps (X Y : ModuleCat.{u} R) : Submodule (End X)ᵐᵒᵖ (X ⟶ Y) where
  carrier := {f | ∃ (Q : ModuleCat.{u} R) (_ : Projective Q)
    (a : X ⟶ Q) (b : Q ⟶ Y), a ≫ b = f}
  zero_mem' := ⟨0, inferInstance, 0, 0, by simp⟩
  add_mem' := by
    rintro f g ⟨Q, hQ, a, b, rfl⟩ ⟨T, hT, c, d, rfl⟩
    refine ⟨Q ⊞ T, inferInstance, a ≫ biprod.inl + c ≫ biprod.inr,
      biprod.desc b d, ?_⟩
    simp [Preadditive.add_comp, Category.assoc]
  smul_mem' := by
    rintro e f ⟨Q, hQ, a, b, rfl⟩
    exact ⟨Q, hQ, e.unop ≫ a, b, Category.assoc _ _ _⟩

abbrev StableHom (X Y : ModuleCat.{u} R) :=
  (X ⟶ Y) ⧸ projectiveMaps X Y

def GeneratesStableSocle {X Y : ModuleCat.{u} R} (f : X ⟶ Y) : Prop :=
  Submodule.span (End X)ᵐᵒᵖ {(projectiveMaps X Y).mkQ f} =
    sSup {S : Submodule (End X)ᵐᵒᵖ (StableHom X Y) | IsAtom S}

def IsAlmostSplit (S : ShortComplex (ModuleCat.{u} R)) : Prop :=
  S.ShortExact ∧
    (¬ IsSplitMono S.f) ∧
    (∀ (Y : ModuleCat.{u} R), Module.Finite R Y →
      ∀ a : S.X₁ ⟶ Y, (¬ IsSplitMono a) → ∃ b : S.X₂ ⟶ Y, S.f ≫ b = a) ∧
    (¬ IsSplitEpi S.g) ∧
    (∀ (Y : ModuleCat.{u} R), Module.Finite R Y →
      ∀ a : Y ⟶ S.X₃, (¬ IsSplitEpi a) → ∃ b : Y ⟶ S.X₂, b ≫ S.g = a)

noncomputable def pullbackSequence {P X Y : ModuleCat.{u} R}
    (p : P ⟶ Y) (f : X ⟶ Y) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (pullback.lift (kernel.ι p) (0 : kernel p ⟶ X) (by simp))
    (pullback.snd p f) (pullback.lift_snd _ _ _)

end Modules

theorem main :
    ∀ (k A : Type u) [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    (hA : IsSymmetricAlgebra k A)
    (X P₀ : ModuleCat.{u} Aᵐᵒᵖ)
    [Module.Finite Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ P₀]
    (hX : Indecomposable X) (hXproj : ¬ Projective X)
    (q : P₀ ⟶ X) (hq : IsProjectiveCover q)
    (P : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ P]
    (p : P ⟶ kernel q) (hp : IsProjectiveCover p)
    (ξ : X ⟶ kernel q) (hξ : GeneratesStableSocle ξ),
    IsAlmostSplit (pullbackSequence p ξ) := by
  sorry

end OMA.S_mo_448422
