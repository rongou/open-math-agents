import Mathlib

/-!
# Nonsplit extensions of Hom-orthogonal bricks

Mikhail Gorsky and Nicholas J. Williams, *A structural view of maximal green
sequences*, Lemma 3.15.
https://arxiv.org/abs/2301.08681

In the category of modules over the algebra Λ, let a short exact sequence have
brick end terms with no nonzero morphisms in either direction between them.
If the quotient map has no section, the middle term is a brick.
-/

namespace OMA.S_arxiv_2301_08681

open CategoryTheory

def IsBrick {Λ : Type*} [Ring Λ] (M : ModuleCat Λ) : Prop :=
  ¬ Limits.IsZero M ∧ ∀ f : M ⟶ M, f = 0 ∨ IsIso f

theorem main : ∀ {Λ : Type*} [Ring Λ] (S : ShortComplex (ModuleCat Λ)),
    S.ShortExact → IsBrick S.X₁ → IsBrick S.X₃ →
    (∀ f : S.X₁ ⟶ S.X₃, f = 0) →
    (∀ f : S.X₃ ⟶ S.X₁, f = 0) →
    (¬ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃) →
    IsBrick S.X₂ := by
  sorry

end OMA.S_arxiv_2301_08681
