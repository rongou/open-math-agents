import Mathlib

/-! # Order of factors for unit/counit of duals
Source: https://mathoverflow.net/questions/405646

Reversing the order by the symmetry again gives duality data satisfying the snake identities. The evaluation identity characterizing the transpose of `f` singles out precisely the same arrows `g` in the two conventions.
-/
namespace OMA.S_mo_405646
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

theorem main : ∀ {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (X D Y E : C) [ExactPairing X D] [ExactPairing Y E],
    ∃ p : ExactPairing D X, ∃ q : ExactPairing E Y,
      p.coevaluation' = η_ X D ≫ (β_ X D).hom ∧
      p.evaluation' = (β_ X D).hom ≫ ε_ X D ∧
      q.coevaluation' = η_ Y E ≫ (β_ Y E).hom ∧
      q.evaluation' = (β_ Y E).hom ≫ ε_ Y E ∧
      ∀ (f : X ⟶ Y) (g : E ⟶ D),
        ((g ⊗ₘ 𝟙 X) ≫ ε_ X D = (𝟙 E ⊗ₘ f) ≫ ε_ Y E) ↔
        ((𝟙 X ⊗ₘ g) ≫ p.evaluation' = (f ⊗ₘ 𝟙 E) ≫ q.evaluation') := by sorry
end OMA.S_mo_405646
