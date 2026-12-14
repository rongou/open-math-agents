import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Is the unit of a monoid object in an $\infty$-category unique?

Source: https://mathoverflow.net/questions/475111 (question body, unanswered).
Credit: @yhay81

The question asks whether the space of units for a non-unital monoid object in a cartesian
monoidal `∞`-category is empty or contractible, and as an auxiliary question asks about left
and right units.

We state the 1-categorical theorem for a non-unital magma / monoid object `(M, μ : M ⊗ M ⟶ M)`
in any monoidal category `(C, ⊗, 𝟙_ C)`: any left unit `η₁ : 𝟙_ C ⟶ M` (`η₁ ▷ M ≫ μ = (λ_ M).hom`)
and any right unit `η₂ : 𝟙_ C ⟶ M` (`M ◁ η₂ ≫ μ = (ρ_ M).hom`) are equal (`η₁ = η₂`). In
particular, any two two-sided units coincide.

Not stated here: `∞`-categories, the simplex category, spaces of higher-coherence unit data,
or Lurie's theorem in Higher Algebra for non-unital algebras in `∞`-categories.
-/

namespace OMA.S_mo_475111

open CategoryTheory MonoidalCategory

/-- In any monoidal category, if `(M, μ : M ⊗ M ⟶ M)` has a left unit `η₁` and a right unit
`η₂`, then `η₁ = η₂`. -/
theorem main :
    ∀ (C : Type) [SmallCategory C] [MonoidalCategory C]
      (M : C) (μ : M ⊗ M ⟶ M) (η₁ η₂ : 𝟙_ C ⟶ M),
      (η₁ ▷ M) ≫ μ = (λ_ M).hom →
      (M ◁ η₂) ≫ μ = (ρ_ M).hom →
      η₁ = η₂ := by
  sorry

end OMA.S_mo_475111
