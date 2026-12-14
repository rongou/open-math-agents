import Mathlib

/-! # Prime objects in a tensor category

Source: https://mathoverflow.net/questions/379974

We use “prime” in the tensor-irreducible (not the prime-divisor) sense of the question.
-/
namespace OMA.S_mo_379974
open CategoryTheory MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Existence of a two-sided tensor inverse, up to isomorphism. -/
def TensorUnitLike (X : C) : Prop :=
  ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)

/-- A noninvertible object with no factorization into two noninvertibles. -/
def TensorIrreducible (X : C) : Prop := ¬ TensorUnitLike X ∧
  ∀ A B : C, Nonempty (X ≅ A ⊗ B) → TensorUnitLike A ∨ TensorUnitLike B

abbrev Classes (C : Type u) [Category.{v} C] := _root_.Quotient (isIsomorphicSetoid C)
def cls (X : C) : Classes C := Quotient.mk _ X

/-- Tensor product gives the isomorphism classes a monoid structure, in which
ordinary multiplicative irreducibility detects precisely tensor-irreducible objects. -/
theorem main : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C],
    ∃ m : Monoid (Classes C),
      (cls (𝟙_ C) = 1) ∧ (∀ A B : C, cls (A ⊗ B) = cls A * cls B) ∧
      ∀ X : C, TensorIrreducible X ↔ Irreducible (cls X) := by sorry
end OMA.S_mo_379974
