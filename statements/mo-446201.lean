import Mathlib

namespace OMA.S_mo_446201

/-- There exists a finite-dimensional supercommutative `ℚ`-algebra `A = A₀ ⊕ A₁`
whose bosonic reduction `A / ⟨A₁⟩` is isomorphic to `ℚ` (hence smooth),
yet `A` is not isomorphic as a `ℚ`-module to any exterior algebra `⋀(ℚ^r)`
(hence `Spec A` is not a smooth superscheme over `ℚ`). -/
theorem main :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (A₀ A₁ : Submodule ℚ A),
      A₀ ⊔ A₁ = ⊤ ∧
      A₀ ⊓ A₁ = ⊥ ∧
      (1 : A) ∈ A₀ ∧
      (∀ x ∈ A₀, ∀ y ∈ A₀, x * y ∈ A₀) ∧
      (∀ x ∈ A₀, ∀ y ∈ A₁, x * y ∈ A₁) ∧
      (∀ x ∈ A₁, ∀ y ∈ A₀, x * y ∈ A₁) ∧
      (∀ x ∈ A₁, ∀ y ∈ A₁, x * y ∈ A₀) ∧
      (∀ x ∈ A₀, ∀ y : A, x * y = y * x) ∧
      (∀ x ∈ A₁, ∀ y ∈ A₁, x * y = -(y * x)) ∧
      Nonempty ((A ⧸ Ideal.span (A₁ : Set A)) ≃ₐ[ℚ] ℚ) ∧
      (∀ r : ℕ, IsEmpty (A ≃ₗ[ℚ] ExteriorAlgebra ℚ (Fin r → ℚ))) := by
  sorry

end OMA.S_mo_446201
