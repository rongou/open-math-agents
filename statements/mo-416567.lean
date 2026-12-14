import Mathlib

namespace OMA.S_mo_416567

/-- In any associative `ℝ`-algebra `A` with elements `E₁, E₂` satisfying the type `A₂`
quantum Serre relations for `q > 0`, the product subspaces `U₁ U₂ U₁` and `U₂ U₁ U₂`
corresponding to the two reduced expressions `s₁ s₂ s₁ = s₂ s₁ s₂` of the longest Weyl
group element are equal. -/
theorem main :
    ∀ (A : Type) [Ring A] [Algebra ℝ A]
      (q : ℝ) (_hq : 0 < q) (E₁ E₂ : A),
      E₁ ^ 2 * E₂ - (q + q⁻¹) • (E₁ * E₂ * E₁) + E₂ * E₁ ^ 2 = 0 →
      E₂ ^ 2 * E₁ - (q + q⁻¹) • (E₂ * E₁ * E₂) + E₁ * E₂ ^ 2 = 0 →
      Submodule.span ℝ { x : A | ∃ a b c : ℕ, x = E₁ ^ a * E₂ ^ b * E₁ ^ c } =
      Submodule.span ℝ { x : A | ∃ a b c : ℕ, x = E₂ ^ a * E₁ ^ b * E₂ ^ c } := by
  sorry

end OMA.S_mo_416567
