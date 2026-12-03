import Mathlib

/-!
# Pointwise positivity of the product Kähler form
The question describes the natural form π₁*ω+π₂*η on a product. This
formalizes the pointwise linear-algebra part of that construction: if the
factors are positive and invariant under their complex structures, their
sum is positive and invariant under the product structure. The theorem does
not assert closedness or characterize the full Kähler cone.
Source: https://mathoverflow.net/questions/132854
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_132854

theorem main : ∀ (E F : Type*) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (J : E →ₗ[ℝ] E) (K : F →ₗ[ℝ] F)
    (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (η : F →ₗ[ℝ] F →ₗ[ℝ] ℝ),
    (∀ e, e ≠ 0 → 0 < ω e (J e)) →
    (∀ f, f ≠ 0 → 0 < η f (K f)) →
    (∀ x y, ω (J x) (J y) = ω x y) →
    (∀ x y, η (K x) (K y) = η x y) →
    (∀ e f, e ≠ 0 ∨ f ≠ 0 → 0 < ω e (J e) + η f (K f)) ∧
    (∀ e₁ e₂ f₁ f₂, ω (J e₁) (J e₂) + η (K f₁) (K f₂) = ω e₁ e₂ + η f₁ f₂) := by sorry

end OMA.S_mo_132854