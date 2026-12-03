import Mathlib

/-!
# The two-coordinate simplex density is a beta kernel
For K=2 in the question, p₂=1-p₁. On 0<p<1 the unnormalized density
is a beta kernel with parameters α₁+β₂-1 and β₁+α₂-1. This identity
holds for arbitrary real parameters; it does not assert convergence of
the normalizing integral.
Source: https://mathoverflow.net/questions/286840
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_286840

theorem main : ∀ p a₁ a₂ b₁ b₂ : ℝ, 0 < p → p < 1 →
    Real.rpow p (a₁-1) * Real.rpow (1-p) (b₁-1) *
      (Real.rpow (1-p) (a₂-1) * Real.rpow p (b₂-1)) =
    Real.rpow p (a₁+b₂-2) * Real.rpow (1-p) (b₁+a₂-2) := by sorry
end OMA.S_mo_286840