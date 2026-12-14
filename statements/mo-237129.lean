import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Star.Module

/-!
# Exponential loops of projections in complex Banach *-algebras

Source: https://mathoverflow.net/questions/237129 (question body and comment 5).
The question asks how `K_0(A)` of a C*-algebra `A` can be identified with `π_1(GL_∞(A))`,
and comment 5 notes that the natural pre-ordering on `K_0(A)` can be recovered from the
unitary loops `γ(t) = exp(2πi t p)` associated to projections `p` (`p^2 = p`, `p* = p`).

Conventions: `A` is a complete normed complex *-algebra (`NormedRing A`, `NormedAlgebra ℂ A`,
`CompleteSpace A`, `StarRing A`, `StarModule ℂ A`), and `p : A` is a projection
(`p * p = p` and `star p = p`). The loop is
`γ t = NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) • p)`.
We prove the closed formula `γ t = 1 + (Complex.exp (2 * π * i * t) - 1) • p`, the
homomorphism property `γ (s + t) = γ s * γ t`, the loop endpoints `γ 0 = 1` and `γ 1 = 1`,
and unitarity `star (γ t) * γ t = 1` and `γ t * star (γ t) = 1`.

Credit: @yhay81

Not stated: Bott periodicity `K_0(A) ≅ π_1(GL_∞(A))` and recovery of the pre-ordering on
`K_0(A)` from these loops.
-/

namespace OMA.S_mo_237129

theorem main :
    ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
      [StarRing A] [StarModule ℂ A] (p : A),
      p * p = p → star p = p →
      let γ : ℝ → A := fun t =>
        NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) • p)
      (∀ t : ℝ, γ t = 1 + (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) • p) ∧
      (∀ s t : ℝ, γ (s + t) = γ s * γ t) ∧
      γ 0 = 1 ∧
      γ 1 = 1 ∧
      (∀ t : ℝ, star (γ t) * γ t = 1 ∧ γ t * star (γ t) = 1) := by
  sorry

end OMA.S_mo_237129
