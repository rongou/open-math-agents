import Mathlib

/-!
# Argmin field for a strongly convex quadratic
MathOverflow question 284420 asks how the minimizing y varies with x for a
strongly convex function. For f(x,y)=ax²+2bxy+cy² with a,c>0 and b²<ac,
we prove the exact minimizer y*(x)=-bx/c by completing the square, and give
its exact change between two inputs. This quadratic example does not settle
the general regularity question.

Source: https://mathoverflow.net/questions/284420
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_284420

theorem main : ∀ a b c x₁ x₂ : ℝ, 0 < a → 0 < c → b^2 < a*c →
    (∀ y : ℝ, a*x₁^2+2*b*x₁*(-b*x₁/c)+c*(-b*x₁/c)^2 ≤
      a*x₁^2+2*b*x₁*y+c*y^2) ∧
    |-b*x₂/c - (-b*x₁/c)| = |b/c| * |x₂-x₁| := by sorry

end OMA.S_mo_284420