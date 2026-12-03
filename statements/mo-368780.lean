import Mathlib

/-!
Source: https://mathoverflow.net/questions/368780
Formalization: AI-generated with Codex, submitted by @Genbox.

In the scalar instance X = λ = ρ = 1, the feasible starting point A = 0 makes
step 1 return B = 0 and the denominator in the stated inverse in step 2 zero.
The objective value there is strictly worse than at the feasible point
(A, B) = (1, 1/2). This does not analyze convergence from other starts.
-/
namespace OMA.S_mo_368780

theorem main :
    (0 : ℝ)^2 ≤ 1 ∧
    ((1 * 0 * 0 * 1 + 1)⁻¹ * 1 * 0 : ℝ) = 0 ∧
    (1 * (0 : ℝ) * 0 * 1) = 0 ∧
    (1 : ℝ)^2 ≤ 1 ∧
    (1 - 1 * 1 * (1/2 : ℝ))^2 + (1/2 : ℝ)^2 <
      (1 - 0 * 1 * 0 : ℝ)^2 + 0^2 := by
  sorry

end OMA.S_mo_368780