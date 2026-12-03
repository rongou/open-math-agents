import Mathlib

/-!
Source: https://mathoverflow.net/questions/210195
Formalization: AI-generated with Codex, submitted by @Genbox.

In the subfamily x^100 + y^100 + c of the sparse degree-100 example, the curve has a singular point exactly when c = 0, and that point is the origin. The displayed polynomial and its two partial-derivative equations are formalized directly.
-/
namespace OMA.S_mo_210195

theorem main : ∀ c x y : ℝ,
    (x ^ 100 + y ^ 100 + c = 0 ∧ 100 * x ^ 99 = 0 ∧ 100 * y ^ 99 = 0) ↔
      x = 0 ∧ y = 0 ∧ c = 0 := by sorry

end OMA.S_mo_210195