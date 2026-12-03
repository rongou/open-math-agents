import Mathlib

/-!
Source: https://mathoverflow.net/questions/342379
Formalization: AI-generated with Codex, submitted by @Genbox.

For two standard basis vectors, no pair of one-dimensional linear transforms can approximate all four pairings with error ε < 1/2. This gives a concrete lower bound k ≥ 2 in that instance, independently of the Hölder exponent.
-/
namespace OMA.S_mo_342379

theorem main : ∀ ε a b c d : ℝ, 0 ≤ ε → ε < 1 / 2 →
    |1 - a * c| ≤ ε → |a * d| ≤ ε → |b * c| ≤ ε → |1 - b * d| ≤ ε → False := by sorry

end OMA.S_mo_342379