import Mathlib

/-!
Source: https://mathoverflow.net/questions/306887
Formalization: AI-generated with Codex, submitted by @Genbox.

For one row and any number of columns, the inverse of the scalar matrix R is positive and bounded by gamma. In particular this gives a deterministic bound useful for expectations; the expectation itself is not evaluated here.
-/
namespace OMA.S_mo_306887

theorem main : ∀ (m : ℕ) (a l : Fin m → ℝ) (g : ℝ),
    (∀ i, 0 < l i) → 0 < g →
    let R := (∑ i, a i ^ 2 / l i) + 1 / g
    0 < 1 / R ∧ 1 / R ≤ g := by sorry

end OMA.S_mo_306887