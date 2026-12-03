import Mathlib

/-!
Source: https://mathoverflow.net/questions/247882
Formalization: AI-generated with Codex, submitted by @Genbox.

In dimension two, every chord of the unit square has squared length at most 2, attained by a diagonal. This gives the two-dimensional maximum cross-section length; the theorem formalizes the endpoint bound and witness.
-/
namespace OMA.S_mo_247882

theorem main :
    (∀ x y u v : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → (x - u) ^ 2 + (y - v) ^ 2 ≤ 2) ∧
    ((1 : ℝ) - 0) ^ 2 + ((1 : ℝ) - 0) ^ 2 = 2 := by sorry

end OMA.S_mo_247882