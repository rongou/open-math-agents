import Mathlib

/-!
# Pulling a nodal cubic back along a natural double cover
MathOverflow question 344209 asks for a double cover on which the cubic
B: y² = x³+x² splits into two smooth rational curves with two nodes. We
analyze the natural cover x = u²−1: the pullback splits into the graphs
 y = ±u(u²−1), and they meet at three parameter values, not two. We also
show that 3u²−1 is nonzero at those values, the tangent-slope condition. This analyzes one
candidate cover and does not settle existence of another cover with two nodes.

Source: https://mathoverflow.net/questions/344209
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_344209

theorem main :
    (∀ u y : ℂ, y^2 = (u^2-1)^3+(u^2-1)^2 ↔
      y = (u^2-1)*u ∨ y = -((u^2-1)*u)) ∧
    (∀ u : ℂ, (u^2-1)*u = -((u^2-1)*u) ↔ u = 0 ∨ u = 1 ∨ u = -1) ∧
    (∀ u : ℂ, u = 0 ∨ u = 1 ∨ u = -1 → 3*u^2-1 ≠ 0) := by sorry

end OMA.S_mo_344209