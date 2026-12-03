import Mathlib

/-!
# No spatially constant solution with the given terminal value
MathOverflow question 419667 asks for a solution of a semilinear PDE with
nonlinearity y^(-3/2)u² and terminal value u=-1. A spatially constant
ansatz would require v+u²/(y√y)+1=0 at each positive y, where v is its
time derivative. We show that imposing this at y=1 and y=4 forces u=0
and v=-1. In particular it cannot satisfy the terminal value -1. This rules
out only the spatially constant ansatz, not general solutions.

Source: https://mathoverflow.net/questions/419667
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_419667

theorem main : ∀ (u v : ℝ) (h1 : v + u^2 / (1 * Real.sqrt 1) + 1 = 0) (h4 : v + u^2 / (4 * Real.sqrt 4) + 1 = 0),
    u = 0 ∧ v = -1 := by sorry

end OMA.S_mo_419667
