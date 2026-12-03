import Mathlib
/-!
# An integral-x obstruction on a genus-two curve
For the displayed curve, if x is an integer and y is rational, then 3 divides
x. First (3y)² is an integer, so 3y itself is an integer; reducing its
square modulo 3 gives z²=2x², which is possible only when x is divisible by 3.
This is a necessary condition, not a classification of all rational points.
Source: https://mathoverflow.net/questions/256854
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_256854

theorem main : ∀ (x : ℤ) (y : ℚ),
    y^2 = (x:ℚ)^5 - 6*(x:ℚ)^3 + (2/9)*(x:ℚ)^2 - 3*x → (3:ℤ) ∣ x := by sorry
end OMA.S_mo_256854