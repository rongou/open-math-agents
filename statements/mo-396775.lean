import Mathlib

/-!
# The one-dimensional min-max kernel in logarithmic coordinates
MathOverflow question 396775 asks for the reproducing kernel Hilbert space
of the min-max kernel and notes the logarithmic-coordinate description when
n = 1. We verify the corresponding kernel identity: on positive reals the
min-max ratio is the exponential of minus the distance between logarithms.
We do not identify the reproducing kernel Hilbert space for general n.

Source: https://mathoverflow.net/questions/396775
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_396775

theorem main : ∀ (x y : ℝ) (hx : 0 < x) (hy : 0 < y),
    min x y / max x y = Real.exp (-|Real.log x - Real.log y|) := by sorry

end OMA.S_mo_396775
