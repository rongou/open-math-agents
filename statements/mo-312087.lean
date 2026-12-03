import Mathlib

/-!
Source: https://mathoverflow.net/questions/312087
Formalization: AI-generated with Codex, submitted by @Genbox.

For the nonprojective complex line with divisor {w}, the contour integral of
dz/(z-w) around a circle enclosing w is 2πi, matching the residue 1. This
is the one-dimensional example, not the general de Rham/Gysin theorem.
-/

open Complex MeasureTheory
open scoped Interval

namespace OMA.S_mo_312087

theorem main : ∀ (c w : ℂ) (R : ℝ), w ∈ Metric.ball c R →
    (∮ z in C(c, R), (z - w)⁻¹) = 2 * Real.pi * Complex.I := by
  sorry

end OMA.S_mo_312087