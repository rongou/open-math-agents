import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Geometry of the solid cone `C = {(x, y, z) | 0 ≤ z ≤ 1 - √(x² + y²)}`

Source: https://mathoverflow.net/questions/343816 (question body, solid cone `C` inside
`z = 1 - √(x² + y²)` bounded by `0 ≤ z ≤ 1`).
Credit: @yhay81

The question considers the solid cone `C = {(x, y, z) ∈ ℝ³ | 0 ≤ z ≤ 1 - √(x² + y²)}` as the
domain for a wave equation boundary value problem. We prove the basic geometric properties of
this domain: `C` is nonempty, convex, and compact in `ℝ × ℝ × ℝ`.

Not stated here: the overdetermined wave equation boundary value problem on `C ∩ {z ≤ 1/2}`.
-/

namespace OMA.S_mo_343816

/-- The solid cone `C = {(x, y, z) ∈ ℝ³ | 0 ≤ z ≤ 1 - √(x² + y²)}`. -/
def solidCone : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.2.2 ∧ p.2.2 ≤ 1 - Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)}

theorem main : solidCone.Nonempty ∧ Convex ℝ solidCone ∧ IsCompact solidCone := by
  sorry

end OMA.S_mo_343816
