import Mathlib

namespace OMA.S_mo_507622

/-- The cross-ratio of four slopes `a, b, c, d` of lines through the origin. -/
noncomputable def crossRatio (a b c d : ℝ) : ℝ :=
  ((a - c) * (b - d)) / ((a - d) * (b - c))

/-- The action of a 2x2 matrix `((a, b), (c, d))` on the slope `s = y/x` of a line `y = s*x`. -/
noncomputable def mobiusSlope (a b c d s : ℝ) : ℝ :=
  (c + d * s) / (a + b * s)

/-- First cross-ratio for Teissier's family of 5 lines with slopes `1, 2, 3, t - 1, exp t - 1`. -/
noncomputable def cr1 (t : ℝ) : ℝ :=
  crossRatio 1 2 3 (t - 1)

/-- Second cross-ratio for Teissier's family of 5 lines with slopes `1, 2, 3, t - 1, exp t - 1`. -/
noncomputable def cr2 (t : ℝ) : ℝ :=
  crossRatio 1 2 3 (Real.exp t - 1)

/-- Core theorem for Teissier's cross-ratio obstruction (MO 507622):
(1) The cross-ratio of four lines through the origin is invariant under invertible linear
    transformations of the plane.
(2) For the 5-line family `(y-x)(y-2x)(y-3x)(y-(t-1)x)(y-(e^t-1)x) = 0`, the cross-ratios
    `cr1(t)` and `cr2(t)` are algebraically independent over `ℝ`. -/
theorem main :
    (∀ a b c d s1 s2 s3 s4 : ℝ,
      a * d - b * c ≠ 0 →
      s1 ≠ s4 → s2 ≠ s3 →
      a + b * s1 ≠ 0 → a + b * s2 ≠ 0 → a + b * s3 ≠ 0 → a + b * s4 ≠ 0 →
      crossRatio (mobiusSlope a b c d s1) (mobiusSlope a b c d s2)
        (mobiusSlope a b c d s3) (mobiusSlope a b c d s4) =
      crossRatio s1 s2 s3 s4) ∧
    (∀ F : Polynomial (Polynomial ℝ),
      (∀ t : ℝ, 3 < t → (F.map (Polynomial.evalRingHom (cr1 t))).eval (cr2 t) = 0) →
      F = 0) := by
  sorry

end OMA.S_mo_507622
