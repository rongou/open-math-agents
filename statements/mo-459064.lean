import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Tangent of the argument of a sum of two planar vectors

Source: https://mathoverflow.net/questions/459064 (comment on the question)

A comment on the question claims that for two planar vectors `X, Y` with angles
`φ(X), φ(Y)`, one has
`tan φ(X + Y) = (‖X‖ cos φ(X) + ‖Y‖ cos φ(Y)) / (‖X‖ sin φ(X) + ‖Y‖ sin φ(Y))`.
This statement is false (the right-hand side is `cot φ(X + Y)` rather than `tan φ(X + Y)`).

Conventions: planar vectors are modeled as nonzero complex numbers `X, Y : ℂ` with
`X + Y ≠ 0`, and `φ` is `Complex.arg`. We also assume the denominator is nonzero.

Credit: @yhay81

Not stated: the stochastic braid winding number distribution for planar Brownian motion
asked in the question body.
-/

namespace OMA.S_mo_459064

theorem main :
    ∀ X Y : ℂ, X ≠ 0 → Y ≠ 0 → X + Y ≠ 0 →
      ‖X‖ * Real.sin (Complex.arg X) + ‖Y‖ * Real.sin (Complex.arg Y) ≠ 0 →
      Real.tan (Complex.arg (X + Y)) =
        (‖X‖ * Real.cos (Complex.arg X) + ‖Y‖ * Real.cos (Complex.arg Y)) /
        (‖X‖ * Real.sin (Complex.arg X) + ‖Y‖ * Real.sin (Complex.arg Y)) := by
  sorry

end OMA.S_mo_459064
