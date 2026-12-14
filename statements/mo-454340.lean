import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Why can't a Lie group act transitively on a finite volume hyperbolic manifold?

Source: https://mathoverflow.net/questions/454340 (comment on unanswered question).
Credit: @yhay81

In the comments sketching why a compact hyperbolic manifold cannot admit a transitive Lie group
action, a commenter notes the key geometric fact: the identity is the only isometry of hyperbolic
space that moves every point a bounded hyperbolic distance.

We state this theorem for orientation-preserving isometries of the hyperbolic plane `ℍ`
(`UpperHalfPlane`), represented by `g : Matrix.SpecialLinearGroup (Fin 2) ℝ` acting via Möbius
transformations: if `dist (g • z) z` is uniformly bounded over all `z : UpperHalfPlane`, then
`g • z = z` for all `z : UpperHalfPlane`.

Not stated here: higher-dimensional hyperbolic space `ℍⁿ`, orientation-reversing isometries, or
the main question on transitive Lie group actions on finite-volume hyperbolic manifolds.
-/

namespace OMA.S_mo_454340

/-- Any orientation-preserving isometry `g ∈ SL(2, ℝ)` of the hyperbolic plane `UpperHalfPlane`
that moves every point by a uniformly bounded hyperbolic distance acts as the identity. -/
theorem main :
    ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∃ M : ℝ, ∀ z : UpperHalfPlane, dist (g • z) z ≤ M) →
      ∀ z : UpperHalfPlane, g • z = z := by
  sorry

end OMA.S_mo_454340
