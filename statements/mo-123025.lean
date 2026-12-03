import Mathlib

/-!
# The right conformal map to make a certain picture

Source: https://mathoverflow.net/questions/123025
Credit: @bufoproover

Is there a conformal map that takes a uniform equilateral triangular mesh to a
mesh in the plane whose triangle density has elliptical level sets? The source
uses z ↦ z² to illustrate circular level sets, and notes that z ↦ sin z with an
ellipse drawn over the picture does not give elliptical level sets.

Here density is understood in the continuum sense, not as an exact count in a
finite mesh. The map is injective and complex differentiable with nonzero
derivative on a nonempty open part U of the input plane. With the uniform input
density normalized to one, the output density at f(z) is the reciprocal of the
squared norm of the derivative at z. For every real density value attained in
the image, its level set must be a full noncircular ellipse, not just part of one.
An ellipse is specified by two distinct foci and a constant sum of distances
strictly greater than the distance between the foci.
-/

namespace OMA.S_mo_123025

def IsNoncircularEllipse (s : Set ℂ) : Prop :=
  ∃ (p q : ℂ) (k : ℝ),
    p ≠ q ∧ dist p q < k ∧ s = {w : ℂ | dist w p + dist w q = k}

def Claim : Prop :=
    ∃ (U : Set ℂ) (f : ℂ → ℂ),
      U.Nonempty ∧ IsOpen U ∧ Set.InjOn f U ∧
      (∀ z ∈ U, HasDerivAt f (deriv f z) z ∧ deriv f z ≠ 0) ∧
      ∀ c : ℝ,
        let L : Set ℂ := Set.image f {z : ℂ | z ∈ U ∧ (‖deriv f z‖ ^ 2)⁻¹ = c}
        L.Nonempty → IsNoncircularEllipse L


theorem main : Claim := by
  sorry

end OMA.S_mo_123025
