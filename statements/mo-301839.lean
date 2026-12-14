import Mathlib

/-! Extension of a rational section of a projective bundle.
https://mathoverflow.net/questions/301839 -/

namespace OMA.S_mo_301839

/-- The section of `P² × P¹ → P²` whose fiber coordinate is `[x:y]` at
`[x:y:z]` does not extend, even continuously. On the chart `z=1`, we
express local extendibility by continuous homogeneous coordinates on some
neighborhood of `(0,0)`, not both zero at that point, and proportional to
`(x,y)` off the origin. Every regular extension would supply such coordinates
by using either standard affine chart about the image of the origin. -/
theorem main :
    ¬ ∃ (U : Set (ℂ × ℂ)) (a b : ℂ × ℂ → ℂ),
      IsOpen U ∧ (0 : ℂ × ℂ) ∈ U ∧
      ContinuousOn a U ∧ ContinuousOn b U ∧
      (a 0 ≠ 0 ∨ b 0 ≠ 0) ∧
      ∀ p ∈ U, p ≠ 0 → a p * p.2 = b p * p.1 := by sorry

end OMA.S_mo_301839
