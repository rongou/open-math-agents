import Mathlib

namespace OMA.S_mo_368321

/-- The Cole–Hopf calculation behind MathOverflow 368321: at a point where
`φₜ = φₓₓ + φₓ²`, the time derivative of `exp φ` equals the derivative of
its spatial derivative. Here `f` and `T` are spatial and temporal slices
through the same point, and `g` is the spatial derivative of `f`. Boundary
conditions, the distributional initial datum, and uniqueness are not
addressed.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (f g T : ℝ → ℝ) (x t b : ℝ),
    (∀ y, HasDerivAt f (g y) y) → HasDerivAt g b x →
    T t = f x → HasDerivAt T (b + (g x)^2) t →
    HasDerivAt (fun s => Real.exp (T s)) (Real.exp (f x) * (b + (g x)^2)) t ∧
    HasDerivAt (fun y => Real.exp (f y) * g y) (Real.exp (f x) * (b + (g x)^2)) x := by
  sorry

end OMA.S_mo_368321