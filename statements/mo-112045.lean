import Mathlib

namespace OMA.S_mo_112045

/-- Amplitude-phase representation `f(x, y) = A(x, y) * exp(i * g(x, y))`. -/
noncomputable def ampPhase (A g : ℝ → ℝ → ℝ) (x y : ℝ) : ℂ :=
  (A x y : ℂ) * Complex.exp (Complex.I * (g x y : ℂ))

/-- Exact amplitude-phase reduction of the 2D Helmholtz equation `(∂ₓ² + ∂ᵧ² + a) f = 0`:
for `C²` real amplitude `A` and phase `g`, `f = A exp(i g)` solves the Helmholtz equation at
`(x, y)` if and only if the coupled real PDE system holds:
1. Amplitude/eikonal equation: `Aₓₓ + Aᵧᵧ + (a - gₓ² - gᵧ²) A = 0`
2. Phase/transport equation: `A (gₓₓ + gᵧᵧ) + 2 (Aₓ gₓ + Aᵧ gᵧ) = 0`. -/
theorem main :
    ∀ (A g : ℝ → ℝ → ℝ) (a x y : ℝ)
      (Ax Ay gx gy : ℝ → ℝ) (Axx Ayy gxx gyy : ℝ),
      (∀ u, HasDerivAt (fun t => A t y) (Ax u) u) →
      HasDerivAt Ax Axx x →
      (∀ v, HasDerivAt (fun t => A x t) (Ay v) v) →
      HasDerivAt Ay Ayy y →
      (∀ u, HasDerivAt (fun t => g t y) (gx u) u) →
      HasDerivAt gx gxx x →
      (∀ v, HasDerivAt (fun t => g x t) (gy v) v) →
      HasDerivAt gy gyy y →
      ∃ (fx fy : ℝ → ℂ) (fxx fyy : ℂ),
        (∀ u, HasDerivAt (fun t => ampPhase A g t y) (fx u) u) ∧
        HasDerivAt fx fxx x ∧
        (∀ v, HasDerivAt (fun t => ampPhase A g x t) (fy v) v) ∧
        HasDerivAt fy fyy y ∧
        (fxx + fyy + (a : ℂ) * ampPhase A g x y = 0 ↔
          (Axx + Ayy + (a - (gx x) ^ 2 - (gy y) ^ 2) * A x y = 0 ∧
            A x y * (gxx + gyy) + 2 * (Ax x * gx x + Ay y * gy y) = 0)) := by
  sorry

end OMA.S_mo_112045
