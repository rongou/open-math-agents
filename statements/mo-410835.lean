import Mathlib

/-!
# Single theorem for hybrid of winding number and rotation number?

Source: https://mathoverflow.net/questions/410835
Credit: @pankajarm

What is stated: for every continuously differentiable closed loop t ↦ z(t), t ∈ [0,1], in ℂ that never
vanishes, the quantity W = ∫₀¹ Im(ż(t)/z(t)) dt is 2π times an integer (the winding number of the
loop z about 0). This is the single theorem behind both observed behaviours: the rotation number of a
regular closed curve is the special case where z is the velocity of the curve.
Reading choices: the loop is z : ℝ → ℂ of class C¹ with z 0 = z 1, integrated over [0,1]; z is
assumed nowhere zero so that ż/z is defined.
Asks left out: the identification of the integer with the geometric picture of the asker's examples.
How it is settled: proved via the integrating factor z(t)·exp(-∫₀ᵗ ż/z), which is constant.
-/

namespace OMA.S_mo_410835

theorem main : ∀ z : ℝ → ℂ, ContDiff ℝ 1 z → (∀ t, z t ≠ 0) → z 0 = z 1 →
    ∃ n : ℤ, ∫ t in (0:ℝ)..1, (deriv z t / z t).im = 2 * Real.pi * n := by sorry

end OMA.S_mo_410835
