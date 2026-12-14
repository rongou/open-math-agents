import Mathlib
/-! # Jacobi elliptic functions with modulus on the unit circle
https://mathoverflow.net/questions/217765

The nome question, with the principal complete elliptic integral in parameter convention.
We use Cartesian coordinates of the reciprocal principal square root in Legendre's
integral. On the real cut above one we use the reciprocal-parameter boundary value.
-/
namespace OMA.S_mo_217765
noncomputable def rad (m : ℂ) (x : ℝ) : ℂ := 1 - m * ((Real.sin x ^ 2 : ℝ) : ℂ)
noncomputable def amp (a : ℂ) : ℝ := Real.sqrt ((‖a‖ + a.re) / 2)
noncomputable def R (a : ℂ) : ℝ := amp a / ‖a‖
noncomputable def J (a : ℂ) : ℝ := -a.im / (2 * amp a * ‖a‖)
noncomputable def leg (m : ℂ) : ℂ := ⟨∫ x in 0..Real.pi/2, R (rad m x), ∫ x in 0..Real.pi/2, J (rad m x)⟩
noncomputable def K (m : ℂ) : ℂ := if m.im = 0 ∧ 1 < m.re then (leg (1/m) - Complex.I * leg (1-1/m)) / (Real.sqrt m.re : ℂ) else leg m
noncomputable def nome (k : ℂ) : ℂ := Complex.exp (-(Real.pi : ℂ) * (K (1-k^2) / K (k^2)))
theorem main : ∀ k : ℂ, ‖k‖ = 1 → k ≠ 1 → k ≠ -1 → ‖nome k‖ < 1 := by sorry
end OMA.S_mo_217765
