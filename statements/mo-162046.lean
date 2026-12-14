import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Aronsson's infinity-harmonic function satisfies the infinity-Laplace equation

Source: https://mathoverflow.net/questions/162046 (question body).
The question recalls the infinity-Laplace equation
`Δ_∞ u = u_x^2 * u_{xx} + 2 * u_x * u_y * u_{xy} + u_y^2 * u_{yy} = 0` and takes the Aronsson
solution `u(x, y) = x^(4/3) - y^(4/3)` as the model case of an infinity-harmonic function. We
formalize that on the open first quadrant `(0, ∞) × (0, ∞)`, `u(x, y) = x^(4/3) - y^(4/3)`
satisfies the classical infinity-Laplace equation `Δ_∞ u(x, y) = 0` identically.
Credit: @yhay81

Not stated here: regularity of general infinity-harmonic functions (`C^1` regularity, whether
`D^2 u` is a signed Radon measure, or `W^{2,1}` integrability).
-/

namespace OMA.S_mo_162046

noncomputable def aronsson (x y : ℝ) : ℝ :=
  x ^ ((4 : ℝ) / 3) - y ^ ((4 : ℝ) / 3)

noncomputable def ux (x y : ℝ) : ℝ := deriv (fun t => aronsson t y) x

noncomputable def uy (x y : ℝ) : ℝ := deriv (fun s => aronsson x s) y

noncomputable def uxx (x y : ℝ) : ℝ := deriv (fun t => ux t y) x

noncomputable def uxy (x y : ℝ) : ℝ := deriv (fun s => ux x s) y

noncomputable def uyy (x y : ℝ) : ℝ := deriv (fun s => uy x s) y

theorem main :
    ∀ x y : ℝ, 0 < x → 0 < y →
      (ux x y) ^ 2 * uxx x y +
        2 * ux x y * uy x y * uxy x y +
        (uy x y) ^ 2 * uyy x y = 0 := by
  sorry

end OMA.S_mo_162046
