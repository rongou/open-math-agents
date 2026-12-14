import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Why the hyperbolic Laplacian?

Source: https://mathoverflow.net/questions/478668
Credit: @yhay81

In the theory of automorphic forms, the weight-`k` Maass Laplacian
`Δ_k = -y^2 (∂_{xx} + ∂_{yy}) + i k y ∂_x`
and the Bringmann-Folsom-Ono-Rolen weight-`k` hyperbolic Laplacian
`Δ̃_k = -y^2 (∂_{xx} + ∂_{yy}) + i k y (∂_x + i ∂_y)`
are explicitly conjugated by `y^(k/2)` (up to the constant spectral shift `(k/2)(1 - k/2)`).

We prove that for every `k : ℝ`, every `f : ℝ → ℝ → ℂ` that is twice differentiable in `y`
(with `∂_y f` differentiable in `y`) at `(x, y)` with `y > 0`:
1. `Δ_k (y^(k/2) * f) (x, y) = y^(k/2) * (Δ̃_k f (x, y) + (k/2) * (1 - k/2) * f x y)`.
2. Whenever `f` satisfies the Cauchy-Riemann equation `∂_x f + i ∂_y f = 0` and
   harmonicity `∂_{xx} f + ∂_{yy} f = 0` at `(x, y)`, we have `Δ̃_k f (x, y) = 0` and
   `Δ_k (y^(k/2) * f) (x, y) = (k/2) * (1 - k/2) * (y^(k/2) * f x y)`.
-/

namespace OMA.S_mo_478668

noncomputable def partialX (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  deriv (fun u : ℝ => f u y) x

noncomputable def partialY (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  deriv (fun v : ℝ => f x v) y

noncomputable def maassLaplacian (k : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -((y : ℂ) ^ 2) * (partialX (partialX f) x y + partialY (partialY f) x y) +
    Complex.I * (k : ℂ) * (y : ℂ) * partialX f x y

noncomputable def hypLaplacian (k : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -((y : ℂ) ^ 2) * (partialX (partialX f) x y + partialY (partialY f) x y) +
    Complex.I * (k : ℂ) * (y : ℂ) * (partialX f x y + Complex.I * partialY f x y)

theorem main :
    ∀ (k : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ),
      0 < y →
      (∀ᶠ v in nhds y, DifferentiableAt ℝ (fun t : ℝ => f x t) v) →
      DifferentiableAt ℝ (fun v : ℝ => partialY f x v) y →
      let g : ℝ → ℝ → ℂ := fun u v => ((v ^ (k / 2) : ℝ) : ℂ) * f u v
      maassLaplacian k g x y =
        ((y ^ (k / 2) : ℝ) : ℂ) *
          (hypLaplacian k f x y + ((k / 2 * (1 - k / 2) : ℝ) : ℂ) * f x y) ∧
      (partialX f x y + Complex.I * partialY f x y = 0 →
        partialX (partialX f) x y + partialY (partialY f) x y = 0 →
        hypLaplacian k f x y = 0 ∧
        maassLaplacian k g x y = ((k / 2 * (1 - k / 2) : ℝ) : ℂ) * g x y) := by
  sorry

end OMA.S_mo_478668
