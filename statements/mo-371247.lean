import Mathlib

/-!
# The proposed spectral Green kernel for the Hodge Laplacian

Source: https://mathoverflow.net/questions/371247

The first question asks whether the Green operator on a compact oriented Riemannian
`n`-manifold acts by fiber integration of `γ ∧ π₁*ω`, with `γ` given by the sum
of `λⱼ⁻¹ (π₁*ωⱼ) ∧ (π₂*(*ωⱼ))` over the positive eigenvalues of the Hodge
Laplacian on `k`-forms.

We formalize a necessary instance of these two formulas for the unit circle with
`n = k = 1`. On its angular cover, a kernel one-form has coefficients `(a, b)`
in the frame `(dx, dy)`. Every term in the proposed expansion has only a `dx`
component because the star of an eigen-one-form is a scalar. Thus the kernel
from the proposed expansion must have `b = 0` off the diagonal. This condition
uses only the bidegree and does not require pointwise convergence of the series.
The conjectured representation must act by `λ⁻¹` on each positive eigenform.
We test this on exact eigenforms `df` for smooth periodic functions `f`.
-/

namespace OMA.S_mo_371247

/-- The coefficients of a one-form on the product, in angular coordinates. -/
abbrev Kernel := ℝ → ℝ → ℝ × ℝ

/-- For fixed `y`, this interval covers the circle with the diagonal point omitted. -/
def fiber (y : ℝ) : Set ℝ := Set.Ioo y (y + 2 * Real.pi)

/-- The Hodge Laplacian on the coefficient of a circle one-form is `-u''`. -/
noncomputable def laplace (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv u) x

/-- In the fiber-first orientation, the coefficient of `(a dx + b dy) ∧ (u dx)`
in the frame `dx ∧ dy` is `-b*u`. Integrate it along the first circle. -/
noncomputable def applyKernel (γ : Kernel) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in fiber y, -(γ x y).2 * u x

/-- The proposed kernel has the bidegree of the spectral terms and represents the
Green operator on positive exact eigenforms on the circle. -/
theorem main :
    ∃ γ : Kernel,
      (∀ y x, x ∈ fiber y → (γ x y).2 = 0) ∧
      (∀ (f : ℝ → ℝ) (eigenvalue : ℝ), ContDiff ℝ ⊤ f →
        Function.Periodic f (2 * Real.pi) → 0 < eigenvalue →
        (∀ x, laplace (deriv f) x = eigenvalue * deriv f x) →
        ∀ y, applyKernel γ (deriv f) y = eigenvalue⁻¹ * deriv f y) := by
  sorry

end OMA.S_mo_371247
