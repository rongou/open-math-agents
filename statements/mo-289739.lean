import Mathlib

/-!
# Failure of Stokes' theorem on a compact Kähler manifold minus a divisor

Source: https://mathoverflow.net/questions/289739

For the compact Kähler manifold `X = ℂℙ¹` and smooth divisor `D = {∞}`, we have
`X \ D = ℂ ≅ ℝ²`. Under the Fubini-Study metric on `ℂℙ¹`, the volume form on `ℂ` is
`(1 + x² + y²)⁻² dx dy` and the Fubini-Study Laplacian is `(1 + x² + y²)² (∂ₓ² + ∂ᵧ²)`,
so `(Δ_FS α) dvol_FS = (∂ₓ² α + ∂ᵧ² α) dx dy`.

The function `α(x, y) = x² + y²` is smooth on `X \ D`, yet its Laplacian integrand is the
nonzero constant `4`, which is not integrable on `ℝ²` — refuting `∫_{X \ D} Δα = 0` for
arbitrary smooth functions on `X \ D`.
-/

namespace OMA.S_mo_289739

/-- The Euclidean Laplacian `∂ₓ² α + ∂ᵧ² α` on `ℝ × ℝ`, which coincides with the
Fubini-Study Laplacian density `(Δ_FS α) dvol_FS / (dx dy)` on `ℂℙ¹ \ {∞} ≅ ℝ²`. -/
noncomputable def laplacian (α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => deriv (fun x' => α (x', p.2)) x) p.1 +
  deriv (fun y => deriv (fun y' => α (p.1, y')) y) p.2

/-- There exists a smooth function on `ℂℙ¹ \ {∞} ≅ ℝ²` whose Laplacian integrand is the
nonzero constant `4` and is not Lebesgue integrable on `ℝ × ℝ`. -/
theorem main :
    ∃ α : ℝ × ℝ → ℝ,
      ContDiff ℝ ⊤ α ∧
      (∀ p : ℝ × ℝ, laplacian α p = 4) ∧
      ¬ MeasureTheory.Integrable (laplacian α) MeasureTheory.volume := by
  sorry

end OMA.S_mo_289739
