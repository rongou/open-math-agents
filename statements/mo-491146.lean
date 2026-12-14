import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Box-Muller transformation produces standard 2D and 1D Gaussian distributions

Source: https://mathoverflow.net/questions/491146 (first comment by Anthony Quas on the unanswered question).
Credit: @yhay81

In the first comment on the question, Anthony Quas remarks that if $U, V$ are independent
$\mathrm{Uniform}[0,1]$ random variables, then $\sqrt{-2 \log U} \sin(2\pi V)$ is standard
normal $\mathcal{N}(0, 1)$, citing the Box–Muller transformation. This statement formalizes
both the full 2D Box–Muller theorem—that the pushforward of the uniform product measure on
$(0, 1) \times (0, 1)$ under $(u, v) \mapsto (\sqrt{-2 \log u}\cos(2\pi v),
\sqrt{-2 \log u}\sin(2\pi v))$ is the standard 2D Gaussian measure with density
$(2\pi)^{-1} e^{-(x^2+y^2)/2}$—and its second-coordinate marginal, the standard 1D normal
distribution with density $(2\pi)^{-1/2} e^{-y^2/2}$.

Not stated here: the question's main query on Euler–Maruyama discretization of SDEs with
Rademacher $\pm\sqrt{\Delta t}$ increments and its convergence rate.
-/

namespace OMA.S_mo_491146

open MeasureTheory

/-- The uniform probability measure on `(0, 1)`. -/
noncomputable def uniform01 : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- The Box–Muller map `(u, v) ↦ (√(-2 log u) cos(2π v), √(-2 log u) sin(2π v))`. -/
noncomputable def boxMuller (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (-2 * Real.log p.1) * Real.cos (2 * Real.pi * p.2),
   Real.sqrt (-2 * Real.log p.1) * Real.sin (2 * Real.pi * p.2))

/-- The standard 2D Gaussian measure on `ℝ × ℝ`. -/
noncomputable def stdGaussian2D : Measure (ℝ × ℝ) :=
  volume.withDensity fun x =>
    ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / 2))

/-- The standard 1D Gaussian measure `N(0, 1)` on `ℝ`. -/
noncomputable def stdGaussian1D : Measure ℝ :=
  volume.withDensity fun x =>
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2))

/-- The Box–Muller transformation maps `Uniform(0,1) × Uniform(0,1)` to the standard 2D
Gaussian distribution, and its second coordinate `√(-2 log U) sin(2π V)` is standard normal. -/
theorem main :
    (uniform01.prod uniform01).map boxMuller = stdGaussian2D ∧
    (uniform01.prod uniform01).map (fun p => (boxMuller p).2) = stdGaussian1D := by
  sorry

end OMA.S_mo_491146
