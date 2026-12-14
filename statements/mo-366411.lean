import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Locally integrable functions are not closed under squaring

Source: https://mathoverflow.net/questions/366411, comments on the question ("if the unknown
function is $f$ and the PDE contains a term with $f^2$, then $f \in L^1_{\mathrm{loc}}$ is
not good enough"; "a product of two locally $L^1$ functions need not be locally $L^1$").

In Mathlib, a function `f : ℝ → ℝ` being locally `L^1` with respect to Lebesgue measure is
`MeasureTheory.LocallyIntegrable f MeasureTheory.volume`. We state the universal claim that
the square of every locally integrable function on `ℝ` is locally integrable, so that the
comments' observation is formalized as a disproof (`OMA.disproof`).

Credit: @yhay81

Not stated here: the general comparison between weak solutions and distributional solutions
of linear or nonlinear PDEs.
-/

namespace OMA.S_mo_366411

theorem main :
    ∀ f : ℝ → ℝ,
      MeasureTheory.LocallyIntegrable f MeasureTheory.volume →
        MeasureTheory.LocallyIntegrable (fun x => f x * f x) MeasureTheory.volume := by
  sorry

end OMA.S_mo_366411
