import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

namespace OMA.S_mo_374533

open MeasureTheory Set
open scoped ContDiff

noncomputable section

abbrev Space := ℝ × (ℝ × ℝ)

def box : Set Space := Ioo (-3 : ℝ) 3 ×ˢ (Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3)

def TestFunction (u : Space → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ box

def gradientSq (u : Space → ℝ) (x : Space) : ℝ :=
  (fderiv ℝ u x (1, 0, 0)) ^ 2 +
  (fderiv ℝ u x (0, 1, 0)) ^ 2 +
  (fderiv ℝ u x (0, 0, 1)) ^ 2

def energy (u : Space → ℝ) : ℝ := ∫ x, gradientSq u x

def massSix (u : Space → ℝ) : ℝ := ∫ x, |u x| ^ 6

/-- On a bounded open box in dimension three, the critical L6 norm of the
reproduced function cannot control the Dirichlet norm, even on smooth test functions.
Talenti's reproducing identity identifies its output with the test function itself. -/
theorem main :
    ∀ C : ℝ, ∃ u : Space → ℝ, TestFunction u ∧
      Integrable (gradientSq u) ∧ Integrable (fun x => |u x| ^ 6) ∧
      C * massSix u < energy u ^ 3 := by sorry

end

end OMA.S_mo_374533
