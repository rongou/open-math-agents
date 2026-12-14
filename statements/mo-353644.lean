import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Singular first turning times for a quasiperiodic potential

Source: https://mathoverflow.net/questions/353644
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The question asks for the asymptotic of the first-turning-point travel
time as the energy tends to zero from below. The statement captures
two obstructions to a uniform power bound. At energies arbitrarily
close to zero the positive travel-time integral diverges. At nearby
regular first turning points the integral is finite and can exceed any
prescribed inverse power bound.
-/

namespace OMA.S_mo_353644

open MeasureTheory Set

noncomputable section

def potential (γ x : ℝ) : ℝ :=
  -((2 - Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * Real.sqrt 2 * x)) ^ γ)

/-- The first positive point at which the trajectory reaches energy `r`. -/
def firstTurningPoint (γ r a : ℝ) : Prop :=
  IsLeast {x : ℝ | 0 < x ∧ potential γ x = r} a

def timeIntegrand (γ r x : ℝ) : ℝ :=
  1 / Real.sqrt (2 * (r - potential γ x))

theorem main :
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      (∀ δ : ℝ, 0 < δ →
        ∃ r a : ℝ, potential γ 0 < r ∧ -δ < r ∧ r < 0 ∧
          firstTurningPoint γ r a ∧ deriv (potential γ) a = 0 ∧
          ¬ IntegrableOn (timeIntegrand γ r) (Ioo 0 a)) ∧
      ∀ δ p M : ℝ, 0 < δ → 0 ≤ p → 0 < M →
        ∃ r a : ℝ, potential γ 0 < r ∧ -δ < r ∧ r < 0 ∧
          firstTurningPoint γ r a ∧ 0 < deriv (potential γ) a ∧
          IntegrableOn (timeIntegrand γ r) (Ioo 0 a) ∧
          M < |r| ^ p * (∫ x in Ioo 0 a, timeIntegrand γ r x) := by
  sorry

end

end OMA.S_mo_353644
