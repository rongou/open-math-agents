import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# MathOverflow 177134
Source: https://mathoverflow.net/questions/177134
Credit: @agi2029
-/

namespace OMA.S_mo_177134

open Filter Topology

noncomputable section

/-- On the diagonal this is the momentum and position of the unperturbed orbit. -/
def p (t : ℝ) := (1 + Real.exp (-t))⁻¹

/-- H plus e times F, where F = (p-q)*p. -/
def ham (e q z : ℝ) := (z-q)*z*(1+e-z)

/-- F_q H_p minus F_p H_q. -/
def bracket (q z : ℝ) :=
  (-z)*(z*(1-z)+(z-q)*(1-2*z)) - (2*z-q)*(-(z*(1-z)))

def shifted (s t : ℝ) := bracket (p t) (p (t+s))

end

theorem main : StrictMono p ∧ (∀ t, HasDerivAt p (p t*(1-p t)) t) ∧
    (∀ e : ℝ, ∀ q z : ℝ, ham e q z = 0 ↔ z = q ∨ z = 0 ∨ z = 1+e) ∧
    (∀ (e : ℝ) (z : ℝ → ℝ),
      (∀ t, 0 < z t ∧ z t < 1+e ∧ HasDerivAt z (z t*(1+e-z t)) t) → StrictMono z) ∧
    (∀ e q z : ℝ, HasDerivAt (fun x => ham e x z) (-(z*(1+e-z))) q ∧
      HasDerivAt (ham e q) (z*(1+e-z)+(z-q)*(1+e-2*z)) z) ∧
    (∀ t, shifted 0 t = 0) ∧
    ∃ M : ℝ → ℝ, M 0 = 0 ∧ HasDerivAt M (1/3) 0 ∧
      ∀ s : ℝ, Tendsto (fun R : ℝ => ∫ t in (-R-s)..(R-s), shifted s t) atTop (𝓝 (M s)) := by
  sorry

end OMA.S_mo_177134
