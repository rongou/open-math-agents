import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# MathOverflow 82502
Source: https://mathoverflow.net/questions/82502
Credit: @agi2029

Endpoint elimination for the turning branch of the bilinear tangent law.
Johnson, Computing Minimum Time Paths With Bounded Acceleration, section 2.
Use one row (r,s) of an orthogonal matrix per coordinate, with the same
time scale c, offset b and terminal time T. The scalar calculation works
for any row. The derivative constraints only apply on the time interval.
-/

namespace OMA.S_mo_82502

noncomputable section

def rad (t : ℝ) := Real.sqrt (1 + t^2)
def ash (t : ℝ) := Real.log (t + rad t)
def f (t : ℝ) := t * ash t - rad t
def g (t : ℝ) := (t * rad t + ash t) / 2

def pos (r s c b t : ℝ) := (r * f (b+c*t) + s * g (b+c*t)) / c^2
def vel (r s c b t : ℝ) := (r * ash (b+c*t) + s * rad (b+c*t)) / c
def acc (r s c b t : ℝ) := (r + s*(b+c*t)) / rad (b+c*t)

def Reach (r s c b T x₀ v₀ x₁ v₁ : ℝ) : Prop :=
  ∃ x v : ℝ → ℝ, x 0 = x₀ ∧ v 0 = v₀ ∧ x T = x₁ ∧ v T = v₁ ∧
    ∀ t ∈ Set.Icc 0 T, HasDerivAt x (v t) t ∧ HasDerivAt v (acc r s c b t) t

end

theorem main : ∀ r s c b T x₀ v₀ x₁ v₁ : ℝ, 0 < c → 0 ≤ T →
    (Reach r s c b T x₀ v₀ x₁ v₁ ↔
      v₁ = v₀ + vel r s c b T - vel r s c b 0 ∧
      x₁ = x₀ + (v₀ - vel r s c b 0)*T + pos r s c b T - pos r s c b 0) := by
  sorry

end OMA.S_mo_82502
