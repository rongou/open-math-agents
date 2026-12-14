import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic radial criterion for point hitting

Source: https://mathoverflow.net/questions/184975

For radial and transverse quadratic-variation rates a and b on the punctured
plane, the radial Itô generator is a f''/2 + b f'/(2r). If b/a is bounded
below by 1 - eta / log(1/r), the functions below give a supermartingale
barrier on each annulus. Its exit-probability bound tends to zero exactly
at and below eta = 1; beyond that threshold the harmonic annulus ratio has
a strictly positive limit.
-/

namespace OMA.S_mo_184975

open Filter Set
open scoped Topology

noncomputable def radiusLog (r : ℝ) : ℝ := -Real.log r

noncomputable def logPrimitive (η s : ℝ) : ℝ :=
  if η=1 then Real.log s else s^(1-η)/(1-η)

noncomputable def radialPotential (η r : ℝ) : ℝ := logPrimitive η (radiusLog r)

noncomputable def radialDensity (η r : ℝ) : ℝ := radiusLog r ^ (-η)

noncomputable def radialSlope (η r : ℝ) : ℝ := -(radialDensity η r)/r

noncomputable def transverseRatio (η r : ℝ) : ℝ := 1-η/radiusLog r

noncomputable def radialCurvature (η r : ℝ) : ℝ := radialDensity η r*transverseRatio η r/r^2

noncomputable def annulusRatio (η R r e : ℝ) : ℝ :=
  (radialPotential η r-radialPotential η R)/(radialPotential η e-radialPotential η R)

theorem main :
    (∀ η r : ℝ, 0 < r → r < 1 →
      HasDerivAt (radialPotential η) (radialSlope η r) r ∧
        HasDerivAt (radialSlope η) (radialCurvature η r) r ∧ radialSlope η r < 0) ∧
    (∀ η r a b : ℝ, 0 < r → r < 1 →
      a*radialCurvature η r/2+b*radialSlope η r/(2*r) =
        (a*transverseRatio η r-b)*radialDensity η r/(2*r^2) ∧
      (a*transverseRatio η r ≤ b → a*radialCurvature η r/2+b*radialSlope η r/(2*r) ≤ 0)) ∧
    (∀ η R r e : ℝ, 0 < e → e < r → r < R → R < 1 →
      0 < annulusRatio η R r e ∧ annulusRatio η R r e < 1) ∧
    (∀ η R r : ℝ, η ≤ 1 → Tendsto (annulusRatio η R r) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ η R r : ℝ, 1 < η → 0 < r → r < R → R < 1 →
      Tendsto (annulusRatio η R r) (𝓝[>] 0)
        (𝓝 (1-(radiusLog r/radiusLog R)^(1-η))) ∧
      0 < 1-(radiusLog r/radiusLog R)^(1-η) ∧
      1-(radiusLog r/radiusLog R)^(1-η) < 1) ∧
    (∀ η : ℝ, Tendsto (transverseRatio η) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ η r : ℝ, 1 < η → 0 < r → r < Real.exp (-2*η) →
      (1/2:ℝ) < transverseRatio η r ∧ transverseRatio η r < 1) ∧
    (∀ η R r p : ℝ, η ≤ 1 → 0 < r → 0 ≤ p →
      (∀ e : ℝ, 0 < e → e < r → p ≤ annulusRatio η R r e) → p=0) := by
  sorry

end OMA.S_mo_184975
