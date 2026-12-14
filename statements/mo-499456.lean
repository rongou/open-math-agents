import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Holonomy is curvature - but how is curvature holonomy?

Source: https://mathoverflow.net/questions/499456
Credit: @yhay81

Deane Yang's Theorem 2 expresses the holonomy defect around a null-homotopic loop `γ`
bounding a smooth homotopy `Γ` in terms of the curvature 2-form `Ω` and parallel transports
`π`, `π̂` via
`P_γ - 1 = ∫∫ π(s, t)⁻¹ Ω(s, t) π̂(s, t) ds dt`.

We prove the converse recovery of curvature from holonomy: for shrinking loops `γ_ε`
bounding `[0, ε] × [0, ε]` (`ε → 0⁺`), because `π(0, 0) = π̂(0, 0) = 1` and `π⁻¹`, `Ω`, `π̂`
are continuous, the normalized holonomy defect `(ε^2)⁻¹ • (P_{γ_ε} - 1)` converges to the
curvature `Ω(0, 0)` in any complete normed `ℝ`-algebra `A` (such as `End(E_p)`).
-/

namespace OMA.S_mo_499456

theorem main :
    ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
      (πInv Ω πHat : ℝ → ℝ → A),
      Continuous (Function.uncurry πInv) →
      Continuous (Function.uncurry Ω) →
      Continuous (Function.uncurry πHat) →
      πInv 0 0 = 1 →
      πHat 0 0 = 1 →
      Filter.Tendsto
        (fun ε : ℝ =>
          (ε ^ 2)⁻¹ •
            ∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, πInv s t * Ω s t * πHat s t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Ω 0 0)) := by
  sorry

end OMA.S_mo_499456
