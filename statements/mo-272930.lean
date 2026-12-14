import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Does the supercuspidal representation become tempered?

Source: https://mathoverflow.net/questions/272930
Credit: @yhay81

The question asks whether supercuspidal representations are tempered. Comment [1]
gives the direct reason: matrix coefficients of a supercuspidal representation
(modulo center) are continuous and compactly supported, hence belong to `L^p(G)`
for every `p ∈ [1, ∞]` (in particular `L^{2 + ε}(G)` for all `ε > 0`, which is the
Harish-Chandra criterion for temperedness).

We formalize this key analytic step: on any topological space `G` equipped with a
Borel measure `μ` that is finite on compact sets (`MeasureTheory.IsFiniteMeasureOnCompacts μ`),
every continuous compactly supported complex-valued function `f : G → ℂ` belongs to
`MeasureTheory.MemLp f p μ` for every `p : ENNReal`.
-/

namespace OMA.S_mo_272930

theorem main :
    ∀ (G : Type) [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
      (μ : MeasureTheory.Measure G) [MeasureTheory.IsFiniteMeasureOnCompacts μ]
      (f : G → ℂ),
      Continuous f → HasCompactSupport f →
      ∀ p : ENNReal, MeasureTheory.MemLp f p μ := by
  sorry

end OMA.S_mo_272930
