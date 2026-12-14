import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Besov or Triebel-Lizorkin spaces versus Lorentz spaces

Source: https://mathoverflow.net/questions/362984 (question body: the function `|x|^{-a}` belongs
to the weak Lorentz space `L^{d/a, ∞}` but not to `L^{d/a}`).
Credit: @yhay81

In dimension `d = 1`, for any `a > 0`, consider `f(x) := |x| ^ (-a)` on `ℝ` with Lebesgue measure
`MeasureTheory.volume`. We state:
1. For every `t > 0`, the superlevel set has Lebesgue measure
   `MeasureTheory.volume {x : ℝ | t < |x| ^ (-a)} = ENNReal.ofReal (2 * t ^ (-(1 / a)))`.
2. For every `t > 0`, `t * (MeasureTheory.volume {x : ℝ | t < |x| ^ (-a)}).toReal ^ a = (2 : ℝ) ^ a`
   (showing `f ∈ L^{1/a, ∞}`).
3. `¬ MeasureTheory.Integrable (fun x : ℝ => (|x| ^ (-a)) ^ (1 / a)) MeasureTheory.volume`
   (showing `f ∉ L^{1/a}`).

Not stated here: higher dimensions `d > 1`, Besov/Triebel-Lizorkin space memberships
`Ḃ^0_{d/a, ∞}`, or general embeddings between Besov/Triebel-Lizorkin and Lorentz spaces.
-/

namespace OMA.S_mo_362984

theorem main :
    ∀ (a : ℝ), 0 < a →
      (∀ t : ℝ, 0 < t →
        MeasureTheory.volume {x : ℝ | t < |x| ^ (-a)} =
          ENNReal.ofReal (2 * t ^ (-(1 / a)))) ∧
      (∀ t : ℝ, 0 < t →
        t * (MeasureTheory.volume {x : ℝ | t < |x| ^ (-a)}).toReal ^ a = (2 : ℝ) ^ a) ∧
      ¬ MeasureTheory.Integrable (fun x : ℝ => (|x| ^ (-a)) ^ (1 / a)) MeasureTheory.volume := by
  sorry

end OMA.S_mo_362984
