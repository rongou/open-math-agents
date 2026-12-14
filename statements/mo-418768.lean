import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
Source: https://mathoverflow.net/questions/418768/nonlocal-perimeter-of-level-sets

Let u in W^{s, 1}(B) where B is a Euclidean ball in R^N, s in (0, 1), and k < l.
We study upper bounds for the nonlocal level-set interaction integral
  I(u, k, l) = int_{x in B, u(x) < k} int_{y in B, u(y) > l} |x - y|^{-(N + s)} dy dx.

We prove two complementary results:
1. Sharp Gagliardo upper bound: for any dimension N, any measurable set B in R^N,
   any measurable u : R^N -> R, s > 0, and k < l,
     2 * (l - k) * I(u, k, l) <= [u]_{W^{s, 1}(B)}.
2. No bound in terms of level-set measures alone: in dimension N = 1 on B = (-1, 1),
   for every s in (0, 1), k < l, and M in R, there exists a measurable u in W^{s, 1}(B)
   with |{x in B | u(x) < k}| = 1/2 and |{y in B | u(y) > l}| = 1/2 such that
   I(u, k, l) > M.
-/

namespace OMA.S_mo_418768

open MeasureTheory

/-- The nonlocal level-set interaction integral on a set `B` with kernel exponent `p`. -/
noncomputable def levelSetInteraction {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (B : Set E) (u : E → ℝ) (p k l : ℝ) : ENNReal :=
  ∫⁻ x in {x ∈ B | u x < k}, ∫⁻ y in {y ∈ B | l < u y},
    ENNReal.ofReal (1 / ‖x - y‖ ^ p)

/-- The Gagliardo `W^{s, 1}` seminorm on a set `B` with kernel exponent `p`. -/
noncomputable def gagliardoSeminorm {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (B : Set E) (u : E → ℝ) (p : ℝ) : ENNReal :=
  ∫⁻ x in B, ∫⁻ y in B,
    ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ p)

theorem main :
    (∀ (N : ℕ) (B : Set (EuclideanSpace ℝ (Fin N)))
      (u : EuclideanSpace ℝ (Fin N) → ℝ) (s k l : ℝ),
      MeasurableSet B → Measurable u → 0 < s → k < l →
      2 * ENNReal.ofReal (l - k) * levelSetInteraction B u ((N : ℝ) + s) k l ≤
        gagliardoSeminorm B u ((N : ℝ) + s)) ∧
    (∀ (s k l M : ℝ), 0 < s → s < 1 → k < l →
      ∃ u : ℝ → ℝ,
        Measurable u ∧
        gagliardoSeminorm (Metric.ball (0 : ℝ) 1) u (1 + s) < ⊤ ∧
        volume {x ∈ Metric.ball (0 : ℝ) 1 | u x < k} = ENNReal.ofReal (1 / 2) ∧
        volume {y ∈ Metric.ball (0 : ℝ) 1 | l < u y} = ENNReal.ofReal (1 / 2) ∧
        ENNReal.ofReal M < levelSetInteraction (Metric.ball (0 : ℝ) 1) u (1 + s) k l) := by
  sorry

end OMA.S_mo_418768
