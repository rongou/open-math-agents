import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Distance to the unit sphere from an interior point of the unit ball

Source: https://mathoverflow.net/questions/324403, question body and first comment ("Let $B_1$
denote the unit ball in $\mathbb{R}^d$, let $\rho(x) = 1 - |x|$ for $x \in B_1$ ... notice
that $\rho(x)$ is in fact the distance of $x \in B_1$ to the boundary $\partial B_1$.").

In Mathlib, we state this for any nontrivial real normed space `E` (`[NormedAddCommGroup E]`,
`[NormedSpace ℝ E]`, `[Nontrivial E]`): for every `x : E` with `‖x‖ < 1`, the infimum distance
`Metric.infDist x (Metric.sphere (0 : E) 1)` from `x` to the unit sphere equals `1 - ‖x‖`.

Credit: @yhay81

Not stated here: the weighted Sobolev spaces `H^k`, their norm characterizations, Green's
formula, or boundary traces.
-/

namespace OMA.S_mo_324403

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
      (x : E), ‖x‖ < 1 →
        Metric.infDist x (Metric.sphere (0 : E) 1) = 1 - ‖x‖ := by
  sorry

end OMA.S_mo_324403
