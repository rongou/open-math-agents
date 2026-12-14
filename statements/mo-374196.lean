import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Classification and computation of the entanglements of pairs of planar curves

Source: https://mathoverflow.net/questions/374196 (question body, unanswered).
Credit: @yhay81

The question defines `C` to be the space of continuous curves `[0, 1] → ℝ²` with the sup-norm
metric, `E ⊆ C × C` to be the set of pairs `(f, g)` such that `{f(0), f(1)} ∩ Range(g) = ∅`
and `{g(0), g(1)} ∩ Range(f) = ∅`, and the entanglement relation `(f, g) ~ (f', g')` given by
existence of a continuous path `H : [0, 1] → E` from `(f, g)` to `(f', g')`.

We formalize `C = C(unitInterval, ℝ × ℝ)` with its Mathlib sup-norm `MetricSpace` structure,
`E = entangledPairs`, and prove two basic structural facts underlying the setup:
1. `entangledPairs` is open in `C × C`;
2. path-connectedness inside `entangledPairs` (`JoinedIn entangledPairs`) is an equivalence
   relation on `entangledPairs`.

Not stated here: classification of the equivalence classes (types of entanglement) or computing
a normal form with minimal number of intersections.
-/

namespace OMA.S_mo_374196

/-- The space of continuous planar curves `f : [0, 1] → ℝ²` with the sup-norm metric. -/
abbrev PlanarCurve : Type := C(unitInterval, ℝ × ℝ)

/-- The set `E ⊆ C × C` of pairs `(f, g)` of planar curves whose endpoints do not meet the
image of the other curve. -/
def entangledPairs : Set (PlanarCurve × PlanarCurve) :=
  {p | p.1 0 ∉ Set.range p.2 ∧ p.1 1 ∉ Set.range p.2 ∧
       p.2 0 ∉ Set.range p.1 ∧ p.2 1 ∉ Set.range p.1}

/-- The set `entangledPairs` is open in `PlanarCurve × PlanarCurve`, and path-homotopy inside
`entangledPairs` (`JoinedIn entangledPairs`) is an equivalence relation on `entangledPairs`. -/
theorem main :
    IsOpen entangledPairs ∧
      Equivalence (fun p q : entangledPairs => JoinedIn entangledPairs p.1 q.1) := by
  sorry

end OMA.S_mo_374196
