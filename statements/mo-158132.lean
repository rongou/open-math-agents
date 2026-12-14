import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Rat

/-!
# Surfaces with many (but not solely) closed geodesics?

Source: https://mathoverflow.net/questions/158132
Credit: @yhay81

The question asks whether having closed geodesics for almost all (or densely many)
initial conditions forces all geodesics to be closed, and the comments contrast
uniformly bounded periods with the dense-vs-probability-1 distinction (e.g. rational
slopes on a torus are dense yet have measure zero).

We formalize both halves of this dichotomy:
1. **Bounded-period closure**: for any continuous flow `Φ : ℝ × X → X` on a Hausdorff
   space `X` and any compact period interval `[a, b]`, the set of points with a periodic
   orbit of period `t ∈ [a, b]` is closed in `X`; hence if it is dense in `X`, then
   *every* point of `X` is periodic with period in `[a, b]`.
2. **Dense yet measure zero**: without a uniform period bound, a dense set of periodic
   directions can have Lebesgue measure zero — explicitly, the set of rational slopes
   `Set.range ((↑) : ℚ → ℝ) ⊆ ℝ` is dense in `ℝ` yet has Lebesgue measure `0`.
-/

namespace OMA.S_mo_158132

theorem main :
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] (Φ : ℝ × X → X),
        Continuous Φ →
        ∀ a b : ℝ,
          let S : Set X := {x | ∃ t ∈ Set.Icc a b, Φ (t, x) = x}
          IsClosed S ∧ (Dense S → ∀ x : X, x ∈ S)) ∧
    (Dense (Set.range ((↑) : ℚ → ℝ)) ∧
      MeasureTheory.volume (Set.range ((↑) : ℚ → ℝ)) = 0) := by
  sorry

end OMA.S_mo_158132
