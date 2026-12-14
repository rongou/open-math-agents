import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Real.Basic

/-!
# Why "non-linear similarity" is the same as equivalence of representations for connected Lie groups?

Source: https://mathoverflow.net/questions/165197
Credit: @yhay81

The question studies orthogonal representations `ρ : G →* (V ≃ₗᵢ[ℝ] V)` and the associated
representation spheres `S^V = D(V) / S(V)` formed from the unit disk `D(V) = Metric.closedBall 0 1`
and the unit sphere `S(V) = Metric.sphere 0 1`. We formalize the foundational fact that every
orthogonal representation `ρ : G →* (V ≃ₗᵢ[ℝ] V)` preserves both `D(V)` and `S(V)` and induces
group actions by homeomorphisms on both `D(V)` and `S(V)`.
-/

namespace OMA.S_mo_165197

theorem main :
    ∀ (G : Type) [Group G]
      (V : Type) [NormedAddCommGroup V] [Module ℝ V]
      (ρ : G →* (V ≃ₗᵢ[ℝ] V)),
      (∀ (g : G) (v : V), v ∈ Metric.closedBall (0 : V) 1 ↔ ρ g v ∈ Metric.closedBall (0 : V) 1) ∧
      (∀ (g : G) (v : V), v ∈ Metric.sphere (0 : V) 1 ↔ ρ g v ∈ Metric.sphere (0 : V) 1) ∧
      (∃ actD : G → Metric.closedBall (0 : V) 1 ≃ₜ Metric.closedBall (0 : V) 1,
        (∀ (g : G) (x : Metric.closedBall (0 : V) 1), (actD g x).1 = ρ g x.1) ∧
        (∀ x, actD 1 x = x) ∧
        (∀ (g h : G) (x : Metric.closedBall (0 : V) 1), actD (g * h) x = actD g (actD h x))) ∧
      (∃ actS : G → Metric.sphere (0 : V) 1 ≃ₜ Metric.sphere (0 : V) 1,
        (∀ (g : G) (x : Metric.sphere (0 : V) 1), (actS g x).1 = ρ g x.1) ∧
        (∀ x, actS 1 x = x) ∧
        (∀ (g h : G) (x : Metric.sphere (0 : V) 1), actS (g * h) x = actS g (actS h x))) := by
  sorry

end OMA.S_mo_165197
