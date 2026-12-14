import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# No uniform lower bound for heat equation with boundary data 1 in terms of `t` and `dist(x, ∂Ω)`

Source: https://mathoverflow.net/questions/189113
Credit: @yhay81

The question asks whether solutions `p(t, x)` of the heat equation `∂_t p - Δ p = 0` on a
domain `Ω` with boundary condition `p = 1` on `∂Ω` and zero initial data `p(0, x) = 0` admit
a positive lower bound `p(t, x) ≥ F(t, dist(x, ∂Ω))` depending only on `t > 0` and
`dist(x, ∂Ω) > 0`.

As noted in the answer (tiny-hole counterexample), the answer is **no**: by parabolic
comparison, `p(t, x) ≤ u(x)` for any nonnegative harmonic function `u` on `Ω` with `u = 1`
on `∂Ω`. On the exterior domain `Ω_ε = {x ∈ ℝ³ | ‖x‖ > ε}`, the harmonic barrier
`u_ε(x) = ε / ‖x‖` satisfies `Δ u_ε = 0` on `Ω_ε`, `u_ε = 1` on `∂Ω_ε`, and `0 ≤ u_ε ≤ 1`,
while at `‖x‖ = d + ε` we have `dist(x, ∂Ω_ε) = d` fixed and `u_ε(x) = ε / (d + ε) → 0`
as `ε → 0⁺`.

We state the existence of such a uniform positive lower bound valid for all smooth harmonic
barriers (which upper-bound `p(t, x)`) and prove `OMA.disproof`.
-/

namespace OMA.S_mo_189113

/-- Proposed affirmative answer (disproved by `OMA.disproof`): existence of a positive lower
bound `F(t, dist(x, ∂Ω))` holding for every open domain `Ω ⊆ ℝ³` and every nonnegative
harmonic barrier `u : ℝ³ → ℝ` with `u = 1` on `∂Ω` and `Δ u = 0` on `Ω`. -/
theorem main :
    ∃ F : ℝ → ℝ → ℝ,
      (∀ t d : ℝ, 0 < t → 0 < d → 0 < F t d) ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → ℝ),
        IsOpen Ω →
        (∀ x ∈ frontier Ω, u x = 1) →
        (∀ x ∈ Ω, 0 ≤ u x ∧ u x ≤ 1) →
        (∀ x ∈ Ω,
          ∑ i : Fin 3,
            deriv (fun s => deriv (fun r => u (WithLp.toLp 2 (Function.update x.ofLp i r))) s)
              (x.ofLp i) = 0) →
        ∀ (t : ℝ), 0 < t → ∀ x ∈ Ω, F t (Metric.infDist x (frontier Ω)) ≤ u x := by
  sorry

end OMA.S_mo_189113
