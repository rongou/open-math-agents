import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Variational optimality of the Barban-Vehov-Graham sieve weight

Source: https://mathoverflow.net/questions/294598
Credit: @yhay81

In the Barban-Vehov-Graham sieve optimization problem for `0 < U₀ < U₁`, a weight function
`ρ : [U₀, U₁] → ℝ` satisfying `ρ(U₀) = 1` and `ρ(U₁) = 0` contributes a leading asymptotic
coefficient governed by the weighted Dirichlet energy `∫_{U₀}^{U₁} t (ρ'(t))² dt`.

We prove that for every continuously differentiable function `ρ` on `[U₀, U₁]` with
`ρ(U₀) = 1` and `ρ(U₁) = 0`:
1. **Optimal lower bound:** `1 / log(U₁ / U₀) ≤ ∫_{U₀}^{U₁} t (ρ'(t))² dt`.
2. **Exact uniqueness of the minimizer:** equality holds if and only if
   `ρ(t) = log(U₁ / t) / log(U₁ / U₀)` for all `t ∈ [U₀, U₁]`, matching Graham's optimal
   leading constant `1 / log(U₁ / U₀)`.
-/

namespace OMA.S_mo_294598

/-- For `0 < U₀ < U₁` and any `C^1` weight `ρ` on `[U₀, U₁]` with `ρ(U₀) = 1` and `ρ(U₁) = 0`,
`1 / log(U₁ / U₀) ≤ ∫_{U₀}^{U₁} t (ρ'(t))² dt`, with equality if and only if
`ρ(t) = log(U₁ / t) / log(U₁ / U₀)` on `[U₀, U₁]`. -/
theorem main :
    ∀ (U₀ U₁ : ℝ) (ρ ρ' : ℝ → ℝ),
      0 < U₀ →
      U₀ < U₁ →
      ρ U₀ = 1 →
      ρ U₁ = 0 →
      (∀ t ∈ Set.Icc U₀ U₁, HasDerivAt ρ (ρ' t) t) →
      ContinuousOn ρ' (Set.Icc U₀ U₁) →
      (1 / Real.log (U₁ / U₀) ≤ ∫ t in U₀..U₁, t * (ρ' t) ^ 2) ∧
      ((∫ t in U₀..U₁, t * (ρ' t) ^ 2 = 1 / Real.log (U₁ / U₀)) ↔
        ∀ t ∈ Set.Icc U₀ U₁, ρ t = Real.log (U₁ / t) / Real.log (U₁ / U₀)) := by
  sorry

end OMA.S_mo_294598
