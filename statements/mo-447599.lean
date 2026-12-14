import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Higher-order fractional Laplacian energy expressions for σ > 1

Source: https://mathoverflow.net/questions/447599

The asker considers the energy `‖u‖_E² = ∫_{ℝ^n} u (-Δ)^σ u dx = ∫_{ℝ^n} |ξ|^{2σ} |û(ξ)|² dξ`,
recalls the explicit expressions `∫ |∇u|²` for `σ = 1` and the Gagliardo seminorm for `σ ∈ (0, 1)`,
and asks for explicit expressions of `∫ u (-Δ)^σ u dx` when `σ > 1`.

Writing `σ = m + s` with `m ∈ ℕ` and `s ∈ [0, 1)`:
1. On the Fourier side in `ℝ^n`, the symbol factors as
   `|ξ|^{2(m + s)} |û(ξ)|² = |ξ|^{2s} (|ξ|^m |û(ξ)|)²` with `|ξ|^{2m} = (∑_j ξ_j²)^m`,
   which reduces the higher-order energy to the lower-order energy of `Δ^k u` (when `m = 2k`)
   or `∇(Δ^k u)` (when `m = 2k + 1`).
2. Explicitly in 1D for integer order `σ = m ∈ ℕ`, for any `u ∈ C^{2m}(ℝ)` whose derivatives of
   order `< 2m` vanish at the endpoints of `[a, b]`, `m`-fold integration by parts gives
   `∫_a^b u(x) * ((-1)^m * u^{(2m)}(x)) dx = ∫_a^b (u^{(m)}(x))² dx`.

Credit: @yhay81

Not stated: the multidimensional Plancherel identity and Gagliardo seminorm equivalence on `ℝ^n`.
-/

namespace OMA.S_mo_447599

theorem main :
    (∀ (n m : ℕ) (s : ℝ) (ξ : Fin n → ℝ) (uhat : ℝ),
      0 ≤ s →
      let r : ℝ := Real.sqrt (∑ j : Fin n, (ξ j) ^ 2)
      r ^ (2 * ((m : ℝ) + s)) * uhat ^ 2 = r ^ (2 * s) * (r ^ m * uhat) ^ 2 ∧
      r ^ (2 * m) = (∑ j : Fin n, (ξ j) ^ 2) ^ m) ∧
    (∀ (m : ℕ) (a b : ℝ) (u : ℝ → ℝ),
      a ≤ b →
      ContDiff ℝ ((2 * m : ℕ) : ℕ∞) u →
      (∀ k < 2 * m, iteratedDeriv k u a = 0 ∧ iteratedDeriv k u b = 0) →
      (∫ x in a..b, u x * ((-1 : ℝ) ^ m * iteratedDeriv (2 * m) u x)) =
        ∫ x in a..b, (iteratedDeriv m u x) ^ 2) := by
  sorry

end OMA.S_mo_447599
