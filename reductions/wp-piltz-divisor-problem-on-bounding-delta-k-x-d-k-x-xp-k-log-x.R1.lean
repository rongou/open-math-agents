import OMAStatements.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x

-- Reduction wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x.R1 of wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x
-- Credit: @Oceanswave

/-!
# Integer-Grid and Unit-Fraction Exponent Discretization for the Piltz Divisor Problem

Applies two analytic reductions to `wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x`
(the Piltz divisor problem `D_k(x) - x P_k(log x) = O(x^{(k-1)/(2k) + ε})`):
1. Discretizes the continuous exponent `ε > 0` to unit fractions `1 / (m + 1)` (`m : ℕ`) and
   eliminates `Asymptotics.IsBigO` and `Filter.atTop` in favor of explicit constants `(C, N₀)`.
2. Discretizes the continuous real variable `x : ℝ` to natural numbers `N : ℕ`: uses
   `Dk k x = Dk k ⌊x⌋₊` and bounds the main-term discretization error
   `|N * P(log N) - x * P(log x)|` by `O((log x)^(k - 1))` via `log(x / N) ≤ 1 / N` and
   elementary polynomial power-difference bounds, then absorbs `(log x)^(k - 1)` into
   `x^{(k-1)/(2k) + ε}` via `isLittleO_log_rpow_rpow_atTop`.
-/

open OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x (Dk)
open Filter Asymptotics

namespace OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1

def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧
    ∀ m : ℕ, ∃ (C : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      |Dk k (N : ℝ) - (N : ℝ) * P.eval (Real.log (N : ℝ))| ≤
        C * (N : ℝ) ^ (((k : ℝ) - 1) / (2 * k) + 1 / ((m : ℝ) + 1))) →
  (∀ k : ℕ, 2 ≤ k → ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧
    ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => Dk k x - x * P.eval (Real.log x)) =O[atTop]
        (fun x : ℝ => x ^ (((k : ℝ) - 1) / (2 * k) + ε)))

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧
    ∀ m : ℕ, ∃ (C : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      |Dk k (N : ℝ) - (N : ℝ) * P.eval (Real.log (N : ℝ))| ≤
        C * (N : ℝ) ^ (((k : ℝ) - 1) / (2 * k) + 1 / ((m : ℝ) + 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1
