import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Absolute convergence of the `n`-dimensional Riemann theta series

Source: https://mathoverflow.net/questions/234646 (question body).
The question considers the `n`-dimensional Riemann theta sum `∑_{x ∈ ℤ^n} exp(-xᵀ M x)` for
large positive-definite matrices `M`. We formalize the convergence of this series: for any
`n : ℕ` and real matrix `M : Matrix (Fin n) (Fin n) ℝ` satisfying the coercivity (positive
definiteness) bound `∃ c > 0, ∀ v : Fin n → ℝ, c * ∑ i, (v i) ^ 2 ≤ dotProduct v (M.mulVec v)`,
the series `fun x : Fin n → ℤ => Real.exp (-(dotProduct (fun i => (x i : ℝ)) (M.mulVec (fun i => (x i : ℝ)))))`
is `Summable`.
Credit: @yhay81

Not stated here: the open question of the large-`n` asymptotics of the Riemann theta function
for Toeplitz matrices `M` under scaling `K^{-n}`, and the continuous unit-circle integral variant.
-/

namespace OMA.S_mo_234646

theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      (∃ c : ℝ, 0 < c ∧ ∀ v : Fin n → ℝ, c * ∑ i : Fin n, (v i) ^ 2 ≤ dotProduct v (M.mulVec v)) →
      Summable (fun x : Fin n → ℤ =>
        Real.exp (-(dotProduct (fun i => (x i : ℝ)) (M.mulVec (fun i => (x i : ℝ)))))) := by
  sorry

end OMA.S_mo_234646
