import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

/-!
# Uniqueness of the solution to switching coefficient SDEs

Source: https://mathoverflow.net/questions/476159
Credit: @yhay81

For the switching-coefficient SDE
`dX_t = (σ 1_{X_t > 1} + σ' 1_{0 < X_t ≤ 1}) dW_t` (`σ, σ' > 0`),
the question asks whether pathwise uniqueness holds.

We verify Nakao's (1972) pathwise-uniqueness criteria — uniform ellipticity and finite total
variation on `(0, ∞)` — for the diffusion coefficient `a(x) = σ 1_{(1, ∞)}(x) + σ' 1_{(0, 1]}(x)`:
1. Uniform ellipticity on `(0, ∞)`: `0 < min σ σ' ≤ a(x) ≤ max σ σ'` for all `x > 0`.
2. Exact total variation `|σ - σ'|` on `(0, ∞)`: for every finite strictly increasing
   partition `0 < x₀ < x₁ < ... < x_n`, `∑ k, |a(x_{k+1}) - a(x_k)| ≤ |σ - σ'|`, with
   equality whenever `x₀ ≤ 1 < x_n`.
3. Vanishing on `(-∞, 0]`: `a(x) = 0` for all `x ≤ 0`.
-/

namespace OMA.S_mo_476159

noncomputable def switchDiff (σ σ' x : ℝ) : ℝ :=
  if 1 < x then σ else if 0 < x then σ' else 0

theorem main :
    ∀ (σ σ' : ℝ), 0 < σ → 0 < σ' →
      (0 < min σ σ' ∧ ∀ x : ℝ, 0 < x → min σ σ' ≤ switchDiff σ σ' x ∧ switchDiff σ σ' x ≤ max σ σ') ∧
      (∀ x : ℝ, x ≤ 0 → switchDiff σ σ' x = 0) ∧
      (∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
        0 < x 0 → StrictMono x →
        (∑ k : Fin n, |switchDiff σ σ' (x k.succ) - switchDiff σ σ' (x k.castSucc)|) ≤ |σ - σ'| ∧
        (x 0 ≤ 1 → 1 < x (Fin.last n) →
          (∑ k : Fin n, |switchDiff σ σ' (x k.succ) - switchDiff σ σ' (x k.castSucc)|) = |σ - σ'|)) := by
  sorry

end OMA.S_mo_476159
