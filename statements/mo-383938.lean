import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# What are all the possible indices for the finite depth subfactors?

Source: https://mathoverflow.net/questions/383938 (question body: the discrete part
`{4 * cos(π / n)^2 | n ≥ 3}` of Jones's subfactor index set).
Credit: @yhay81

Define `jonesIndex (n : ℕ) : ℝ := 4 * (Real.cos (Real.pi / (n : ℝ))) ^ 2`. We state the basic
analytic properties of this discrete spectrum:
1. Initial exact values: `jonesIndex 3 = 1`, `jonesIndex 4 = 2`, and `jonesIndex 6 = 3`.
2. Strict monotonicity for `n ≥ 3`: `∀ m n : ℕ, 3 ≤ m → m < n → jonesIndex m < jonesIndex n`.
3. Strict upper bound: `∀ n : ℕ, 3 ≤ n → jonesIndex n < 4`.
4. Convergence to the continuous threshold:
   `Filter.Tendsto jonesIndex Filter.atTop (nhds 4)`.

Not stated here: Jones's index theorem for subfactors or the classification of finite-depth
subfactor indices above `4`.
-/

namespace OMA.S_mo_383938

/-- The `n`-th discrete Jones index value `4 * cos(π / n)^2`. -/
noncomputable def jonesIndex (n : ℕ) : ℝ :=
  4 * (Real.cos (Real.pi / (n : ℝ))) ^ 2

theorem main :
    jonesIndex 3 = 1 ∧
    jonesIndex 4 = 2 ∧
    jonesIndex 6 = 3 ∧
    (∀ m n : ℕ, 3 ≤ m → m < n → jonesIndex m < jonesIndex n) ∧
    (∀ n : ℕ, 3 ≤ n → jonesIndex n < 4) ∧
    Filter.Tendsto jonesIndex Filter.atTop (nhds 4) := by
  sorry

end OMA.S_mo_383938
