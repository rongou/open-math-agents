import Mathlib

/-!
# Deformed binomial coefficients from torus-link homology

Source: https://mathoverflow.net/questions/83962

Question (MathOverflow 83962). A referee showed the asker the recurrence for polynomials
`P_{n,k} ∈ ℚ[q, q⁻¹]`, `n ≥ 0`, `0 ≤ k ≤ n/2`:
`P_{0,0} = 1`, and for `n ≥ 1`
* `P_{n,k} = q P_{n-1,k-1} + q⁻¹ P_{n-1,k}` if `2k + 2 ≤ n`,
* `P_{n,k} = q P_{n-1,k-1} + (1/2)(1 + q⁻¹) P_{n-1,k}` if `2k + 1 = n`,
* `P_{n,k} = 2 P_{n-1,k-1}` if `2k = n`,
where `P_{n,k} = 0` for `k < 0`. The asker notes that `P_{n,k}(1) = binom(n, k)`, "so these are some
sort of deformed binomial coefficients", and asks whether they have a name.

`main` states the noted property `P_{n,k}(1) = binom(n, k)`.

Translation choices: `P n k q` is the value of `P_{n,k}` at a real `q` (the Laurent polynomial is
determined by its values at nonzero reals); `P n (k - 1)` is read as `0` when `k = 0`, and values
outside `0 ≤ k ≤ n/2` are `0` (they are never used by the recurrence inside that range).
-/

namespace OMA.S_mo_83962

/-- `P n k q`, the value of `P_{n,k}` at `q`. -/
noncomputable def P : ℕ → ℕ → ℝ → ℝ
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | n + 1, k, q =>
    let prev : ℝ := if k = 0 then 0 else P n (k - 1) q
    if 2 * k + 2 ≤ n + 1 then q * prev + q⁻¹ * P n k q
    else if 2 * k + 1 = n + 1 then q * prev + (1 / 2) * (1 + q⁻¹) * P n k q
    else if 2 * k = n + 1 then 2 * prev
    else 0

/-- The deformed binomial coefficients specialise to binomial coefficients at `q = 1`. -/
theorem main : ∀ n k : ℕ, 2 * k ≤ n → P n k 1 = (n.choose k : ℝ) := by
  sorry

end OMA.S_mo_83962
