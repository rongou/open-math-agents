import OMAStatements.S_oeis_a371898

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a371898.R1: the column exponential generating function and the derangement sum of A371898

A371898 is the triangle `T(n,k) = n k (T(n-1,k-1) + T(n-1,k))` with `T(n,0) = 1`.  Werner
Schulte's two conjectures of Apr 11 2024 are the two conjuncts of `main`:

* `H1`: the exponential generating function of column `k`, multiplied by
  `Prod_{i<=k} (1 - i t)`, is `k! t^k exp t`.
* `H2`: the alternating row sum `Sum_k (-1)^(n-k) T(n,k)` is the number of derangements of `n`.

`H1` identifies each column with a closed series; `H2` is the row sum, which is
`numDerangements n`.  Both are stated for all `k` and all `n` in the offset zero of the triangle.
-/

namespace OMA.R_oeis_a371898_R1

open OMA.S_oeis_a371898

/-- Step H1: the column exponential generating function -/
def H1 : Prop :=
  (∀ k : ℕ, PowerSeries.mk (fun n => (T n k : ℚ) / (n.factorial : ℚ)) * ∏ i ∈ Finset.range (k + 1), (1 - (i : PowerSeries ℚ) * PowerSeries.X) = (k.factorial : PowerSeries ℚ) * PowerSeries.X ^ k * PowerSeries.exp ℚ)

/-- Step H2: the alternating row sum equals the derangement number -/
def H2 : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (T n k : ℤ) = (numDerangements n : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a371898.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a371898_R1
