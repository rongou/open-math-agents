import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic

/-!
# Exact Mean of the Random Diagonal Sum in Hoeffding's Combinatorial CLT

Source: https://mathoverflow.net/questions/57629 (question body).
In stating Hoeffding's combinatorial central limit theorem for the random diagonal sum
`f(σ) = ∑_{i=1}^n a_{i, σ(i)}` over a uniformly random permutation `σ ∈ S_n`, the question
refers to centering `f(σ)` by its expectation `(1 / n) ∑_{i, j} a_{i, j}`. Equivalently,
summing over all `n!` permutations `σ ∈ S_n` gives
`∑_{σ ∈ S_n} ∑_{i} A_{i, σ(i)} = (n - 1)! * ∑_{i, j} A_{i, j}` for `n ≥ 1`.

Conventions: `A : Matrix (Fin n) (Fin n) ℝ`, `S_n` is `Equiv.Perm (Fin n)`, and `n ≥ 1`.

Credit: @yhay81

Not stated here: Bolthausen's Berry-Esseen remainder estimate, asymptotic normality, or
analogues of the combinatorial CLT for other group actions.
-/

namespace OMA.S_mo_57629

/-- For `n ≥ 1` and any `n × n` real matrix `A`, the sum of `∑ i, A i (σ i)` over all
permutations `σ ∈ S_n` equals `(n - 1)! * ∑ i, ∑ j, A i j`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n, A i (σ i) =
          ((n - 1).factorial : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j := by
  sorry

end OMA.S_mo_57629
