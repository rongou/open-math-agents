import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Fin

namespace OMA.S_mo_218425

/--
MO 218425 asks for the joint distribution of the singular-value spacings
`x_i = σ_i - σ_{i+1}` (`1 ≤ i < m`, `m = min(n, p)`) of a Wishart matrix, given the
joint density of the ordered singular values `σ_1 ≥ σ_2 ≥ ⋯ ≥ σ_m ≥ 0`.

As shown in the accepted answer, one introduces the upper-triangular linear change of
variables `σ_i = σ_m + ∑_{k=i}^{m-1} x_k` (with `x_m = σ_m`), represented by the matrix
`T i j = 1` if `i ≤ j` and `0` otherwise on `Fin m`. This theorem formalizes all
ingredients of the change-of-variables formula:
1. The Jacobian determinant is `det T = 1`.
2. `T.mulVec` has explicit inverse `inv σ i = σ i - σ (i + 1)` (for `i + 1 < m`) and `σ i`
   for `i = m - 1`.
3. `T.mulVec` restricts to a bijection between `[0, ∞)^m` and the ordered singular-value
   cone `{σ : Fin m → ℝ | (∀ i, 0 ≤ σ i) ∧ Antitone σ}`.
4. For `i ≤ j`, each Vandermonde difference satisfies
   `(T.mulVec x) i - (T.mulVec x) j = ∑ k ∈ Finset.Ico i j, x k`, yielding the exact
   spacing joint density with unit Jacobian.

Credit: @yhay81
-/
theorem main :
    ∀ (m : ℕ),
      let T : Matrix (Fin m) (Fin m) ℝ := fun i j => if i ≤ j then (1 : ℝ) else 0
      let inv : (Fin m → ℝ) → (Fin m → ℝ) :=
        fun σ i => if h : (i : ℕ) + 1 < m then σ i - σ ⟨(i : ℕ) + 1, h⟩ else σ i
      T.det = 1 ∧
      (∀ x : Fin m → ℝ, inv (T.mulVec x) = x) ∧
      (∀ σ : Fin m → ℝ, T.mulVec (inv σ) = σ) ∧
      (∀ x : Fin m → ℝ,
        (∀ i : Fin m, 0 ≤ x i) ↔
          ((∀ i : Fin m, 0 ≤ T.mulVec x i) ∧ Antitone (T.mulVec x))) ∧
      (∀ (x : Fin m → ℝ) (i j : Fin m), i ≤ j →
        T.mulVec x i - T.mulVec x j = ∑ k ∈ Finset.Ico i j, x k) := by
  sorry

end OMA.S_mo_218425
