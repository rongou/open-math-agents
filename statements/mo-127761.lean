import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
# Wilkinson's matrix and its exact 2^(n - 1) LU growth factor

Source: https://mathoverflow.net/questions/127761 (question body: "The growth
factor achieves its upper bound of ρ_n = 2^{n-1}").

For `n ≥ 1`, Wilkinson's `n × n` real matrix `W` has `1` on the diagonal and
in the last column, `-1` strictly below the diagonal (outside the last column),
and `0` elsewhere. We prove that:
1. `|W i j| ≤ 1` for all `i, j : Fin n` (and `W 0 0 = 1`);
2. `W = L * U` where `L` is unit lower triangular (`L i i = 1`, `L i j = 0` for
   `i < j`, `|L i j| ≤ 1`) and `U` is upper triangular (`U i j = 0` for `j < i`);
3. the last entry of `U` satisfies `U ⟨n - 1, _⟩ ⟨n - 1, _⟩ = 2 ^ (n - 1)`,
   realizing the `2^{n - 1}` growth factor.

Credit: @yhay81

Not stated: Wilkinson's backward error bound in floating-point arithmetic or
the probability distribution of the growth factor on random matrices.
-/

namespace OMA.S_mo_127761

/-- Wilkinson's `n × n` matrix with entries in `{-1, 0, 1}` and growth factor `2^{n - 1}`. -/
def wilkinsonMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j ∨ j.val = n - 1 then 1 else if j.val < i.val then -1 else 0

/-- The unit lower-triangular factor `L` in the LU factorization of `wilkinsonMatrix n`. -/
def wilkinsonL (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 1 else if j.val < i.val then -1 else 0

/-- The upper-triangular factor `U` in the LU factorization of `wilkinsonMatrix n`. -/
def wilkinsonU (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j.val = n - 1 then (2 : ℝ) ^ i.val else if i = j then 1 else 0

/-- For `n ≥ 1`, `wilkinsonMatrix n` has all entries bounded by `1`, admits the
exact LU factorization `W = L * U` with unit lower-triangular `L` and
upper-triangular `U`, and achieves `U_{n-1, n-1} = 2^{n-1}`. -/
theorem main :
    ∀ (n : ℕ) (hn : 1 ≤ n),
      (∀ i j : Fin n, |wilkinsonMatrix n i j| ≤ 1) ∧
      (∀ i : Fin n, wilkinsonL n i i = 1) ∧
      (∀ i j : Fin n, i.val < j.val → wilkinsonL n i j = 0) ∧
      (∀ i j : Fin n, j.val < i.val → wilkinsonU n i j = 0) ∧
      wilkinsonL n * wilkinsonU n = wilkinsonMatrix n ∧
      wilkinsonU n ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = (2 : ℝ) ^ (n - 1) := by
  sorry

end OMA.S_mo_127761
