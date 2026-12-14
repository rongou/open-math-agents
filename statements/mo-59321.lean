import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Content-sum formula and transpose antisymmetry of the cut-and-join eigenvalue

Source: https://mathoverflow.net/questions/59321 (question body: the
cut-and-join eigenvalue `κ_ν = ∑_{i=1}^{l(ν)} ν_i (ν_i - 2i + 1)`).

In 0-indexed coordinates for a `YoungDiagram` `ν`, the row lengths are
`ν.rowLen i` for `i ∈ Finset.range (ν.colLen 0)`, so the 1-indexed factor
`ν_k - 2k + 1` becomes `(ν.rowLen i : ℤ) - 2 * i - 1`. We prove that:
1. `κ_ν` equals twice the sum of box contents `2 * ∑ b ∈ ν.cells, ((b.2 : ℤ) - (b.1 : ℤ))`;
2. `κ_{ν.transpose} = -κ_ν`.

Credit: @yhay81

Not stated: the cut-and-join differential operator `Δ`, Schur-function
eigenfunction identities, or infinite-product formulas for `H(t)`.
-/

open scoped BigOperators

namespace OMA.S_mo_59321

/-- The cut-and-join eigenvalue `κ_ν` of a Young diagram `ν` in 0-indexed form. -/
def cutAndJoinEigenvalue (ν : YoungDiagram) : ℤ :=
  ∑ i ∈ Finset.range (ν.colLen 0),
    (ν.rowLen i : ℤ) * ((ν.rowLen i : ℤ) - 2 * (i : ℤ) - 1)

/-- `κ_ν` equals twice the sum of box contents of `ν`, and negates under
conjugation `ν.transpose`. -/
theorem main :
    ∀ ν : YoungDiagram,
      cutAndJoinEigenvalue ν = 2 * ∑ b ∈ ν.cells, ((b.2 : ℤ) - (b.1 : ℤ)) ∧
      cutAndJoinEigenvalue ν.transpose = -cutAndJoinEigenvalue ν := by
  sorry

end OMA.S_mo_59321
