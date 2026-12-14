import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Subregular nilpotent Jordan matrix of block sizes `(n - 1, 1)`

Source: https://mathoverflow.net/questions/434704, question body ("a subregular nilpotent
central character $\chi$ (i.e. $\chi$ is a nilpotent matrix whose Jordan normal form has
two blocks of size $n - 1$ and $1$)").

For any `n ≥ 2` and nontrivial ring `R`, we define the `n × n` subregular Jordan matrix
`subregularJordan R n : Matrix (Fin n) (Fin n) R` with `(i, j)`-entry `1` if
`i.1 + 1 = j.1 ∧ j.1 < n - 1` and `0` otherwise (a Jordan block of size `n - 1` together
with a `1 × 1` block of `0`), and state:
1. `(subregularJordan R n) ^ (n - 1) = 0` (nilpotency of index at most `n - 1`),
2. `(subregularJordan R n).trace = 0` (lies in `sl_n`), and
3. when `n ≥ 3`, `(subregularJordan R n) ^ (n - 2) ≠ 0` (exact nilpotency index `n - 1`).

Credit: @yhay81

Not stated here: characters of simple `sl_n`-modules in positive characteristic with
subregular nilpotent central character.
-/

namespace OMA.S_mo_434704

def subregularJordan (R : Type) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.1 + 1 = j.1 ∧ j.1 < n - 1 then 1 else 0

theorem main :
    ∀ (R : Type) [Ring R] [Nontrivial R] (n : ℕ), 2 ≤ n →
      (subregularJordan R n) ^ (n - 1) = 0 ∧
      (subregularJordan R n).trace = 0 ∧
      (3 ≤ n → (subregularJordan R n) ^ (n - 2) ≠ 0) := by
  sorry

end OMA.S_mo_434704
