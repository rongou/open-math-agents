import Mathlib

/-!
# S-matrix conjecture: status?

Source: https://mathoverflow.net/questions/105722
Credit: @Rickxscz

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The MathOverflow question asks for the status of the S-matrix conjecture (Problem 7 of the
linked survey). The accepted restatement there (Drnovšek, *On the S-matrix conjecture*,
arXiv:1306.6786) is:

> If `A` is a nonsingular `n × n` matrix with all entries in the interval `[0, 1]`, then
> `‖A⁻¹‖_F ≥ 2n / (n + 1)`, with equality if and only if `A` is an S-matrix.

Conventions (following Drnovšek, arXiv:1306.6786):
- The Frobenius norm of a real matrix is `‖A‖_F = (∑_{i,j} a_{i,j}²)^(1/2)`.
- A Hadamard matrix of order `n + 1` is a `{-1, 1}`-matrix `H` with `H Hᵀ = (n + 1) I`,
  taken in normalized form with first row and column all `1`.
- An S-matrix of order `n` is the `{0, 1}`-matrix obtained from such an `H` by changing
  `1`s to `0`s and `-1`s to `1`s in the core submatrix (deleting the first row and column):
  entrywise, `S_{ij} = (1 - H_{ij}) / 2` for the remaining indices.
-/

namespace OMA.S_mo_105722

/-- The Frobenius norm of a real matrix: `‖A‖_F = (∑_{i,j} (A i j)²)^(1/2)`. -/
noncomputable def frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j) ^ 2)

/-- `S` is an S-matrix of order `n`: it is obtained from a normalized Hadamard matrix
of order `n + 1` (entries `±1`, `H * Hᵀ = (n + 1) • I`, first row and column all `1`)
by flipping signs in the core submatrix (`1 ↦ 0`, `-1 ↦ 1`) and deleting the first
row and column. -/
def IsSMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    H * H.transpose = ((n : ℝ) + 1) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∧
    (∀ j, H 0 j = 1) ∧ (∀ i, H i 0 = 1) ∧
    ∀ i j : Fin n, S i j = (1 - H i.succ j.succ) / 2

/-- The S-matrix conjecture (Sloane–Harwit, 1976): for every nonsingular real matrix
`A` with all entries in `[0, 1]`, `‖A⁻¹‖_F ≥ 2n / (n + 1)`, with equality if and only
if `A` is an S-matrix. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
      2 * (n : ℝ) / ((n : ℝ) + 1) ≤ frobNorm A⁻¹ ∧
        (frobNorm A⁻¹ = 2 * (n : ℝ) / ((n : ℝ) + 1) ↔ IsSMatrix A) := by
  sorry

end OMA.S_mo_105722
