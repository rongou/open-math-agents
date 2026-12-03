import Mathlib

/-!
# Inverses of the exponent matrices of loop and chain potentials

Source: https://arxiv.org/abs/2304.13823, the Lemma labelled `matrix_inverses` (Louis Esser,
"Minimal log discrepancies of hypersurface mirrors"), stated in the paper without proof ("may
be readily computed via a cofactor expansion").

The loop potential `x₁^{b₁}x₂ + ⋯ + x_{k-1}^{b_{k-1}}x_k + x_k^{b_k}x₁` and the chain potential
`x₁^{b₁}x₂ + ⋯ + x_{k-1}^{b_{k-1}}x_k + x_k^{b_k}` have exponent matrices `A_loop` (diagonal
`b₁, …, b_k`, a `1` right of the diagonal in rows `1, …, k-1`, and a `1` in the bottom-left
corner) and `A_chain` (the same without the corner `1`). The lemma:
`A_loop⁻¹ = (b₁ ⋯ b_k + (-1)^{k-1})⁻¹ · (m_{ij})`, where entry `(i, j)` is `(-1)^{(j - i) mod k}`
times the product of `b_t` over the cyclic interval `t = j+1, …, i-1` (row 1 reads
`b₂ ⋯ b_k, -b₃ ⋯ b_k, …, (-1)^{k-2} b_k, (-1)^{k-1}`); and
`A_chain⁻¹ = (b₁ ⋯ b_k)⁻¹ · (m'_{ij})`, where `m'_{ij} = 0` for `i > j` and for `i ≤ j` it is
`(-1)^{j-i}` times the product of the `b_t` with `t < i` or `t > j` (row 1 reads
`b₂ ⋯ b_k, -b₃ ⋯ b_k, …, (-1)^{k-1}`).

Conventions: indices are `0`-based (`Fin k`, with arithmetic modulo `k` for the cyclic
intervals); the entries `b` are rationals (in the paper they are integers `≥ 2`); the matrix
inverse is Mathlib's `⁻¹`. We assume `k ≥ 2` (for `k = 1` the corner and the diagonal
coincide) and that the scalar inverted in each formula is nonzero.

Credit: @yhay81

Not stated: the paper's results on minimal log discrepancies of hypersurfaces.
-/

namespace OMA.S_arxiv_2304_13823

/-- The exponent matrix of the loop potential. -/
def Aloop (k : ℕ) [NeZero k] (b : Fin k → ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  fun i j => if j = i then b i else if j = i + 1 then 1 else 0

/-- The paper's formula for `A_loop⁻¹`. -/
def Mloop (k : ℕ) [NeZero k] (b : Fin k → ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  fun i j => (-1) ^ ((j - i : Fin k) : ℕ) *
    (∏ t ∈ Finset.range ((i - 1 - j : Fin k) : ℕ), b (j + 1 + Fin.ofNat k t)) /
      (∏ t, b t + (-1) ^ (k - 1))

/-- The exponent matrix of the chain potential. -/
def Achain (k : ℕ) (b : Fin k → ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  fun i j => if j = i then b i else if (j : ℕ) = i + 1 then 1 else 0

/-- The paper's formula for `A_chain⁻¹`. -/
def Mchain (k : ℕ) (b : Fin k → ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  fun i j => if i ≤ j then
    (-1) ^ ((j : ℕ) - i) * (∏ t ∈ Finset.univ.filter (fun t => t < i ∨ j < t), b t) / ∏ t, b t
    else 0

theorem main : ∀ (k : ℕ) [NeZero k], 2 ≤ k → ∀ b : Fin k → ℚ,
    (∏ t, b t + (-1) ^ (k - 1) ≠ 0 → (Aloop k b)⁻¹ = Mloop k b) ∧
    ((∀ t, b t ≠ 0) → (Achain k b)⁻¹ = Mchain k b) := by
  sorry

end OMA.S_arxiv_2304_13823
