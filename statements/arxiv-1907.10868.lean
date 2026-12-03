import Mathlib

/-!
# A sequence of integers that are not norms from `ℚ(i)`

Source: https://arxiv.org/abs/1907.10868, Lemma `lem:el` (Lie Fu and Charles Vial, "A motivic
global Torelli theorem for isogenous K3 surfaces"): let `m₁ := 1` and `m_{j+1} := ∏_{l=1}^{j}
(2m_l⁴ + 1)`. Then for any `j`, `2m_j⁴ + 1 ∉ Nℚ(i)^×`, and for any `j ≠ k`,
`(2m_j⁴ + 1)/(2m_k⁴ + 1) ∉ Nℚ(i)^×`, where `Nℚ(i) = {x² + y² | (x, y) ≠ (0, 0) ∈ ℚ²}`.

Conventions: the sequence is indexed from `0` here: `m 0 = 1` is the paper's `m₁`, and
`m (j + 1) = ∏_{l=0}^{j} (2 (m l)⁴ + 1)` is the paper's `m_{j+2} = ∏_{l=1}^{j+1} (2m_l⁴ + 1)`.
Membership in `Nℚ(i)^×` is written out as `∃ x y : ℚ, (x, y) ≠ (0, 0) ∧ x² + y² = …`.

Not stated: the paper's motivic global Torelli theorem for isogenous K3 surfaces and its other
results.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1907_10868

/-- `m 0 = 1` and `m (j + 1) = ∏_{l ≤ j} (2 (m l)⁴ + 1)`. -/
def m : ℕ → ℕ
  | 0 => 1
  | j + 1 => ∏ l : Fin (j + 1), (2 * m l ^ 4 + 1)

/-- No `2 (m j)⁴ + 1` and no quotient `(2 (m j)⁴ + 1)/(2 (m k)⁴ + 1)` with `j ≠ k` is a sum of two
rational squares (not both zero). -/
theorem main : (∀ j : ℕ, ¬ ∃ x y : ℚ, (x, y) ≠ (0, 0) ∧
      x ^ 2 + y ^ 2 = ((2 * m j ^ 4 + 1 : ℕ) : ℚ)) ∧
    (∀ j k : ℕ, j ≠ k → ¬ ∃ x y : ℚ, (x, y) ≠ (0, 0) ∧
      x ^ 2 + y ^ 2 = ((2 * m j ^ 4 + 1 : ℕ) : ℚ) / ((2 * m k ^ 4 + 1 : ℕ) : ℚ)) := by
  sorry

end OMA.S_arxiv_1907_10868
