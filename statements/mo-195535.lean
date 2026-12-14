import Mathlib.Analysis.PSeries

/-!
# Harmonic block-stacking recurrence and unbounded overhang

Source: https://mathoverflow.net/questions/195535 (question body).
The question concerns the maximum overhang problem for stacks of uniform unit-length blocks.
We formalize the classical greedy harmonic stack: placing the top block with right edge
`blockEdge 0 = 0` and each subsequent block `k + 1` with right edge at
`blockEdge (k + 1) = blockEdge k - 1 / (2 * (k + 1))` (with center of mass of block `j` at
`blockEdge j - 1 / 2`):
(1) for every `k : ℕ`, `blockEdge (k + 1)` equals the center of mass of the top `k + 1` blocks,
i.e., `((∑ j ∈ Finset.range (k + 1), (blockEdge j - 1 / 2)) / (k + 1 : ℝ)) = blockEdge (k + 1)`;
(2) for every `n : ℕ`, the total overhang `-blockEdge n` equals
`(1 / 2) * ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1 : ℝ)`;
(3) the overhang is unbounded: `∀ M : ℝ, ∃ n : ℕ, M < -blockEdge n`.
Credit: @yhay81

Not stated here: the open problem of determining the limiting curve ("oil lamp" shape) for
optimal asymmetric multi-block-per-row stacks in Paterson-Zwick's maximum overhang constructions.
-/

namespace OMA.S_mo_195535

noncomputable def blockEdge : ℕ → ℝ
  | 0 => 0
  | k + 1 => blockEdge k - 1 / (2 * ((k : ℝ) + 1))

theorem main :
    (∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1), (blockEdge j - 1 / 2)) / ((k : ℝ) + 1) =
        blockEdge (k + 1)) ∧
    (∀ n : ℕ,
      -blockEdge n = (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)) ∧
    (∀ M : ℝ, ∃ n : ℕ, M < -blockEdge n) := by
  sorry

end OMA.S_mo_195535
