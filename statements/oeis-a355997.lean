import Mathlib

/-!
# OEIS A355997. Fixed orthoplex polyominoes in codimension four

Source: https://oeis.org/A355997
Credit: @retiredrats

Use the equivalent model of face-connected unit cells in a binary cube.
A set using all coordinates has a unique translate in that cube. For a
connected set, varying a coordinate forces an edge in that coordinate
direction, so using all coordinates is equivalent to full affine dimension.
-/

namespace OMA.S_oeis_a355997

/-- Two unit cells in the binary cube share a face when one coordinate differs. -/
def cubeGraph (d : ℕ) : SimpleGraph (Fin d → Fin 2) where
  Adj x y := ∃ i : Fin d, x i ≠ y i ∧ ∀ j : Fin d, j ≠ i → x j = y j
  symm := by
    constructor
    rintro x y ⟨i, hne, heq⟩
    exact ⟨i, hne.symm, fun j hj => (heq j hj).symm⟩
  loopless := by
    constructor
    rintro x ⟨i, hne, _⟩
    exact hne rfl

/-- Count normalized cell sets of size n and full dimension d, with fixed axes. -/
noncomputable def polyominoCount (n d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun cells : Finset (Fin d → Fin 2) =>
    cells.card = n ∧
    ((cubeGraph d).induce (cells : Set (Fin d → Fin 2))).Connected ∧
    ∀ i : Fin d, ∃ x ∈ cells, ∃ y ∈ cells, x i ≠ y i).card

/-- The diagonal T(n,n-4), including the rows where the formula has negative exponents. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    (polyominoCount n (n - 4) : ℚ) =
      2 ^ ((n : ℤ) - 7) * (n : ℚ) ^ ((n : ℤ) - 9) *
        ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) *
        ((n : ℚ) ^ 6 - 14 * (n : ℚ) ^ 5 + 65 * (n : ℚ) ^ 4 -
          189 * (n : ℚ) ^ 3 + 594 * (n : ℚ) ^ 2 - 1305 * (n : ℚ) + 6832) / 6 := by
  sorry

end OMA.S_oeis_a355997
