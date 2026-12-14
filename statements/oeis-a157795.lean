import Mathlib

/-!
# Growth of triangle-free subsets of a triangular grid

Source: https://oeis.org/A157795
Reference: Polymath, Density Hales-Jewett and Moser numbers,
https://arxiv.org/abs/1002.0374.

In two coordinates an upward triangle is a corner of the stated
orientation. The corners theorem gives density tending to zero.
For the lower bound, the values x+2y on a corner form a three-term
progression. A Behrend set in the middle range of this linear form
gives n^(2-o(1)) grid points.
-/

namespace OMA.S_oeis_a157795

def Admissible (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ u ∈ S, u.1 + u.2 ≤ n) ∧
  ∀ x y r : ℕ, 0 < r → (x, y) ∈ S → (x + r, y) ∈ S → (x, y + r) ∉ S

noncomputable def maximum (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (ℕ × ℕ), Admissible n S ∧ S.card = k}

theorem main :
    maximum 2 = 4 ∧
    Filter.Tendsto
      (fun n : ℕ => (maximum n : ℝ) / ((n : ℝ) + 1) ^ 2)
      Filter.atTop (nhds 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (2 - ε) ≤ (maximum n : ℝ)) := by
  sorry

end OMA.S_oeis_a157795
