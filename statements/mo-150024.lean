import Mathlib

open MeasureTheory Set
open scoped BigOperators

namespace OMA.S_mo_150024

/-- The integral representation of the normalized second order derivative in the source. -/
noncomputable def besselRatio (x : ℝ) : ℝ :=
  (∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-x * Real.cosh t)) /
    (∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t))

/-- The weight after canceling the common exponential factor from the ratio. -/
noncomputable def weight (x t : ℝ) : ℝ :=
  Real.exp (-(2 * x) * Real.sinh (t / 2) ^ 2)

/-- Right endpoint quadrature, with the same weights for both moments. -/
noncomputable def meshMoment (k : ℕ) (x h : ℝ) (n : ℕ) : ℝ :=
  h * ∑ j ∈ Finset.range n,
    (h * ((j + 1 : ℕ) : ℝ)) ^ k * weight x (h * ((j + 1 : ℕ) : ℝ))

/-- An elementary upper bound for the discarded tail of moment k. -/
noncomputable def tailBound (k : ℕ) (x R : ℝ) : ℝ :=
  (weight (x / 2) R * Real.exp (1 / 4)) *
    ((k.factorial : ℝ) / (Real.sqrt x / 2) ^ (k + 1))

/--
A numerical evaluation formula for MathOverflow 150024.
For any positive argument, choose a cutoff R = h*n and use one weighted
mean of the squared mesh nodes. The displayed error bound uses only the
normalizing sum, the mesh size, and elementary functions at the cutoff.
The sinh form of the weight avoids subtracting nearly equal values near zero.
The ratio of mesh moments can be evaluated as a single weighted mean:
accumulate the weight and the weighted squared node together, and cancel
the common mesh spacing. For fixed x, increase the cutoff to reduce the
tail terms, then refine the mesh at that cutoff to reduce the mesh term.
The source integral representation is also DLMF 10.32.9 after taking the
second derivative with respect to the order at zero.
-/
theorem main :
    ∀ (x h : ℝ) (n : ℕ), 0 < x → 0 < h → 0 < n →
    let R := h * (n : ℝ)
    let D := meshMoment 0 x h n
    let N := meshMoment 2 x h n
    0 < D ∧
      |N / D - besselRatio x| ≤
        (2 * h * R ^ 2 + tailBound 2 x R + R ^ 2 * tailBound 0 x R) / D := by
  sorry

end OMA.S_mo_150024
