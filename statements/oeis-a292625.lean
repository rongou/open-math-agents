import Mathlib

/-!
The A292625 conjecture asks for the limiting shape of the inverse hyperbolic
sine scatterplot of triangular prefixes. The horizontal coordinate is the
flattened one-based index. Both coordinates use the same normalization by
the prefix length, which preserves angles. The source calls the limiting
plot a point continuation. Here convergence means Hausdorff convergence of
the point sets. The sector may have any apex, axis direction and positive
radius. Its opening angle is 2π/9. Its radius is measured in the Euclidean
metric. The product metric gives the same Hausdorff convergence in the plane.

The row entries use the explicit formula of Max Alekseyev in the OEIS entry.
Source: https://oeis.org/A292625
-/

namespace OMA.S_oeis_a292625

open Filter
open scoped Topology

def triangular (n : ℕ) : ℕ := n * (n + 1) / 2

def base (i : ℕ) : ℝ := 2 ^ (i + 2) + 1

noncomputable def row (n j : ℕ) : ℝ :=
  if j = 0 then
    (-1 : ℝ) ^ (n + 1) *
      ((∏ i ∈ Finset.range n, base i) - 2 ^ (triangular n + n - 1))
  else
    (-1 : ℝ) ^ (n + j + 1) *
      ∑ s ∈ (Finset.range n).powersetCard (n - j), ∏ i ∈ s, base i

noncomputable def point (m n j : ℕ) : ℝ × ℝ :=
  (((triangular (n - 1) : ℝ) + j + 1) / triangular m,
    Real.arsinh (row n j) / triangular m)

def cloud (m : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ n j : ℕ, 1 ≤ n ∧ n ≤ m ∧ j < n ∧ p = point m n j}

def axisX (c u p : ℝ × ℝ) := u.1 * (p.1-c.1) + u.2 * (p.2-c.2)
def axisY (c u p : ℝ × ℝ) := -u.2 * (p.1-c.1) + u.1 * (p.2-c.2)

def sector (c u : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ axisX c u p ∧ |axisY c u p| ≤ Real.tan (Real.pi/9) * axisX c u p ∧
       axisX c u p ^ 2 + axisY c u p ^ 2 ≤ r^2}

theorem main :
    ∃ (c u : ℝ × ℝ) (r : ℝ), u.1 ^ 2 + u.2 ^ 2 = 1 ∧ 0 < r ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
        (∀ p ∈ cloud m, ∃ q ∈ sector c u r, dist p q < ε) ∧
        (∀ q ∈ sector c u r, ∃ p ∈ cloud m, dist q p < ε) := by
  sorry

end OMA.S_oeis_a292625
