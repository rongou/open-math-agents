import Mathlib

/-!
# Quadratic jump at a node between signed Hermite intervals

Xinyu Wu and Jiansong Deng, *The Dimension Landscape of Bivariate C² Splines*,
Lemma A.12, with the common node translated to zero as in its proof.
https://arxiv.org/abs/2610.27814

The two cubic pieces vanish at the node and share its slope. Their second
and third derivatives are expressed in the signed lengths and endpoint
slopes as in (A.49). The conclusion is (A.59) under both Hermite equations
(A.50) and (A.51), including nodes where the signed lengths sum to zero.
-/

namespace OMA.S_arxiv_2610_27814

noncomputable def cubic (r m s t : ℝ) : ℝ := r * t + m * t ^ 2 / 2 + s * t ^ 3 / 6

noncomputable def companion (z k r m s t : ℝ) : ℝ :=
  (z + k * t) * (r + m * t + s * t ^ 2 / 2) - 3 * k * cubic r m s t
    - (r + m * t + s * t ^ 2 / 2) ^ 2
    + (3 / 2) * cubic r m s t * (m + s * t)

theorem main : ∀ (a b rLeft r rRight z l k : ℝ), a ≠ 0 → b ≠ 0 →
    rLeft / a + 2 * (1 / a + 1 / b) * r + rRight / b = 2 * (k - l) →
    (r + rRight) / b ^ 2 - (rLeft + r) / a ^ 2 = (k - l) * (1 / b - 1 / a) →
    ∀ t : ℝ,
      companion z k r (-(4 * r + 2 * rRight) / b) (6 * ((r + rRight) / b ^ 2)) t -
      companion z l r ((2 * rLeft + 4 * r) / a) (6 * ((rLeft + r) / a ^ 2)) t -
      (k - l) * ((3 * z * (1 / b - 1 / a) + k + l) * t ^ 2 - 4 * z * t) =
        (3 / 2) * (k - l) * (rLeft / a - rRight / b) * t ^ 2 := by
  sorry

end OMA.S_arxiv_2610_27814
