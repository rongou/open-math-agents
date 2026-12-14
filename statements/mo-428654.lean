import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exact recovery and quantitative stability of standard metric landmarks in `ℝ^n`

Source: https://mathoverflow.net/questions/428654 (question body).
Credit: @yhay81

The question defines a metric landmark collection `(z_i)` as a finite set of points whose
distance map `x ↦ (d(x, z_i))` is injective, and a stable metric landmark collection as one
satisfying `c · d(x, y)² ≤ ∑_i (d(x, z_i) - d(y, z_i))²` for some constant `c > 0`.

We formalize the canonical `n + 1` landmarks `z₀ = 0` and `z_i = e_i` (standard basis vectors)
in `EuclideanSpace ℝ (Fin n)`:
1. Exact coordinate recovery: `x i = (dist x 0 ^ 2 + 1 - dist x (e_i) ^ 2) / 2`;
2. Injectivity of the distance map `x ↦ (dist x 0, fun i => dist x (e_i))`;
3. Quantitative stability on any bounded ball `‖x‖ ≤ R, ‖y‖ ≤ R` (`0 ≤ R`): there exists
   `c > 0` (explicitly `(2 * (R + 1) ^ 2 * (n + 1))⁻¹`) such that
   `c * dist x y ^ 2 ≤ (dist x 0 - dist y 0) ^ 2 + ∑ i, (dist x (e_i) - dist y (e_i)) ^ 2`.

Not stated here: orbit spaces `S/G` of compact Lie group representations, Alexandrov spaces,
or sectional curvature explosion on `S_prin/G`.
-/

namespace OMA.S_mo_428654

/-- Standard basis vector `e_i` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def stdBasis {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

/-- The `n + 1` standard landmarks `0, e_0, ..., e_{n-1}` in `ℝ^n` recover every coordinate
explicitly, distinguish all points, and satisfy a quantitative stability bound on every
closed ball of radius `R ≥ 0`. -/
theorem main :
    ∀ (n : ℕ),
      (∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
        x i = (dist x 0 ^ 2 + 1 - dist x (stdBasis i) ^ 2) / 2) ∧
      (∀ (x y : EuclideanSpace ℝ (Fin n)),
        dist x 0 = dist y 0 →
        (∀ i : Fin n, dist x (stdBasis i) = dist y (stdBasis i)) →
        x = y) ∧
      (∀ (R : ℝ), 0 ≤ R →
        ∃ c : ℝ, 0 < c ∧
          ∀ (x y : EuclideanSpace ℝ (Fin n)), ‖x‖ ≤ R → ‖y‖ ≤ R →
            c * dist x y ^ 2 ≤
              (dist x 0 - dist y 0) ^ 2 +
              ∑ i : Fin n, (dist x (stdBasis i) - dist y (stdBasis i)) ^ 2) := by
  sorry

end OMA.S_mo_428654
