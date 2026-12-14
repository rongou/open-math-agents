import Mathlib

namespace OMA.S_mo_321194

/-- The quadratic surface function `‖x - μ_j‖² - ‖x - μ_j'‖²` separating Voronoi cells. -/
noncomputable def voronoiSurface {d k : ℕ}
    (x : EuclideanSpace ℝ (Fin d))
    (μ : Fin k → EuclideanSpace ℝ (Fin d))
    (j j' : Fin k) : ℝ :=
  ‖x - μ j‖ ^ 2 - ‖x - μ j'‖ ^ 2

/-- Point `x` belongs to the Voronoi cell of center `j` under centers `μ`. -/
def inVoronoiCell {d k : ℕ}
    (x : EuclideanSpace ℝ (Fin d))
    (μ : Fin k → EuclideanSpace ℝ (Fin d))
    (j : Fin k) : Prop :=
  ∀ j' : Fin k, ‖x - μ j‖ ≤ ‖x - μ j'‖

/-- Two sets of `k` cluster centers induce the same Voronoi partition on `n` points in `ℝ^d`
whenever they agree on the signs of all `n * k.choose 2` quadratic surfaces
`‖x_i - μ_j‖² - ‖x_i - μ_j'‖² = 0` (`j < j'`); moreover, the arrangement complexity bound
`(n * k.choose 2)^(d * k)` is `O(n^(d * k))` for fixed `k`, and `O(n^(3 * d * k))` when `k ≤ c * n`. -/
theorem main :
    (∀ (d n k : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
      (μ₁ μ₂ : Fin k → EuclideanSpace ℝ (Fin d)),
      (∀ (i : Fin n) (j j' : Fin k), j < j' →
        (voronoiSurface (x i) μ₁ j j' ≤ 0 ↔ voronoiSurface (x i) μ₂ j j' ≤ 0) ∧
        (0 ≤ voronoiSurface (x i) μ₁ j j' ↔ 0 ≤ voronoiSurface (x i) μ₂ j j')) →
      ∀ (i : Fin n) (j : Fin k),
        inVoronoiCell (x i) μ₁ j ↔ inVoronoiCell (x i) μ₂ j) ∧
    (∀ (d k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((n : ℝ) * (Nat.choose k 2 : ℝ)) ^ (d * k) ≤ C * (n : ℝ) ^ (d * k)) ∧
    (∀ (d : ℕ) (c : ℝ), 0 ≤ c → ∀ (n k : ℕ), (k : ℝ) ≤ c * (n : ℝ) →
      ((n : ℝ) * (Nat.choose k 2 : ℝ)) ^ (d * k) ≤
        (c ^ 2 / 2) ^ (d * k) * (n : ℝ) ^ (3 * d * k)) := by
  sorry

end OMA.S_mo_321194
