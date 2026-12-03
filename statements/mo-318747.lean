import Mathlib

/-!
# MathOverflow 318747

Source: https://mathoverflow.net/questions/318747

The source: for `k ≥ 1`, the number of lattice points on the `k`-sphere of radius `R` centred at
the origin, `#(ℤ^{k+1} ∩ S^k(0))`, is `≪_ε R^{k-1+ε}` for every `ε > 0`. Now consider a `k`-sphere
`S^k(a)` embedded in `ℝ^d` (`d ≥ k + 1`) with arbitrary center `a ∈ ℝ^d` and radius `R`.
Question: do we have the same estimate for `#(ℤ^d ∩ S^k(a))`? Can the estimate be made uniform in
the center `a` and the dimension `d`?

Formalization notes:
* `main` states the first question: for each `k ≥ 1`, `d ≥ k + 1`, each `k`-sphere `S` in `ℝ^d` and
  each `ε > 0` there is `C` with `#(ℤ^d ∩ S) ≤ C R^{k-1+ε}` for every radius `R ≥ 1` of a sphere
  with the same center in the same `(k+1)`-dimensional affine subspace. The constant may depend on
  `k, ε, d`, the center and the subspace, as the center and the dimension are fixed in the
  original estimate. The second question (a constant independent of the center and of `d`) is a
  separate sub-question and is not stated here.
* `ℝ^d` is `EuclideanSpace ℝ (Fin d)`. A `k`-sphere in `ℝ^d` with center `a` and radius `R` is
  `V ∩ sphere a R` for an affine subspace `V ∋ a` whose direction has dimension `k + 1`.
* A lattice point is an integer vector `n : Fin d → ℤ`, viewed in `ℝ^d`; the count is `Set.ncard`
  (the set is finite).
-/

namespace OMA.S_mo_318747

open Real

/-- The point of `ℝ^d` with integer coordinates `n`. -/
noncomputable def latticePoint {d : ℕ} (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => (n i : ℝ))

/-- The number of lattice points on the `k`-sphere `V ∩ sphere a R`. -/
noncomputable def latticeCount {d : ℕ} (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) (R : ℝ) : ℕ :=
  Set.ncard {n : Fin d → ℤ | latticePoint n ∈ V ∧ latticePoint n ∈ Metric.sphere a R}

theorem main : ∀ (k d : ℕ), 1 ≤ k → k + 1 ≤ d →
    ∀ (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d)),
      a ∈ V → Module.finrank ℝ V.direction = k + 1 →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
        (latticeCount V a R : ℝ) ≤ C * R ^ ((k : ℝ) - 1 + ε) := by
  sorry

end OMA.S_mo_318747
