import Mathlib

/-!
# Isometric immersions of the unit sphere `S^n` into `S^{2n}`

Source: https://mathoverflow.net/questions/364807

Question: is every smooth isometric immersion of the unit sphere `S^n` into the unit sphere `S^{2n}`
totally geodesic when `n ≥ 3`? As the question records, every isometric immersion of `S^n` into
`S^{n+p}` (both of curvature `1`) is totally geodesic when `p < n`, while non-totally geodesic
examples are known for `p > n` and for `p = n = 2`; the case `p = n ≥ 3` is described there as a
major open problem in submanifold geometry. `main` states the rigid answer: for every `n ≥ 3`,
every smooth isometric immersion of `S^n` into `S^{2n}` is totally geodesic.

Conventions:
* `S^n` is the unit sphere of `EuclideanSpace ℝ (Fin (n + 1))` and `S^{2n}` the unit sphere of
  `EuclideanSpace ℝ (Fin (2 * n + 1))`, with the induced (round) metrics.
* A smooth map `S^n → S^{2n}` is given by a map `f` of the ambient spaces that is `C^∞` on an open
  neighbourhood of `S^n` and sends `S^n` into `S^{2n}`; every smooth map on `S^n` extends this way,
  and values elsewhere play no role. Smoothness matters: by Nash and Kuiper, `C^1` isometric
  immersions are flexible.
* `f` is an isometric immersion when its differential preserves the length of every tangent vector
  of `S^n`, that is, of every `v` orthogonal to the base point `x`. The induced metric on `S^{2n}`
  is the restriction of the Euclidean one, so this is the usual notion.
* An isometric immersion of the connected `S^n` into `S^{2n}` is totally geodesic exactly when its
  image lies in a great `n`-sphere, that is, in a linear subspace of dimension at most `n + 1`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_364807

open scoped ContDiff InnerProductSpace

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∀ f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1)),
        (∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))), IsOpen U ∧
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ⊆ U ∧ ContDiffOn ℝ ∞ f U) →
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ‖f x‖ = 1) →
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ∀ v : EuclideanSpace ℝ (Fin (n + 1)), ⟪x, v⟫_ℝ = 0 → ‖fderiv ℝ f x v‖ = ‖v‖) →
        ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))),
          Module.finrank ℝ W ≤ n + 1 ∧
            ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, f x ∈ W := by
  sorry

end OMA.S_mo_364807
