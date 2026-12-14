import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Perturbation lower bound for the smallest singular value of A + λ I

Source: https://mathoverflow.net/questions/327817 (question body)

The question notes the deterministic singular value perturbation bound
`σ_n(A + λ I) ≥ |λ| - σ_1(A)` for real and complex `n × n` matrices `A` and scalars `λ`,
where `σ_n` is the smallest singular value and `σ_1` is the largest singular value
(operator norm).

We formalize this bound for both real and complex linear operators on `EuclideanSpace 𝕜 (Fin n)`
(`𝕜 = ℝ` and `𝕜 = ℂ`) with `n ≥ 1`, modeling `σ_n(X)` as
`sInf {r : ℝ | ∃ v, ‖v‖ = 1 ∧ r = ‖X v‖}` and `σ_1(A)` as the operator norm `‖A‖`.

Conventions: `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℂ (Fin n)` carry the standard
Euclidean `ℓ²` norm, `→L[𝕜]` is `ContinuousLinearMap`, and `sInf` is the real infimum.

Credit: @yhay81

Not stated: real and complex Ginibre random matrices, Edelman's distribution formula for
`σ_n(G_K)`, the Tracy–Widom distribution for `σ_1(G_K)`, and the distribution of
`σ_n(G_K + λ I)`.
-/

namespace OMA.S_mo_327817

/-- The smallest singular value of a linear operator on `EuclideanSpace 𝕜 (Fin n)`. -/
noncomputable def minSingularValue (𝕜 : Type) [RCLike 𝕜] {n : ℕ}
    (X : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ v : EuclideanSpace 𝕜 (Fin n), ‖v‖ = 1 ∧ r = ‖X v‖}

theorem main :
    (∀ (n : ℕ), 1 ≤ n →
      ∀ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (lam : ℝ),
        ‖lam‖ - ‖A‖ ≤ minSingularValue ℝ (A + lam • ContinuousLinearMap.id ℝ _)) ∧
    (∀ (n : ℕ), 1 ≤ n →
      ∀ (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (lam : ℂ),
        ‖lam‖ - ‖A‖ ≤ minSingularValue ℂ (A + lam • ContinuousLinearMap.id ℂ _)) := by
  sorry

end OMA.S_mo_327817
