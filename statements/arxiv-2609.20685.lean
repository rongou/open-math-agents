import Mathlib

/-!
# Domination of the mixed singular-value resolvent

Pierre Bousseyroux and Marc Potters, *Phase transitions in non-Hermitian
spherical integrals*, Section 2.2, the domination bound (34).
https://arxiv.org/abs/2609.20685

Write the resolvents using the singular data as in (33), with p given by
the inner product of the corresponding left and right singular vectors.
Above the largest singular value, the complex mixed resolvent is bounded
in modulus by the real singular-value resolvent.
-/

namespace OMA.S_arxiv_2609_20685

open scoped BigOperators

theorem main : ∀ (N : ℕ) (hN : 0 < N) (s : Fin N → ℝ) (ω : ℝ)
    (hs : ∀ i, 0 ≤ s i) (hω : ∀ i, s i < ω)
    (u v : Fin N → EuclideanSpace ℂ (Fin N)),
    Orthonormal ℂ u → Orthonormal ℂ v →
    ‖((N : ℂ)⁻¹) * ∑ i, ((s i / (ω ^ 2 - s i ^ 2) : ℝ) : ℂ) *
        inner ℂ (u i) (v i)‖ ≤
      ((N : ℝ)⁻¹) * ∑ i, ω / (ω ^ 2 - s i ^ 2) := by
  sorry

end OMA.S_arxiv_2609_20685
