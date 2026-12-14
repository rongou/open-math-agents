import Mathlib

/-!
# Probability law of the exponential of a Gaussian matrix pencil

Winton asks for the distribution of the entries of exp(it(A+xC)), where x
is a single Gaussian, A is real diagonal, and C is real symmetric with
zero diagonal. We give a finite approximation to the joint law and each
entry law for arbitrary Hermitian A and C. It uses the original time t and
requires no separation between eigenvalues.

The variance of the centered Gaussian is v. For positive N the nodes are
the multiples of 1/N in [-N,N]. The first and last bins absorb the tails.
Their masses are ordinary one-dimensional Gaussian interval probabilities.
Convergence against every bounded continuous test determines the law.
The error for a K-Lipschitz test is at most K |t| ‖C‖ (1+v)/N, with the
matrix norm taken to be the Euclidean operator norm.

Source: https://mathoverflow.net/questions/139537/random-variable-matrix-exponential
-/

open MeasureTheory ProbabilityTheory Filter Set NormedSpace
open scoped NNReal Topology Matrix.Norms.L2Operator BoundedContinuousFunction

namespace OMA.S_mo_139537

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def evolution {n : ℕ} (A C : Mat n) (t x : ℝ) : Mat n :=
  exp (t • (Complex.I • (A + x • C)))

def radius (N : ℕ) : ℤ := (N:ℤ)^2

noncomputable def node (N : ℕ) (k : ℤ) : ℝ := (k:ℝ)/N

noncomputable def binMass (μ : Measure ℝ) (N : ℕ) (k : ℤ) : ℝ :=
  if k = -radius N then μ.real (Iic (node N k))
  else if k = radius N then μ.real (Ioi (node N (k-1)))
  else μ.real (Ioc (node N (k-1)) (node N k))

noncomputable def quadrature {n : ℕ} (A C : Mat n) (t : ℝ) (v : ℝ≥0)
    (N : ℕ) (φ : Mat n → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-radius N) (radius N),
    binMass (gaussianReal 0 v) N k * φ (evolution A C t (node N k))

theorem main :
    (∀ (v : ℝ≥0) (N : ℕ), 0 < N →
      (∀ k ∈ Finset.Icc (-radius N) (radius N), 0 ≤ binMass (gaussianReal 0 v) N k) ∧
      (∑ k ∈ Finset.Icc (-radius N) (radius N), binMass (gaussianReal 0 v) N k) = 1) ∧
    (∀ (n : ℕ) (A C : Mat n), IsSelfAdjoint A → IsSelfAdjoint C → ∀ (t : ℝ) (v : ℝ≥0),
      (∀ φ : Mat n →ᵇ ℝ, Tendsto (fun N => quadrature A C t v N φ) atTop
        (𝓝 (∫ x, φ (evolution A C t x) ∂gaussianReal 0 v))) ∧
      (∀ (φ : Mat n →ᵇ ℝ) (K : ℝ≥0), LipschitzWith K φ → ∀ (N : ℕ), 0 < N →
        |quadrature A C t v N φ - ∫ x, φ (evolution A C t x) ∂gaussianReal 0 v| ≤
          K * |t| * ‖C‖ * (1 + (v:ℝ)) / N) ∧
      (∀ (i j : Fin n) (φ : ℂ →ᵇ ℝ),
        Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-radius N) (radius N),
          binMass (gaussianReal 0 v) N k * φ (evolution A C t (node N k) i j))
          atTop (𝓝 (∫ x, φ (evolution A C t x i j) ∂gaussianReal 0 v))) ∧
      (∀ (i j : Fin n) (φ : ℂ →ᵇ ℝ) (K : ℝ≥0), LipschitzWith K φ → ∀ (N : ℕ), 0 < N →
        |(∑ k ∈ Finset.Icc (-radius N) (radius N),
          binMass (gaussianReal 0 v) N k * φ (evolution A C t (node N k) i j)) -
          (∫ x, φ (evolution A C t x i j) ∂gaussianReal 0 v)| ≤
          K * |t| * ‖C‖ * (1 + (v:ℝ)) / N)) := by
  sorry

end OMA.S_mo_139537
