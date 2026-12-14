import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tight bound on spectral gap of compact homogeneous manifold?

Source: https://mathoverflow.net/questions/337273
Credit: @yhay81

The question asks whether Peter Li's spectral-gap inequality `λ₁ ≥ c / d²` on compact
homogeneous `N`-manifolds admits a sharp constant `c_N` growing with dimension `N`
(naively `c_N ~ N`). As noted in the comment, the flat product `N`-torus
`T_ε = S¹_1 × (S¹_ε)^{N-1}` (with `S¹_r = ℝ / (2π r ℤ)` of diameter `π r`) is a
compact homogeneous Riemannian `N`-manifold with squared diameter
`d(T_ε)² = π² (1 + (N - 1) ε²)` and nonzero Laplacian eigenvalues
`λ(k, ε) = k₀² + ε⁻² ∑_{j ≠ 0} k_j²` for `k ∈ ℤ^N \ {0}`.

We prove that for every dimension `N ≥ 1`:
1. For all `ε ∈ (0, 1]`, the first nonzero eigenvalue of `T_ε` is exactly `1`:
   `λ(k, ε) ≥ 1` for every nonzero `k : Fin N → ℤ`, with equality at `e₀ = (1, 0, …, 0)`.
2. For every `c > π²`, there exists `ε ∈ (0, 1]` such that
   `1 * d(T_ε)² = π² (1 + (N - 1) ε²) < c`.
3. Consequently, any universal constant `c_N` satisfying `λ₁(T_ε) ≥ c_N / d(T_ε)²` for
   all `ε ∈ (0, 1]` must satisfy `c_N ≤ π²` (ruling out dimension growth `c_N ~ N`).
-/

namespace OMA.S_mo_337273

/-- Laplacian eigenvalue of the flat product `N`-torus `T_ε = S¹_1 × (S¹_ε)^{N-1}`
at frequency `k : Fin N → ℤ`. -/
noncomputable def torusEigenvalue {N : ℕ} (hN : 0 < N) (ε : ℝ) (k : Fin N → ℤ) : ℝ :=
  ((k ⟨0, hN⟩ : ℝ) ^ 2) +
    ε⁻¹ ^ 2 * ∑ j ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), ((k j : ℝ) ^ 2)

/-- Squared diameter `d(T_ε)² = π² (1 + (N - 1) ε²)` of the flat product `N`-torus `T_ε`. -/
noncomputable def torusDiamSq (N : ℕ) (ε : ℝ) : ℝ :=
  Real.pi ^ 2 * (1 + ((N - 1 : ℕ) : ℝ) * ε ^ 2)

/-- Spectral gap `λ₁(T_ε) = 1` for `ε ∈ (0, 1]` and universal upper bound `c_N ≤ π²`
for Peter Li's inequality on `N`-dimensional compact homogeneous manifolds. -/
theorem main :
    ∀ (N : ℕ) (hN : 0 < N),
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (∀ k : Fin N → ℤ, k ≠ 0 → 1 ≤ torusEigenvalue hN ε k) ∧
        (∃ k : Fin N → ℤ, k ≠ 0 ∧ torusEigenvalue hN ε k = 1)) ∧
      (∀ c : ℝ, Real.pi ^ 2 < c →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ torusDiamSq N ε < c) ∧
      (∀ c_N : ℝ,
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 → c_N / torusDiamSq N ε ≤ 1) →
        c_N ≤ Real.pi ^ 2) := by
  sorry

end OMA.S_mo_337273
