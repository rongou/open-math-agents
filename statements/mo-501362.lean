import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Spectral half-Laplacian (-Δ_g)^{1/2} on a compact Riemannian manifold

Source: https://mathoverflow.net/questions/501362
Credit: @yhay81

The question asks for an intrinsic definition of the half-Laplacian `(-Δ_g)^{1/2}`
on a compact Riemannian manifold `(M, g)`. As explained in the discussion, because
`-Δ_g` is self-adjoint and nonnegative with discrete spectrum `λ_k ≥ 0` in an
orthonormal eigenbasis of `L²(M, g)`, it admits a canonical nonnegative spectral
square root `(S u)_k = √λ_k · u_k` in spectral `ℓ²`-coordinates.

We prove for any nonnegative spectrum `λ : ℕ → ℝ` (`λ k ≥ 0`) that `S u k = √(λ k) * u k`
satisfies:
1. `S (S u) = L u` where `L u k = λ k * u k`,
2. Symmetry `∑' k, S u k * v k = ∑' k, u k * S v k`,
3. Nonnegativity `0 ≤ ∑' k, S u k * u k`,
4. Energy identity `∑' k, (S u k)² = ∑' k, L u k * u k`,
5. Uniqueness among nonnegative spectral multipliers: if `μ k ≥ 0` and
   `∀ u, (fun k => μ k * (μ k * u k)) = L u`, then `μ k = √(λ k)` for all `k`.
-/

namespace OMA.S_mo_501362

/-- Existence, symmetry, nonnegativity, energy identity, and uniqueness of the spectral
half-Laplacian `(S u)_k = √(λ_k) u_k` for a nonnegative discrete spectrum `λ : ℕ → ℝ`. -/
theorem main :
    ∀ (lam : ℕ → ℝ),
      (∀ k : ℕ, 0 ≤ lam k) →
      let L : (ℕ → ℝ) → (ℕ → ℝ) := fun u k => lam k * u k
      let S : (ℕ → ℝ) → (ℕ → ℝ) := fun u k => Real.sqrt (lam k) * u k
      (∀ u : ℕ → ℝ, S (S u) = L u) ∧
      (∀ u v : ℕ → ℝ, ∑' k : ℕ, S u k * v k = ∑' k : ℕ, u k * S v k) ∧
      (∀ u : ℕ → ℝ, 0 ≤ ∑' k : ℕ, S u k * u k) ∧
      (∀ u : ℕ → ℝ, ∑' k : ℕ, (S u k) ^ 2 = ∑' k : ℕ, L u k * u k) ∧
      (∀ μ : ℕ → ℝ, (∀ k : ℕ, 0 ≤ μ k) →
        (∀ u : ℕ → ℝ, (fun k => μ k * (μ k * u k)) = L u) →
        ∀ k : ℕ, μ k = Real.sqrt (lam k)) := by
  sorry

end OMA.S_mo_501362
