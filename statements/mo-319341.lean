import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Simultaneous aligned orthonormal bases for spectral Sobolev spaces H^{s₁} and H^{s₂}

Source: https://mathoverflow.net/questions/319341

The asker notes that for `s ≥ d/2` the Sobolev space `H^s(Ω)` is a reproducing kernel Hilbert
space whose kernel eigenfunctions give an orthonormal basis aligned with `L²(Ω)` up to scalar
rescaling, and asks:
1. How to construct an orthonormal basis of `H^s(Ω)` for `s < d/2` without a reproducing kernel;
2. Whether for two orders `s₁, s₂` (in particular `0 ≤ s₁, s₂ < d/2`) the orthonormal bases of
   `H^{s₁}(Ω)` and `H^{s₂}(Ω)` can be aligned so that they differ purely by scalar rescaling.

In the spectral representation with respect to an `L²`-orthonormal basis of Laplacian
eigenfunctions `-Δ e_k = λ_k e_k` (`λ_k ≥ 0`), the `H^s` inner product is
`⟨u, v⟩_{H^s} = ∑' k, (1 + λ_k)^s * (u_k * v_k)` for ALL `s ∈ ℝ` (no reproducing kernel needed).
Setting `ψ_k^{(s)} = (1 + λ_k)^{-s/2} e_k`, this statement formalizes:
1. Orthonormality in `H^s`: `⟨ψ_j^{(s)}, ψ_k^{(s)}⟩_{H^s} = δ_{jk}`.
2. Completeness & Parseval identity: for every `u ∈ H^s`,
   `⟨u, ψ_k^{(s)}⟩_{H^s} = (1 + λ_k)^{s/2} u_k`, `∑' k, ⟨u, ψ_k^{(s)}⟩_{H^s}² = ⟨u, u⟩_{H^s}`,
   and `(∀ k, ⟨u, ψ_k^{(s)}⟩_{H^s} = 0) → u = 0`.
3. Exact alignment across any two orders `s₁, s₂ ∈ ℝ`:
   `ψ_k^{(s₂)} = (1 + λ_k)^{(s₁ - s₂)/2} • ψ_k^{(s₁)}`, differing purely by positive scalar
   rescaling.

Credit: @yhay81

Not stated: spectral theorem for the Dirichlet/Neumann Laplacian on a bounded domain `Ω ⊂ ℝ^d`
or equivalence of spectral and weak-derivative Sobolev norms.
-/

namespace OMA.S_mo_319341

noncomputable def sobolevInner (lam : ℕ → ℝ) (s : ℝ) (u v : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (1 + lam k) ^ s * (u k * v k)

noncomputable def spectralBasis (lam : ℕ → ℝ) (s : ℝ) (k : ℕ) : ℕ → ℝ :=
  fun j => if j = k then (1 + lam k) ^ (-s / 2) else 0

theorem main :
    ∀ (lam : ℕ → ℝ), (∀ k : ℕ, 0 ≤ lam k) →
      (∀ (s : ℝ) (j k : ℕ),
        sobolevInner lam s (spectralBasis lam s j) (spectralBasis lam s k) =
          if j = k then 1 else 0) ∧
      (∀ (s : ℝ) (u : ℕ → ℝ),
        (∀ k : ℕ, sobolevInner lam s u (spectralBasis lam s k) =
          (1 + lam k) ^ (s / 2) * u k) ∧
        (∑' k : ℕ, (sobolevInner lam s u (spectralBasis lam s k)) ^ 2) =
          sobolevInner lam s u u ∧
        ((∀ k : ℕ, sobolevInner lam s u (spectralBasis lam s k) = 0) → u = 0)) ∧
      (∀ (s₁ s₂ : ℝ) (k j : ℕ),
        spectralBasis lam s₂ k j =
          (1 + lam k) ^ ((s₁ - s₂) / 2) * spectralBasis lam s₁ k j) := by
  sorry

end OMA.S_mo_319341
