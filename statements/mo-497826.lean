import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Explicit expression of current in Yang-Mills-Higgs theory

Source: https://mathoverflow.net/questions/497826
Credit: @yhay81

For a gauge theory with Lie algebra `𝔤` (with `Ad`-invariant inner product) and matter
representation `(V, ρ)` (with `G`-invariant inner product), the Yang-Mills-Higgs current
`J ∈ Ω^1(M, Ad(P))` admits a coordinate-free characterization via the pointwise metric
adjoint `μ_Φ := (ξ ↦ ρ(ξ) Φ)^* : V →ₗ[ℝ] 𝔤`, giving `J = μ_Φ ∘ d_A Φ`.

We prove that for any finite-dimensional real inner product spaces `𝔤` and `V` and any
linear representation `ρ : 𝔤 →ₗ[ℝ] (V →ₗ[ℝ] V)`:
1. For every `Φ : V`, there is a unique linear map `μ Φ : V →ₗ[ℝ] 𝔤` satisfying
   `⟪ξ, μ Φ w⟫_ℝ = ⟪ρ ξ Φ, w⟫_ℝ` for all `ξ : 𝔤` and `w : V`.
2. **First variation:** for all `w : V` and `α : 𝔤`,
   `HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ‖w + t • ρ α Φ‖ ^ 2) ⟪α, μ Φ w⟫_ℝ 0`.
3. **Gauge equivariance:** for any linear isometries `U_𝔤 : 𝔤 ≃ₗᵢ[ℝ] 𝔤` (`Ad_g`) and
   `U_V : V ≃ₗᵢ[ℝ] V` (`ρ(g)`) intertwining `ρ` (`ρ (U_𝔤 ξ) (U_V Φ) = U_V (ρ ξ Φ)`),
   `μ (U_V Φ) (U_V w) = U_𝔤 (μ Φ w)`, so `μ_Φ ∘ d_A Φ` descends to `Ω^1(M, Ad(P))`.
4. **Radial vanishing:** if `ρ ξ` is skew-adjoint on `V`, then `μ Φ Φ = 0`.
-/

namespace OMA.S_mo_497826

open scoped RealInnerProductSpace

theorem main :
    ∀ {G V : Type*}
      [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (ρ : G →ₗ[ℝ] (V →ₗ[ℝ] V)),
      ∃ μ : V → (V →ₗ[ℝ] G),
        (∀ Φ : V, ∀ ξ : G, ∀ w : V, ⟪ξ, μ Φ w⟫ = ⟪ρ ξ Φ, w⟫) ∧
        (∀ Φ : V, ∀ μ' : V →ₗ[ℝ] G,
          (∀ ξ : G, ∀ w : V, ⟪ξ, μ' w⟫ = ⟪ρ ξ Φ, w⟫) → μ' = μ Φ) ∧
        (∀ Φ w : V, ∀ α : G,
          HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ‖w + t • ρ α Φ‖ ^ 2) ⟪α, μ Φ w⟫ 0) ∧
        (∀ (U_G : G ≃ₗᵢ[ℝ] G) (U_V : V ≃ₗᵢ[ℝ] V),
          (∀ ξ : G, ∀ v : V, ρ (U_G ξ) (U_V v) = U_V (ρ ξ v)) →
          ∀ Φ w : V, μ (U_V Φ) (U_V w) = U_G (μ Φ w)) ∧
        ((∀ ξ : G, ∀ u v : V, ⟪ρ ξ u, v⟫ = -⟪u, ρ ξ v⟫) →
          ∀ Φ : V, μ Φ Φ = 0) := by
  sorry

end OMA.S_mo_497826
