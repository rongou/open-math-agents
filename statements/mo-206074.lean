import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

open scoped InnerProductSpace
open MeasureTheory

namespace OMA.S_mo_206074

/--
MathOverflow 206074: What are the general zonal spherical functions for SO(n)/SO(n-1)?

This theorem answers both mathematical questions raised in the post:
1. (Character-averaging formula for Gelfand pairs) For any finite-dimensional complex
   inner product space `V`, group `K` with a left-invariant probability measure `μ`,
   and unitary representation `ρ : K → (V →L[ℂ] V)` whose `K`-fixed subspace is
   one-dimensional and spanned by a unit vector `v₀`, the zonal spherical matrix
   coefficient `⟪v₀, A v₀⟫_ℂ` of any operator `A : V →L[ℂ] V` (in particular `A = π(g)`)
   equals the `K`-average of the twisted character `∫ k, Tr(A ∘ ρ(k)) ∂μ`.
2. (No mixed-symmetry zonal spherical functions for `SO(n)/SO(n-1)`) Under the
   `SO(n) → SO(n-1)` branching interlacing condition `λ₀ ≥ μ₀ ≥ λ₁ ≥ ...` for a
   nonnegative dominant weight `λ : Fin m → ℤ` (`m ≥ 2`), the trivial `SO(n-1)`
   weight `μ = 0` occurs in the restriction of `V_λ` if and only if `λ i = 0` for
   all `i ≥ 1` (i.e., `λ` is a single-row traceless symmetric tensor diagram, not
   a mixed-symmetry diagram with multiple rows).

Credit: @yhay81
-/
theorem main :
    (∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (K : Type*) [Group K] [MeasurableSpace K] [MeasurableMul K] (μ : Measure K)
      [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
      (ρ : K → V →L[ℂ] V)
      (_hρ_mul : ∀ k₁ k₂ : K, ρ (k₁ * k₂) = (ρ k₁).comp (ρ k₂))
      (_hρ_unit : ∀ (k : K) (u w : V), ⟪ρ k u, ρ k w⟫_ℂ = ⟪u, w⟫_ℂ)
      (_hρ_int : ∀ v : V, Integrable (fun k => ρ k v) μ)
      (v₀ : V) (_hv₀_norm : ‖v₀‖ = 1) (_hv₀_fix : ∀ k : K, ρ k v₀ = v₀)
      (_h_sph : ∀ v : V, (∀ k : K, ρ k v = v) → v ∈ Submodule.span ℂ ({v₀} : Set V))
      (A : V →L[ℂ] V),
      (∫ k, LinearMap.trace ℂ V (A.toLinearMap.comp (ρ k).toLinearMap) ∂μ) = ⟪v₀, A v₀⟫_ℂ) ∧
    (∀ (m : ℕ) (_hm : 2 ≤ m) (lam : Fin m → ℤ)
      (_hdom : ∀ i j : Fin m, i ≤ j → lam j ≤ lam i)
      (_hnn : ∀ i : Fin m, 0 ≤ lam i),
      (∃ mu : Fin (m - 1) → ℤ,
        (∀ i : Fin (m - 1),
          lam ⟨i.1 + 1, by omega⟩ ≤ mu i ∧ mu i ≤ lam ⟨i.1, by omega⟩) ∧
        (∀ i : Fin (m - 1), mu i = 0)) ↔
      (∀ i : Fin m, 1 ≤ i.1 → lam i = 0)) := by
  sorry

end OMA.S_mo_206074
