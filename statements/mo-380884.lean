import Mathlib
/-! # Infimum of the Dirichlet energy and deformation of metrics
https://mathoverflow.net/questions/380884

Use reference orthonormal frames (only measurable frames are needed) and reference volume μ.
In these frames the energy coefficient is the densitized inverse metric, acting on covectors.
The path hypothesis is uniform C⁰ continuity of this coefficient in quadratic-form norm.
-/
namespace OMA.S_mo_380884
open MeasureTheory Filter Topology
open scoped Manifold ContDiff
open Bundle Manifold
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def coeff {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  Real.sqrt g.det * dotProduct v (g⁻¹.mulVec v)
noncomputable def density {n m : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (V n) M]
    [TopologicalSpace N] [ChartedSpace (V m) N]
    (A : ∀ x : M, V n ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, V n) x)
    (B : ∀ y : N, TangentSpace 𝓘(ℝ, V m) y ≃ₗ[ℝ] V m)
    (g : M → Matrix (Fin n) (Fin n) ℝ) (f : M → N) (x : M) : ℝ :=
  (∑ j : Fin m, coeff (g x) (fun i => B (f x) (mfderiv 𝓘(ℝ, V n) 𝓘(ℝ, V m) f x (A x (EuclideanSpace.single i 1))) j)) / 2

theorem main : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (M N : Type*) [TopologicalSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace (V n) M] [IsManifold 𝓘(ℝ, V n) ∞ M] [TopologicalSpace N] [CompactSpace N] [ChartedSpace (V m) N] [IsManifold 𝓘(ℝ, V m) ∞ N] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (A : ∀ x : M, V n ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, V n) x)
    (B : ∀ y : N, TangentSpace 𝓘(ℝ, V m) y ≃ₗ[ℝ] V m)
    (g : unitInterval → M → Matrix (Fin n) (Fin n) ℝ),
    (∀ t x, (g t x).PosDef) →
    (∀ t, ∃ c > 0, ∀ x v, c * (∑ i, (v i)^2) ≤ coeff (g t x) v) →
    (∀ t (ε : ℝ), 0 < ε → ∀ᶠ s in 𝓝 t, ∀ x v, |coeff (g s x) v - coeff (g t x) v| ≤ ε * (∑ i, (v i)^2)) →
    ∀ (f₀ : C(M,N)), ContMDiff 𝓘(ℝ, V n) 𝓘(ℝ, V m) ∞ f₀ →
    (∀ t (f : C(M,N)), ContMDiff 𝓘(ℝ, V n) 𝓘(ℝ, V m) ∞ f → Integrable (density A B (g t) f) μ) →
    Continuous (fun t => ⨅ f : {f : C(M,N) // ContMDiff 𝓘(ℝ, V n) 𝓘(ℝ, V m) ∞ f ∧ f.Homotopic f₀}, ∫ x, density A B (g t) f.val x ∂μ) := by sorry
end OMA.S_mo_380884
