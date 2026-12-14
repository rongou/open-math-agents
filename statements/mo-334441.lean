import Mathlib

/-! # Global conformal Killing vector fields in a Riemannian manifold
https://mathoverflow.net/questions/334441

Use the given product coordinates, writing a tangent vector as `(a,u)`.
Metric smoothness is expressed on its quadratic form on the tangent bundle
(polarization recovers the bilinear form). The Killing equation in the
translation coordinate is vanishing time derivative at fixed spatial data.
-/
namespace OMA.S_mo_334441
open Bundle
open scoped Manifold ContDiff

abbrev Bil (V : Type*) [AddCommMonoid V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (Ω : Type) [TopologicalSpace Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
    (g : ℝ → (x : Ω) → Bil (ℝ × TangentSpace I x)),
    (∀ t x v w, g t x v w = g t x w v) →
    (∀ t x v, v ≠ 0 → 0 < g t x v v) →
    ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod I.tangent) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × ℝ) × TangentBundle I Ω => g p.1.1 p.2.1 (p.1.2,p.2.2) (p.1.2,p.2.2)) →
    (∀ t x v w, HasDerivAt (fun s => g s x v w) 0 t) →
    ((∀ t x, g t x (1,0) (1,0) = 1) ↔
    ∃ (η : (x : Ω) → TangentSpace I x →ₗ[ℝ] ℝ) (h : (x : Ω) → Bil (TangentSpace I x)),
      ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (fun p : TangentBundle I Ω => η p.1 p.2) ∧
      ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (fun p : TangentBundle I Ω => h p.1 p.2 p.2) ∧
      (∀ x u v, h x u v = h x v u) ∧ (∀ x u, u ≠ 0 → 0 < h x u u) ∧
      ∀ t x a b u v, g t x (a,u) (b,v) = a*b + a*η x v + b*η x u + h x u v) := by sorry
end OMA.S_mo_334441
