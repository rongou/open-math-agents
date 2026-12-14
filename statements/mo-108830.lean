import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Submersion

/-!
# MathOverflow 108830: When are k-sectors of a Lie groupoid a manifold?

For a Lie groupoid `G = (s, t : G₁ → G₀)` and `k ≥ 1`, the space of objects of the `k`-sector
groupoid is
  `(G^k)_0 = { (a₁, …, a_k) ∈ G₁^k | s(a₁) = t(a₁) = … = s(a_k) = t(a_k) }`.

This formalization establishes both the negative answer in general (the author's counterexample)
and the two canonical smooth-manifold sufficiency theorems:
1. **Counterexample (`S¹ ↷ S²` action groupoid, `k = 1`)**: For the circle group acting on the
   unit 2-sphere `S² ⊂ ℝ³` by rotations about the third coordinate axis, the 1-sector object space
   `(G^1)_0 = { (z, x) ∈ S¹ × S² | R_z(x) = x }` admits no `ChartedSpace (EuclideanSpace ℝ (Fin d))`
   structure for any dimension `d : ℕ`.
2. **Submersive anchor (`(s, t) : G₁ → G₀ × G₀` is a `C^∞` submersion, e.g. transitive Lie
   groupoids)**: For every `k : ℕ`, the `(k + 1)`-sector object space `(G^{k+1})_0` admits a
   smooth manifold structure modeled on `E₀ × (Fin (k + 1) → F)`, where `E₀` is the model space
   of `G₀` and `F` is the submersion complement.
3. **Bundle of Lie groups (`s = t : G₁ → G₀` is a `C^∞` submersion)**: Even when `(s, t)` is not
   transverse to the diagonal, for every `k : ℕ`, `(G^{k+1})_0` admits a smooth manifold structure
   modeled on `E₀ × (Fin (k + 1) → F)`.
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_108830

theorem main :
    (∀ d : ℕ,
      IsEmpty
        (ChartedSpace (EuclideanSpace ℝ (Fin d))
          {p : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            (p.1 : ℂ).re * p.2.1 0 - (p.1 : ℂ).im * p.2.1 1 = p.2.1 0 ∧
            (p.1 : ℂ).im * p.2.1 0 + (p.1 : ℂ).re * p.2.1 1 = p.2.1 1})) ∧
    (∀ {E₀ E₁ F G₀ G₁ : Type}
      [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      [TopologicalSpace G₀] [ChartedSpace E₀ G₀] [IsManifold 𝓘(ℝ, E₀) ∞ G₀]
      [TopologicalSpace G₁] [ChartedSpace E₁ G₁] [IsManifold 𝓘(ℝ, E₁) ∞ G₁]
      (s t : G₁ → G₀),
      Manifold.IsSubmersionOfComplement F 𝓘(ℝ, E₁) (𝓘(ℝ, E₀).prod 𝓘(ℝ, E₀)) ∞
        (fun a => (s a, t a)) →
      ∀ k : ℕ,
        ∃ (_ : ChartedSpace (E₀ × (Fin (k + 1) → F))
            {g : Fin (k + 1) → G₁ | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)}),
          IsManifold 𝓘(ℝ, E₀ × (Fin (k + 1) → F)) ∞
            {g : Fin (k + 1) → G₁ | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)}) ∧
    (∀ {E₀ E₁ F G₀ G₁ : Type}
      [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      [TopologicalSpace G₀] [ChartedSpace E₀ G₀] [IsManifold 𝓘(ℝ, E₀) ∞ G₀]
      [TopologicalSpace G₁] [ChartedSpace E₁ G₁] [IsManifold 𝓘(ℝ, E₁) ∞ G₁]
      (s t : G₁ → G₀),
      s = t →
      Manifold.IsSubmersionOfComplement F 𝓘(ℝ, E₁) 𝓘(ℝ, E₀) ∞ s →
      ∀ k : ℕ,
        ∃ (_ : ChartedSpace (E₀ × (Fin (k + 1) → F))
            {g : Fin (k + 1) → G₁ | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)}),
          IsManifold 𝓘(ℝ, E₀ × (Fin (k + 1) → F)) ∞
            {g : Fin (k + 1) → G₁ | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)}) := by
  sorry

end OMA.S_mo_108830
