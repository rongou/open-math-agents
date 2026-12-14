import Mathlib

/-!
# Density on a hypersurface with boundary

Source: https://mathoverflow.net/questions/132327

The measure is surface Hausdorff measure (the constant of normalization is immaterial).
The half-space model is the ordinary manifold with boundary, with no condition on
the boundary beyond the embedded `C^l` charts. The result does not require boundedness.

We use the metric relaxation definition of the first Sobolev space. On an embedded
`C^1` manifold with its induced metric and volume this is the first-order `L^2`
Sobolev space: infinitesimal Lipschitz bounds use the induced tangent norm.
No vanishing boundary condition is imposed in this definition.
-/

namespace OMA.S_mo_132327

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff Manifold

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Compactly supported `C^1` test functions on the manifold interior.
For an embedded `C^1` submanifold, `C^1` functions are locally restrictions
of ambient `C^1` functions, by the local graph charts. -/
def C1Test {d : ℕ} {S : Set (E (d + 1))} (U : Set S) (f : S → ℝ) : Prop :=
  HasCompactSupport f ∧ tsupport f ⊆ U ∧
    ∀ x : S, ∃ F : E (d + 1) → ℝ, ContDiff ℝ 1 F ∧
      (F ∘ Subtype.val) =ᶠ[𝓝 x] f

/-- A local Lipschitz bound, with the bound at a point valid on some neighborhood
of that point. Taking the infimum of the available bounds gives the asymptotic
Lipschitz constant. -/
def LocalBound {M : Type*} [MetricSpace M] (f : M → ℝ) (b : M → ℝ≥0) : Prop :=
  ∀ x, ∃ V ∈ 𝓝 x, LipschitzOnWith (b x) f V

/-- The `L^2` relaxation of the energy of locally Lipschitz functions.
The approximants for the energy need not vanish on the boundary. -/
def H1 {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (f : M → ℝ) : Prop :=
  MemLp f 2 μ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ (g : M → ℝ) (b : M → ℝ≥0),
      MemLp g 2 μ ∧ LocalBound g b ∧
      MemLp (fun x => (b x : ℝ)) 2 μ ∧ eLpNorm (fun x => (b x : ℝ)) 2 μ ≤ C ∧
      eLpNorm (f - g) 2 μ < ε

theorem main :
    ∀ {d : ℕ} [NeZero d] {S : Set (E (d + 1))}
    [ChartedSpace (EuclideanHalfSpace d) S]
    {l : ℕ∞ω} [IsManifold (𝓡∂ d) l S] (hl : 1 ≤ l)
    (hemb : ContMDiff (𝓡∂ d) 𝓘(ℝ, E (d + 1)) l (Subtype.val : S → E (d + 1)))
    (_himm : ∀ x : S, Function.Injective
      (mfderiv (𝓡∂ d) 𝓘(ℝ, E (d + 1)) (Subtype.val : S → E (d + 1)) x)),
    let μ : Measure S := μH[d]
    let U := (𝓡∂ d).interior S
    μ ((𝓡∂ d).boundary S) = 0 ∧
    (∀ g, C1Test U g → H1 μ g) ∧
    (∀ f : S → ℝ, MemLp f 2 μ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ g, C1Test U g ∧ H1 μ g ∧ eLpNorm (f - g) 2 μ < ε) := by
  sorry

end OMA.S_mo_132327
