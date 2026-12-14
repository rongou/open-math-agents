import Mathlib

open Set Filter Topology Manifold
namespace OMA.S_mo_328720

/-!
MathOverflow 328720, https://mathoverflow.net/questions/328720

A sufficient condition on the second jet of the actual map. Work on complex
points in the analytic topology. A finite map to projective space has compact
source. We only need compactness and closedness of the indicated rank locus.
No genericity of a bundle map is involved. In particular the test applies to
symmetric differentials. Use all minors, since principal minors alone can miss
rank three (take diagonal entries 1 and off-diagonal entries -1).

The dimension conclusion works for every T1 topology on the resulting finite
set, including the Zariski topology on complex points. In a pure threefold
a nonempty zero-dimensional locus has codimension exactly three.
-/

abbrev E := Fin 3 → ℂ

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace E Y]

noncomputable def D (f : X → Y) (x : X) : E →ₗ[ℂ] E :=
  (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x).toLinearMap

def locus (f : X → Y) : Set X :=
  {x | Module.finrank ℂ (D f x).range ≤ 1}

noncomputable def minor (A : E →ₗ[ℂ] E) (u v : E) (i j : Fin 3) : ℂ :=
  A u i * A v j - A u j * A v i

/-- Express the differential in the fixed source and target charts at x.
The outer factors transport tangent vectors using the inverse source chart
and the target chart, respectively. Only the germ at x matters. -/
noncomputable def inCharts (f : X → Y) (x y : X) : E →ₗ[ℂ] E :=
  let e := chartAt E x
  let d := chartAt E (f x)
  let P : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (e y)).toLinearMap
  let Q : E →ₗ[ℂ] E := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) d (f y)).toLinearMap
  (Q.comp (D f y)).comp P

/-- Test three minors with constant input vectors in the fixed source chart.
Require their joint differential in source coordinates to be invertible. -/
def transverse (f : X → Y) (x : X) : Prop :=
  ∃ (u v : Fin 3 → E) (i j : Fin 3 → Fin 3) (L : E ≃L[ℂ] E),
    HasStrictFDerivAt (fun z : E => fun k : Fin 3 =>
      minor (inCharts f x ((chartAt E x).symm z)) (u k) (v k) (i k) (j k))
      (L : E →L[ℂ] E) (chartAt E x x)

theorem main :
    ∀ {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
      [ChartedSpace E M] [ChartedSpace E N] [CompactSpace M]
      (f : M → N), MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) f →
      IsClosed (locus f) →
      (∀ x ∈ locus f, transverse f x) →
      (∀ x, x ∈ locus f ↔ ∀ u v i j, minor (D f x) u v i j = 0) ∧
      (locus f).Finite ∧
      (∀ (t : TopologicalSpace ↥(locus f)), @T1Space _ t →
        @topologicalKrullDim ↥(locus f) t ≤ 0 ∧
        ((locus f).Nonempty → @topologicalKrullDim ↥(locus f) t = 0)) := by
  sorry

end OMA.S_mo_328720
