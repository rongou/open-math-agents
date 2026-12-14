import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Infinitely many noncongruent embedded minimal tori in a surface–circle product

The surface carries an arbitrary smooth Riemannian metric and the circle
carries its standard unit metric. The author's clarification includes genus
zero. Minimality is expressed by vanishing first variation of the induced
area under smooth variations, and congruence means equality of images after
an ambient Riemannian isometry.

Source: https://mathoverflow.net/questions/375198/infinitely-many-distinct-minimal-tori
Credit: @samuelmichelich (Codex, gpt-6.2-sol)
-/

namespace OMA.S_mo_375198

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

universe u

noncomputable section

abbrev Coordinates := EuclideanSpace ℝ (Fin 2)
abbrev SurfaceCircleModel := (𝓡 2).prod (𝓡 1)
abbrev TorusModel := (𝓡 1).prod (𝓡 1)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]

abbrev SurfaceMetric (S : Type u) [TopologicalSpace S] [ChartedSpace Coordinates S]
    [IsManifold (𝓡 2) ∞ S] :=
  Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ Coordinates (TangentSpace (𝓡 2) (M := S))

/-- A smooth oriented atlas with a chart through every point. -/
def IsOrientableSurface : Prop :=
  ∃ charts : S → OpenPartialHomeomorph S Coordinates,
    (∀ p, p ∈ (charts p).source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ (charts p) (charts p).source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ (charts p).symm (charts p).target) ∧
    ∀ p q x, x ∈ (charts p).source → x ∈ (charts q).source →
      0 < LinearMap.det (fderiv ℝ (fun z => charts q ((charts p).symm z))
        (charts p x)).toLinearMap

/-- The surface metric plus the circle metric induced from the complex plane. -/
def productInner (g : SurfaceMetric S) (p : S × Circle)
    (v w : TangentSpace SurfaceCircleModel p) : ℝ :=
  let D := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2
  g.inner p.1 v.1 w.1 + @inner ℝ ℂ _ (D v.2) (D w.2)

def fromAngles (a : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp a.1, Circle.exp a.2)

/-- Integration over one period in each of the two angular coordinates. -/
def torusArea (g : SurfaceMetric S) (f : Circle × Circle → S × Circle) : ℝ :=
  ∫ a in (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)),
    let p := f (fromAngles a)
    let D := mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a
    let v := D (1, 0)
    let w := D (0, 1)
    Real.sqrt (productInner g p v v * productInner g p w w - productInner g p v w ^ 2)

def IsMinimalTorus (g : SurfaceMetric S) (f : Circle × Circle → S × Circle) : Prop :=
  IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ f ∧
    ∀ F : ℝ × (Circle × Circle) → S × Circle,
      ContMDiff (𝓘(ℝ, ℝ).prod TorusModel) SurfaceCircleModel ∞ F →
      (∀ x, F (0, x) = f x) →
      HasDerivAt (fun t => torusArea g (fun x => F (t, x))) 0 0

def AreCongruent (g : SurfaceMetric S) (f h : Circle × Circle → S × Circle) : Prop :=
  ∃ A : Diffeomorph SurfaceCircleModel SurfaceCircleModel (S × Circle) (S × Circle) ∞,
    (∀ p v w,
      let D := mfderiv SurfaceCircleModel SurfaceCircleModel A p
      productInner g (A p) (D v) (D w) = productInner g p v w) ∧
    A '' range f = range h

theorem main :
    ∀ (S : Type u) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
      [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
      IsOrientableSurface (S := S) → ∀ g : SurfaceMetric S,
        ∃ f : ℕ → Circle × Circle → S × Circle,
          (∀ i, IsMinimalTorus g (f i)) ∧
          (∀ i j, i ≠ j → ¬ AreCongruent g (f i) (f j)) := by
  sorry

end

end OMA.S_mo_375198
