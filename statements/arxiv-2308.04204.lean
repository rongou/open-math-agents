import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Covering.Basic

/-!
# The Euler and Toledo identity for complex hyperbolic disc bundles

Hugo C. Botos, *On the interplay between discrete invariants of complex hyperbolic
disc bundles over surfaces*, Sections 1 and 5.
https://arxiv.org/html/2308.04204#S1

The closed-surface formulation also gives the orbifold formulation by passing
to a finite surface cover, since the three invariants multiply by the degree
of that cover (Section 1.1). We use the identity from Section 1
`c₁(detℂ(TL)|Σ) = 3τ/2`, so the equality becomes `-|c₁| = e + χ`.
All three integers are described by the signed zero count of a transverse
section of the corresponding oriented real plane bundle. The complex
orientation of the total space fixes the vertical orientation as in Remark 1.
-/

namespace OMA.S_arxiv_2308_04204

open Set
open scoped BigOperators ContDiff Manifold

noncomputable section

universe u v

abbrev C₂ := Fin 2 → ℂ

def complexBall : Set C₂ := {z | ∑ i : Fin 2, ‖z i‖ ^ 2 < 1}

variable {S : Type u} {L : Type v}
  [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace L] [ChartedSpace C₂ L]

/-- All deck transformations of a holomorphic cover by the ball are its
holomorphic automorphisms, equivalently the projective unitary isometries. -/
def ComplexBallQuotient (L : Type v) [TopologicalSpace L] [ChartedSpace C₂ L] : Prop :=
  ∃ cover : C₂ → L,
    Function.Surjective (fun z : complexBall => cover z.val) ∧
    IsCoveringMap (fun z : complexBall => cover z.val) ∧
    ContMDiffOn (𝓘(ℂ, C₂)) (𝓘(ℂ, C₂)) ω cover complexBall ∧
    ∀ z ∈ complexBall, Function.Bijective
      (fderiv ℂ (fun w => chartAt C₂ (cover z) (cover w)) z)

def SmoothDiscBundle (p : L → S) : Prop :=
  ∀ x : S, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧
    ∃ e : OpenPartialHomeomorph L (S × ℂ),
      e.source = p ⁻¹' U ∧ e.target = U ×ˢ Metric.ball (0 : ℂ) 1 ∧
      (∀ y ∈ e.source, (e y).1 = p y) ∧
      ContMDiffOn (𝓘(ℝ, C₂)) ((𝓘(ℝ, ℂ)).prod (𝓘(ℝ, ℂ))) ∞ e e.source ∧
      ContMDiffOn ((𝓘(ℝ, ℂ)).prod (𝓘(ℝ, ℂ))) (𝓘(ℝ, C₂)) ∞ e.symm e.target

/-- The Euler index of a transverse section of an oriented plane bundle. -/
def HasIndexSum {X : Type*} (zeros : Set X) (localDet : X → ℝ) (number : ℤ) : Prop :=
  ∃ points : Finset X, (points : Set X) = zeros ∧
    (∀ x ∈ points, localDet x ≠ 0) ∧
    number = ∑ x ∈ points, if 0 < localDet x then 1 else -1

def baseChange (a b x : S) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (fun z => chartAt ℂ b ((chartAt ℂ a).symm z)) (chartAt ℂ a x)

def totalChange (a b y : L) : C₂ →L[ℂ] C₂ :=
  fderiv ℂ (fun z => chartAt C₂ b ((chartAt C₂ a).symm z)) (chartAt C₂ a y)

/-- The Euler characteristic is the Euler number of the oriented tangent plane. -/
def EulerCharacteristic (χ : ℤ) : Prop :=
  ∃ V : S → S → ℂ,
    (∀ a, ContMDiffOn (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ)) ∞ (V a) (chartAt ℂ a).source) ∧
    (∀ a b x, x ∈ (chartAt ℂ a).source → x ∈ (chartAt ℂ b).source →
      V b x = baseChange a b x (V a x)) ∧
    HasIndexSum {x | V x x = 0}
      (fun x => LinearMap.det
        (fderiv ℝ (fun z => V x ((chartAt ℂ x).symm z)) (chartAt ℂ x x)).toLinearMap) χ

def realCoordinates (v : C₂) : Fin 4 → ℝ :=
  ![(v 0).re, (v 0).im, (v 1).re, (v 1).im]

/-- Take the determinant in the complex orientation, with the positive two
base directions followed by the two directions from the vertical derivative. -/
def verticalIndex (s : S → L) (V : L → S → C₂) (x : S) : ℝ :=
  let a := s x
  let baseChart := chartAt ℂ x
  let dS := fderiv ℝ (fun z => chartAt C₂ a (s (baseChart.symm z))) (baseChart x)
  let dV := fderiv ℝ (fun z => V a (baseChart.symm z)) (baseChart x)
  let basisImages : Fin 4 → C₂ := ![dS 1, dS Complex.I, dV 1, dV Complex.I]
  Matrix.det (fun i j => realCoordinates (basisImages j) i : Matrix (Fin 4) (Fin 4) ℝ)

/-- Euler number of the normal bundle of a section, using its vertical tangent
representative `ker dp`. -/
def EulerNumber (p : L → S) (s : S → L) (e : ℤ) : Prop :=
  ∃ V : L → S → C₂,
    (∀ a, ContMDiffOn (𝓘(ℝ, ℂ)) (𝓘(ℝ, C₂)) ∞ (V a)
      (s ⁻¹' (chartAt C₂ a).source)) ∧
    (∀ a b x, s x ∈ (chartAt C₂ a).source → s x ∈ (chartAt C₂ b).source →
      V b x = totalChange a b (s x) (V a x)) ∧
    (∀ a x, s x ∈ (chartAt C₂ a).source →
      fderiv ℝ (fun z => chartAt ℂ x (p ((chartAt C₂ a).symm z)))
        (chartAt C₂ a (s x)) (V a x) = 0) ∧
    HasIndexSum {x | V (s x) x = 0} (verticalIndex s V) e

/-- The determinant line of the restricted complex tangent bundle has transition
functions equal to the complex determinants of the tangent transitions. -/
def DeterminantChernNumber (s : S → L) (c : ℤ) : Prop :=
  ∃ f : L → S → ℂ,
    (∀ a, ContMDiffOn (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ)) ∞ (f a)
      (s ⁻¹' (chartAt C₂ a).source)) ∧
    (∀ a b x, s x ∈ (chartAt C₂ a).source → s x ∈ (chartAt C₂ b).source →
      f b x = LinearMap.det (totalChange a b (s x)).toLinearMap * f a x) ∧
    HasIndexSum {x | f (s x) x = 0}
      (fun x => LinearMap.det
        (fderiv ℝ (fun z => f (s x) ((chartAt ℂ x).symm z)) (chartAt ℂ x x)).toLinearMap) c

theorem main :
    ∀ (Base : Type u) [TopologicalSpace Base] [T2Space Base] [SecondCountableTopology Base]
      [CompactSpace Base] [ConnectedSpace Base] [ChartedSpace ℂ Base]
      [IsManifold (𝓘(ℂ, ℂ)) ω Base]
      (L : Type v) [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
      [ChartedSpace C₂ L] [IsManifold (𝓘(ℂ, C₂)) ω L],
    ComplexBallQuotient L → ∀ (p : L → Base), SmoothDiscBundle p →
    ∀ (s : Base → L), ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, C₂)) ∞ s →
      Function.RightInverse s p → ∀ (χ e c : ℤ),
      EulerCharacteristic (S := Base) χ → χ < 0 → EulerNumber p s e →
      DeterminantChernNumber s c → -|c| = e + χ := by
  sorry

end

end OMA.S_arxiv_2308_04204
