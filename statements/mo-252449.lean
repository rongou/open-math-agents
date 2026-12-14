import Mathlib

namespace OMA.S_mo_252449

open scoped UpperHalfPlane

variable {S : Type*} [MetricSpace S]

/-- A local isometry onto an open subset of the hyperbolic plane or of the
closed hyperbolic half-plane to the right of the imaginary axis. -/
structure HyperbolicChart (S : Type*) [MetricSpace S] where
  source : Set S
  isOpen_source : IsOpen source
  toPlane : S → ℍ
  dist_toPlane : ∀ x ∈ source, ∀ y ∈ source, dist (toPlane x) (toPlane y) = dist x y
  image_open : ∃ U : Set ℍ, IsOpen U ∧
    (toPlane '' source = U ∨ toPlane '' source = U ∩ {z | 0 ≤ z.re})

def IsHyperbolicSurface (S : Type*) [MetricSpace S] : Prop :=
  ∀ x : S, ∃ chart : HyperbolicChart S, x ∈ chart.source

abbrev Loop (S : Type*) [TopologicalSpace S] := C(AddCircle (1 : ℝ), S)

def periodicLift (γ : Loop S) (t : ℝ) : S :=
  γ (t : AddCircle (1 : ℝ))

def chartCurve (chart : HyperbolicChart S) (γ : Loop S) (t : ℝ) : ℂ :=
  chart.toPlane (periodicLift γ t)

def InGeneralPosition (γ : Loop S) : Prop :=
  (∀ x : S, (γ ⁻¹' {x}).encard ≤ 2) ∧
  ∀ x ∈ Set.range γ, ∃ chart : HyperbolicChart S, x ∈ chart.source ∧
    (∀ t : ℝ, periodicLift γ t = x →
      (∃ ε > 0, ContDiffOn ℝ ⊤ (chartCurve chart γ) (Metric.ball t ε)) ∧
      deriv (chartCurve chart γ) t ≠ 0) ∧
    (∀ s t : ℝ, (s : AddCircle (1 : ℝ)) ≠ (t : AddCircle (1 : ℝ)) →
      periodicLift γ s = x → periodicLift γ t = x →
      let v := deriv (chartCurve chart γ) s
      let w := deriv (chartCurve chart γ) t
      v.re * w.im ≠ v.im * w.re)

def doublePoints (γ : Loop S) : Set S :=
  {x | ∃ s t : AddCircle (1 : ℝ), s ≠ t ∧ γ s = x ∧ γ t = x}

def InMinimalPosition (γ : Loop S) : Prop :=
  InGeneralPosition γ ∧
    ∀ η : Loop S, γ.Homotopic η → InGeneralPosition η →
      (doublePoints γ).encard ≤ (doublePoints η).encard

def IsClosedGeodesic (γ : Loop S) : Prop :=
  ∃ speed : ℝ, 0 < speed ∧ ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧
    ∀ s ∈ Metric.ball t ε, ∀ u ∈ Metric.ball t ε,
      dist (periodicLift γ s) (periodicLift γ u) = speed * dist s u

/--
https://mathoverflow.net/questions/252449, asked by Michał Marcinkowski.

Question 2 asks whether a homeomorphism of the surface carries the image of a
minimally positioned closed curve onto the image of its free-homotopic geodesic.
The phrase *or at least a homeomorphism* asks for this weaker existence claim.

The opening sentence allows boundary and punctures. We use the convention of a
connected, second-countable, complete hyperbolic surface with geodesic boundary
if present. Interior charts use the upper half-plane, boundary charts use its
closed geodesic half-plane, and punctures can occur as ends of the surface.
There is no orientability condition or bound on the number of ends.

The description *is immersed, has only double points and no double point is
excess* uses smooth immersions with transverse double points, and minimizes their
number among free-homotopic representatives in general position. Closed curves
are maps from the period-one circle. The sentence introducing the unique closed
geodesic supplies a free-homotopic geodesic, understood up to parametrization.
We take it at positive constant speed so the statement applies to classes
with a nonconstant closed geodesic. Moving the curves means moving their images.

Not stated here: Question 1 on filling and complementary components is separate.
The edit discusses a variant that allows preliminary moves across double points.

Controls: for the vertical line at heights exp(2.5 t), compared 25 pairs of
Poincaré distances with 2.5 times the parameter separation. The five parameters
were -0.03, -0.01, 0, 0.03 and 0.06. For the local branch obstruction, checked
that x = 0, y = 0 and x + y = 0 give one triple point and replacing the
third equation by x + y = 1 gives three double points. In Example 8 of
Hass and Scott, a closed geodesic on a six-punctured sphere has a triple point.
Its six local branches cannot occur in the image of a general-position
representative minimizing double points in the same free homotopy class.
See https://arxiv.org/pdf/math/9903130#page=10.
-/
theorem main :
    ∀ (S : Type*) [MetricSpace S] [ConnectedSpace S]
      [SecondCountableTopology S] [CompleteSpace S],
      IsHyperbolicSurface S →
      ∀ γ γg : Loop S, InMinimalPosition γ → IsClosedGeodesic γg →
        γ.Homotopic γg → ∃ h : S ≃ₜ S, h '' Set.range γ = Set.range γg := by
  sorry

end OMA.S_mo_252449
