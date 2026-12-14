import Mathlib

/-!
# Straight lines under the exponential map of a flat connection

Source: https://mathoverflow.net/questions/250354

The connection is presented by its homotopy-invariant tangent parallel
transport and its local parallel frames. The coordinate formulas for the
covariant derivative, torsion and acceleration are stated explicitly.
The tangent space at the base point uses the model-space identification.
-/

open Set Filter
open scoped Interval Manifold ContDiff Topology

namespace OMA.S_mo_250354

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Torsion pulled back by the exponential map and expressed in the radial parallel frame. -/
noncomputable def torsion (D : E → E →L[ℝ] (E →L[ℝ] E)) (x u v : E) : E :=
  D x u v - D x v u

/-- The correction to the tangent-space velocity determined by the radial torsion. -/
noncomputable def correction (T : E → E → E → E) (x w : E) : E :=
  ∫ s in (0 : ℝ)..1, s • T (s • x) x w

/-- The transported covariant acceleration is a scalar multiple of the transported velocity. -/
def straightGeodesics (U : Set E) (P : E → E →L[ℝ] E) : Prop :=
  ∀ x ∈ U, ∀ w : E, ∃ a : ℝ,
    HasDerivAt (fun t : ℝ => P (x + t • w) w) (a • P x w) 0

/-- A condition on radial torsion for the exponential images of all lines. -/
def torsionCriterion (U : Set E) (T : E → E → E → E) : Prop :=
  ∀ x ∈ U, ∀ w : E, ∃ a : ℝ,
    HasDerivAt (fun t : ℝ => correction T (x + t • w) w)
      (a • (w + correction T x w)) 0

abbrev Plane := ℝ × ℝ

/-- The bilinear map taking `(x, w)` to `(0, det(x,w))`. -/
noncomputable def planeSkew : Plane →L[ℝ] (Plane →L[ℝ] Plane) :=
  let p := ContinuousLinearMap.fst ℝ ℝ ℝ
  let q := ContinuousLinearMap.snd ℝ ℝ ℝ
  p.smulRight ((0 : Plane →L[ℝ] ℝ).prod q) -
    q.smulRight ((0 : Plane →L[ℝ] ℝ).prod p)

/-- An explicit radial coframe on the half-plane `x₁ > -1`. -/
noncomputable def planeCoframe (x : Plane) : Plane →L[ℝ] Plane :=
  ContinuousLinearMap.id ℝ Plane + planeSkew x

def halfPlane : Set Plane := {x | -1 < x.1}

section Geometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The derivative of a target chart on the tangent bundle. -/
noncomputable def chartDifferential (p q : M) : E →L[ℝ] E :=
  mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (chartAt E p : M → E) q

/-- A smooth flat tangent connection in its local parallel transport description. -/
structure FlatConnectionOn (V : Set M) where
  transport : ∀ {p q : V}, Path p q → E ≃L[ℝ] E
  transport_refl : ∀ p, transport (Path.refl p) = ContinuousLinearEquiv.refl ℝ E
  transport_trans : ∀ {p q r : V} (a : Path p q) (b : Path q r),
    transport (a.trans b) = (transport a).trans (transport b)
  transport_homotopic : ∀ {p q : V} {a b : Path p q},
    a.Homotopic b → transport a = transport b
  patch : M → Set M
  patch_open : ∀ p, IsOpen (patch p)
  mem_patch : ∀ p ∈ V, p ∈ patch p
  patch_chart : ∀ p, patch p ⊆ (chartAt E p).source
  frame : M → E → E →L[ℝ] E
  frame_smooth : ∀ p q, q ∈ patch p → ContDiffAt ℝ 2 (frame p) (chartAt E p q)
  frame_bijective : ∀ p q, q ∈ patch p → Function.Bijective (frame p (chartAt E p q))
  transport_frame : ∀ (c : M) {p q : V} (a : Path p q),
    (∀ t, (a t : M) ∈ patch c) → ∀ v : E,
    frame c (chartAt E c (q : M)) (chartDifferential c q (transport a v)) =
      frame c (chartAt E c (p : M)) (chartDifferential c p v)

variable {U : Set E} {V : Set M}

/-- The radial segment in the domain of the exponential. -/
def radialPath (hU : StarConvex ℝ 0 U) (h0 : (0 : E) ∈ U) (x : U) :
    Path (⟨0, h0⟩ : U) x where
  toFun t := ⟨(t : ℝ) • (x : E), hU.smul_mem x.property t.property.1 t.property.2⟩
  continuous_toFun := (continuous_subtype_val.smul continuous_const).subtype_mk _
  source' := by ext; simp
  target' := by ext; simp

/-- The exponential as a map between the two open subspaces. -/
def liftMap (F : E → M) (hF : MapsTo F U V) : U → V :=
  fun x => ⟨F x, hF x.property⟩

/-- The radial curve has the prescribed terminal velocity for the geodesic initial-value
problem. Applying this at every rescaled vector gives parallel velocity along the ray. -/
def IsExponential (C : FlatConnectionOn (E := E) V) (F : E → M)
    (hF : MapsTo F U V) (hc : Continuous (liftMap F hF))
    (hU : StarConvex ℝ 0 U) (h0 : (0 : E) ∈ U) : Prop :=
  ∀ x : U, mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) F x (x : E) =
    C.transport ((radialPath hU h0 x).map hc) x

/-- Transport from the endpoint of a radial exponential curve to its base point. -/
noncomputable def radialGauge (C : FlatConnectionOn (E := E) V) (F : E → M)
    (hF : MapsTo F U V) (hc : Continuous (liftMap F hF))
    (hU : StarConvex ℝ 0 U) (h0 : (0 : E) ∈ U) (x : U) : E ≃L[ℝ] E :=
  (C.transport ((radialPath hU h0 x).map hc)).symm

/-- The differential of the exponential, transported to the base point. -/
noncomputable def transportedDifferential (C : FlatConnectionOn (E := E) V)
    (F : E → M) (hF : MapsTo F U V) (hc : Continuous (liftMap F hF))
    (hU : StarConvex ℝ 0 U) (h0 : (0 : E) ∈ U) (x : E) : E →L[ℝ] E := by
  classical
  exact if hx : x ∈ U then
    (radialGauge C F hF hc hU h0 ⟨x, hx⟩).toContinuousLinearMap.comp
      (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) F x)
  else 0

/-- The coordinate Christoffel term of the connection for which the frame is parallel. -/
noncomputable def christoffel (B : E → E →L[ℝ] E) (y u v : E) : E :=
  (B y).inverse (fderiv ℝ B y u v)

/-- The coordinate covariant derivative of a vector field for a parallel coframe. -/
noncomputable def covariantDerivative (B : E → E →L[ℝ] E)
    (Y : E → E) (y u : E) : E :=
  fderiv ℝ Y y u + christoffel B y u (Y y)

/-- Curvature on constant coordinate vector fields. Their Lie bracket is zero. -/
noncomputable def coordinateCurvature (B : E → E →L[ℝ] E) (y u v w : E) : E :=
  covariantDerivative B (fun z => christoffel B z v w) y u -
    covariantDerivative B (fun z => christoffel B z u w) y v

/-- The coordinate torsion tensor, obtained from the connection on constant fields. -/
noncomputable def connectionTorsion (B : E → E →L[ℝ] E) (y u v : E) : E :=
  christoffel B y u v - christoffel B y v u

/-- Covariant acceleration of an exponential image of a line, in a target chart. -/
noncomputable def coordinateAcceleration (B : E → E →L[ℝ] E) (f : E → E)
    (x w : E) : E :=
  fderiv ℝ (fderiv ℝ f) x w w + christoffel B (f x) (fderiv ℝ f x w) (fderiv ℝ f x w)

/-- All exponential images of straight lines have parallel velocity and covariant acceleration. -/
def GeometricStraight (C : FlatConnectionOn (E := E) V) (F : E → M) : Prop :=
  ∀ x ∈ U, ∀ w : E, ∃ a : ℝ,
    coordinateAcceleration (C.frame (F x)) (chartAt E (F x) ∘ F) x w =
      a • fderiv ℝ (chartAt E (F x) ∘ F) x w

end Geometry

/-- The specified affine geodesic equation and initial conditions for the plane connection. -/
def PlaneGeodesic (v : Plane) (γ : ℝ → Plane) : Prop :=
  γ 0 = 0 ∧ MapsTo γ (Icc 0 1) halfPlane ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : Plane,
      HasDerivAt γ z t ∧ planeCoframe (γ t) z = v

theorem main :
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) 2 M]
      {U : Set E} {V : Set M} (C : FlatConnectionOn (E := E) V) (F : E → M)
      (hFU : MapsTo F U V) (hf : ∀ x ∈ U, ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 2 F x)
      (hc : Continuous (liftMap F hFU)) (hOpen : IsOpen U)
      (hStar : StarConvex ℝ 0 U) (h0 : (0 : E) ∈ U),
      IsExponential C F hFU hc hStar h0 →
      let P := transportedDifferential C F hFU hc hStar h0
      let D := fderiv ℝ P
      (∀ x ∈ U, HasFDerivAt P (D x) x) ∧ ContinuousOn D U ∧
      (∀ (x : E) (hx : x ∈ U), ∀ u v : E,
        let B := C.frame (F x)
        let f := chartAt E (F x) ∘ F
        torsion D x u v =
          radialGauge C F hFU hc hStar h0 ⟨x, hx⟩
            ((chartDifferential (F x) (F x)).inverse
              (connectionTorsion B (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)))) ∧
      (∀ (x : E) (hx : x ∈ U), ∀ w : E,
        let B := C.frame (F x)
        let f := chartAt E (F x) ∘ F
        HasDerivAt (fun t : ℝ => P (x + t • w) w)
          (radialGauge C F hFU hc hStar h0 ⟨x, hx⟩
            ((chartDifferential (F x) (F x)).inverse (coordinateAcceleration B f x w))) 0) ∧
      (∀ x ∈ U, ∀ w : E, P x w = w + correction (torsion D) x w) ∧
      (GeometricStraight (U := U) C F ↔ torsionCriterion U (torsion D))) ∧
    (∃ (C : FlatConnectionOn (E := Plane) halfPlane)
      (hc : Continuous (liftMap (id : Plane → Plane) (mapsTo_id halfPlane)))
      (hStar : StarConvex ℝ 0 halfPlane) (h0 : (0 : Plane) ∈ halfPlane),
      (∀ p, C.frame p = planeCoframe) ∧
      (∀ x ∈ halfPlane, ∀ u v w, coordinateCurvature planeCoframe x u v w = 0) ∧
      IsExponential C id (mapsTo_id halfPlane) hc hStar h0 ∧
      GeometricStraight (U := halfPlane) C id ∧
      connectionTorsion planeCoframe 0 (1, 0) (0, 1) = (0, 2) ∧
      (∀ v ∈ halfPlane, PlaneGeodesic v (fun t : ℝ => t • v)) ∧
      (∀ v γ, PlaneGeodesic v γ → ∀ t ∈ Icc (0 : ℝ) 1, γ t = t • v)) := by
  sorry

end OMA.S_mo_250354
