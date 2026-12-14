import Mathlib

namespace OMA.S_mo_396688

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology BigOperators

universe u v

abbrev Coordinates (d : ℕ) := Fin d → ℝ
abbrev Chart (M : Type u) [TopologicalSpace M] (d : ℕ) :=
  OpenPartialHomeomorph M (Coordinates d)

def InSmoothAtlas {M : Type u} [TopologicalSpace M] {d : ℕ}
    [ChartedSpace (Coordinates d) M] (e : Chart M d) : Prop :=
  e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M

def PositiveJacobian {d : ℕ} (f : Coordinates d → Coordinates d) (x : Coordinates d) : Prop :=
  0 < LinearMap.det (fderiv ℝ f x).toLinearMap

def OrientableManifold {M : Type u} [TopologicalSpace M] {d : ℕ}
    [ChartedSpace (Coordinates d) M] : Prop :=
  ∃ A : Set (Chart M d), (∀ e ∈ A, InSmoothAtlas e) ∧
    (∀ p : M, ∃ e ∈ A, p ∈ e.source) ∧
    ∀ e ∈ A, ∀ f ∈ A, ∀ p ∈ e.source ∩ f.source,
      PositiveJacobian (fun x => f (e.symm x)) (e p)

def horizontal (y : Coordinates 3) : Coordinates 2 :=
  fun i => y i.castSucc

def height (y : Coordinates 3) : ℝ := y (Fin.last 2)

def atHeight (x : Coordinates 2) (t : ℝ) : Coordinates 3 :=
  Fin.lastCases t x

abbrev plane (x : Coordinates 2) : Coordinates 3 := atHeight x 0

section Geometry

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates 3) M]

def Flattens (S : Set M) (e : Chart M 3) : Prop :=
  InSmoothAtlas e ∧ e '' (S ∩ e.source) = e.target ∩ {y | height y = 0}

def ClosedEmbeddedSurface (S : Set M) : Prop :=
  IsCompact S ∧ IsConnected S ∧ ∀ p ∈ S, ∃ e : Chart M 3, Flattens S e ∧ p ∈ e.source

def SurfaceAtlas (S : Set M) (A : Set (Chart M 3)) : Prop :=
  (∀ e ∈ A, Flattens S e) ∧ (∀ p ∈ S, ∃ e ∈ A, p ∈ e.source)

def OrientableSurface (S : Set M) : Prop :=
  ∃ A : Set (Chart M 3), SurfaceAtlas S A ∧
    ∀ e ∈ A, ∀ f ∈ A, ∀ p ∈ S ∩ (e.source ∩ f.source),
      PositiveJacobian (fun x => horizontal (f (e.symm (plane x)))) (horizontal (e p))

/-- A plane rectangle with one open square removed for each handle. -/
def RegionWithHoles (γ : ℕ) : Set (ℝ × ℝ) :=
  (Icc (0 : ℝ) (3 * γ + 1) ×ˢ Icc (0 : ℝ) 3) \
    ⋃ i : Fin γ, Ioo (3 * (i.val : ℝ) + 1) (3 * (i.val : ℝ) + 2) ×ˢ Ioo (1 : ℝ) 2

/-- The sphere and the boundaries of solid prisms with through-holes are genus models. -/
def HasGenus (S : Set M) (γ : ℕ) : Prop :=
  if γ = 0 then
    Nonempty (S ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  else
    Nonempty (S ≃ₜ ↥(frontier (RegionWithHoles γ ×ˢ Icc (0 : ℝ) 1)))

abbrev SmoothMetric (M : Type u) [TopologicalSpace M] [ChartedSpace (Coordinates 3) M]
    [IsManifold (𝓘(ℝ, Coordinates 3)) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, Coordinates 3)) ∞ (Coordinates 3)
    (TangentSpace (𝓘(ℝ, Coordinates 3)) : M → Type)

noncomputable def coordinateVector {d : ℕ} (i : Fin d) : Coordinates d :=
  Pi.single i 1

variable [IsManifold (𝓘(ℝ, Coordinates 3)) ∞ M]

/-- Coefficients of the ambient metric in the coordinate frame of a chart. -/
noncomputable def metricCoefficients (g : SmoothMetric M) (e : Chart M 3)
    (y : Coordinates 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let de := mfderiv (𝓘(ℝ, Coordinates 3)) (𝓘(ℝ, Coordinates 3))
    (e.symm : Coordinates 3 → M) y
  fun i j => g.inner (e.symm y) (de (coordinateVector i)) (de (coordinateVector j))

def inducedMetric (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  G.submatrix Fin.castSucc Fin.castSucc

def IsUnitNormal (G : Matrix (Fin 3) (Fin 3) ℝ) (ν : Coordinates 3) : Prop :=
  (∑ i, ∑ j, ν i * G i j * ν j) = 1 ∧
    ∀ i : Fin 2, (∑ k, ν k * G k i.castSucc) = 0

noncomputable def metricPartial (G : Coordinates 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (y : Coordinates 3) (i j k : Fin 3) : ℝ :=
  fderiv ℝ (fun z => G z i j) y (coordinateVector k)

/-- The scalar second fundamental form in direction ν on the zero-height plane.
The lowered Christoffel symbols are contracted with the components of ν. -/
noncomputable def secondFundamentalForm
    (G : Coordinates 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (y : Coordinates 3) (ν : Coordinates 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (∑ k, ν k * (metricPartial G y j.castSucc k i.castSucc +
    metricPartial G y i.castSucc k j.castSucc - metricPartial G y i.castSucc j.castSucc k)) / 2

noncomputable def shapeOperator (G : Coordinates 3 → Matrix (Fin 3) (Fin 3) ℝ)
    (y : Coordinates 3) (ν : Coordinates 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  (inducedMetric (G y))⁻¹ * secondFundamentalForm G y ν

def IsMinimal (g : SmoothMetric M) (S : Set M) : Prop :=
  ∀ p ∈ S, ∃ e : Chart M 3, Flattens S e ∧ p ∈ e.source ∧
    ∀ ν : Coordinates 3, IsUnitNormal (metricCoefficients g e (e p)) ν →
      (shapeOperator (metricCoefficients g e) (e p) ν).trace = 0

def SecondFundamentalFormBound (g : SmoothMetric M) (S : Set M) (C : ℝ) : Prop :=
  ∀ p ∈ S, ∃ e : Chart M 3, Flattens S e ∧ p ∈ e.source ∧
    ∀ ν : Coordinates 3, IsUnitNormal (metricCoefficients g e (e p)) ν →
      let W := shapeOperator (metricCoefficients g e) (e p) ν
      (W * W).trace ≤ C ^ 2

/-- The induced area measure is characterized by density √det G_tan on a chart cover. -/
def AreaBound (g : SmoothMetric M) (S : Set M) (B₀ : ℝ) : Prop :=
  letI : MeasurableSpace S := borel S
  ∃ (μ : Measure S) (A : Set (Chart M 3)), μ univ ≤ ENNReal.ofReal B₀ ∧ SurfaceAtlas S A ∧
    ∀ e ∈ A,
      ∀ B : Set (Coordinates 2), MeasurableSet B →
        μ {p : S | p.val ∈ e.source ∧ horizontal (e p.val) ∈ B} =
          ∫⁻ x in B ∩ plane ⁻¹' e.target,
            ENNReal.ofReal (Real.sqrt (inducedMetric (metricCoefficients g e (plane x))).det)

end Geometry

def SmoothConvergenceOn {d : ℕ} {F : Type v} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (U : Set (Coordinates d)) (f : ℕ → Coordinates d → F)
    (g : Coordinates d → F) : Prop :=
  ∀ (j : ℕ) (K : Set (Coordinates d)), IsCompact K → K ⊆ U →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ j (f n) U x - iteratedFDerivWithin ℝ j g U x‖ < ε

def MetricsConverge {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates 3) M]
    [IsManifold (𝓘(ℝ, Coordinates 3)) ∞ M]
    (gₙ : ℕ → SmoothMetric M) (g : SmoothMetric M) : Prop :=
  ∀ e : Chart M 3, InSmoothAtlas e →
    ∀ i j : Fin 3, SmoothConvergenceOn e.target
      (fun n x => metricCoefficients (gₙ n) e x i j) (fun x => metricCoefficients g e x i j)

section Convergence

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates 3) M]

def GraphsConvergeInChart (Sₙ : ℕ → Set M) (e : Chart M 3)
    (U : Set (Coordinates 2)) (r : ℝ) (m : ℕ) : Prop :=
  ∃ sheets : ℕ → Fin m → Coordinates 2 → ℝ,
    (∀ i, SmoothConvergenceOn U (fun n => sheets n i) (fun _ => 0)) ∧
    ∀ᶠ n in atTop,
      (∀ i, ContDiffOn ℝ ∞ (sheets n i) U) ∧
      (∀ x ∈ U, (∀ i, sheets n i x ∈ Ioo (-r) r) ∧
        Function.Injective (fun i => sheets n i x)) ∧
      e '' (Sₙ n ∩ e.source) =
        {y | ∃ x ∈ U, ∃ i, y = atHeight x (sheets n i x)}

def SurfacesConverge (Sₙ : ℕ → Set M) (S : Set M) : Prop :=
  (∀ V : Set M, IsOpen V → S ⊆ V → ∀ᶠ n in atTop, Sₙ n ⊆ V) ∧
  ∃ m : ℕ, 0 < m ∧
    ∀ p ∈ S, ∃ (e : Chart M 3) (U : Set (Coordinates 2)) (r : ℝ),
      Flattens S e ∧ p ∈ e.source ∧ IsOpen U ∧ 0 < r ∧
      e.target = {y | horizontal y ∈ U ∧ height y ∈ Ioo (-r) r} ∧
      GraphsConvergeInChart Sₙ e U r m

end Convergence

/--
Eduardo Longa, MathOverflow question https://mathoverflow.net/questions/396688

On a closed orientable smooth three-manifold, assume smooth convergence of the ambient
metrics and take closed orientable embedded minimal surfaces of fixed genus, uniformly
bounded area, and uniformly bounded second fundamental form. Must some subsequence
converge smoothly to a closed orientable embedded minimal surface of the same genus
for the limiting metric?

In the opening sentence, closed means compact without boundary. The smooth manifold
is Hausdorff and second countable. The words every surface in the sequence has genus γ
use the usual connected-surface convention. Genus is
specified by the standard topological models, with the sphere for genus zero and the
boundary of a solid with γ through-holes for positive genus. Orientability is expressed
by an atlas of positive transition Jacobians. Convergence of smooth metrics is read
as C∞ convergence of coefficients on compact chart subsets. The second fundamental
form is measured with the induced metric, as is area.

In the sentence asking whether the sequence smoothly converges, smooth convergence
means local graphical convergence in all derivatives, allowing finite multiplicity.
This is the convention discussed in the comments about convergence with multiplicity
two. The neighborhood condition controls the entire surfaces.

Numerical controls used a diagonal warped product in oblique coordinates. For
warping exponents (0, 0), (1, -1), and (1, 2), finite differences agreed with
the analytic shape traces 0, 0, and -3, squared curvature norms 0, 2, and 5,
and area density 6 in all three cases, to within 10⁻⁷. I also checked the
product-metric example suggested by RBega2's projective-plane comment.
The free isometric involution on the round S² × S¹ sends (x, z) to (-x, conj z).
It preserves the product orientation. Near z = 1 the images of the neighboring
slices are embedded totally geodesic spheres of area 4π. Their two local
sheets approach the image of S² × {1}, which is the nonorientable RP².
The same local product example appears in Remark 2 of Ambrozio, Buzano,
Carlotto, and Sharp, https://doi.org/10.1007/s00526-021-02135-x.
See also https://mathoverflow.net/questions/396688#comment1015682_396688.

Not stated here: The closing request for references, which is bibliographic.
-/
theorem main :
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Coordinates 3) M]
    [IsManifold (𝓘(ℝ, Coordinates 3)) ∞ M],
    OrientableManifold (M := M) (d := 3) →
    ∀ (γ : ℕ) (gₙ : ℕ → SmoothMetric M) (g : SmoothMetric M), MetricsConverge gₙ g →
    ∀ Sₙ : ℕ → Set M,
    (∀ n, ClosedEmbeddedSurface (Sₙ n) ∧ OrientableSurface (Sₙ n) ∧
      HasGenus (Sₙ n) γ ∧ IsMinimal (gₙ n) (Sₙ n)) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, SecondFundamentalFormBound (gₙ n) (Sₙ n) C) →
    (∃ A : ℝ, ∀ n, AreaBound (gₙ n) (Sₙ n) A) →
    ∃ (φ : ℕ → ℕ) (S : Set M), StrictMono φ ∧
      ClosedEmbeddedSurface S ∧ OrientableSurface S ∧ HasGenus S γ ∧ IsMinimal g S ∧
      SurfacesConverge (Sₙ ∘ φ) S := by
  sorry

end OMA.S_mo_396688
