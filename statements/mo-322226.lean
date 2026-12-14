import Mathlib

namespace OMA.S_mo_322226

open Set
open scoped Manifold ContDiff

abbrev Coordinates (d : ℕ) := EuclideanSpace ℝ (Fin d)

section

variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]

abbrev Metric :=
  Bundle.ContMDiffRiemannianMetric (𝓡∂ d) ∞ (Coordinates d)
    (TangentSpace (𝓡∂ d) : M → Type _)

/-- Orientability means that locally constant signs in the atlas charts can be
chosen compatibly with the signs of the transition determinants. -/
def IsOrientable : Prop :=
  ∃ sign : M → M → ℝ,
    (∀ a, ContinuousOn (sign a) (extChartAt (𝓡∂ d) a).source) ∧
    (∀ a p, p ∈ (extChartAt (𝓡∂ d) a).source → sign a p = 1 ∨ sign a p = -1) ∧
    ∀ a b p : M,
      p ∈ (extChartAt (𝓡∂ d) a).source →
      p ∈ (extChartAt (𝓡∂ d) b).source →
      let e := extChartAt (𝓡∂ d) a
      let f := extChartAt (𝓡∂ d) b
      0 < sign a p * sign b p *
        LinearMap.det (fderivWithin ℝ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' f.source)
          (e p)).toLinearMap

/-- The metric pulled back by the inverse extended chart. -/
noncomputable def metricInChart (g : Metric (d := d) (M := M))
    (a : M) (x u v : Coordinates d) : ℝ :=
  let e := extChartAt (𝓡∂ d) a
  let D := mfderivWithin (𝓡 d) (𝓡∂ d) e.symm e.target x
  g.inner (e.symm x) (D u) (D v)

def timeInterval (T : WithTop ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ (t : WithTop ℝ) ≤ T}

/-- The affinely parametrized geodesic equation in coordinates, written in
Euler–Lagrange form for the Riemannian energy. -/
def IsGeodesicOn (g : Metric (d := d) (M := M)) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ) (𝓡∂ d) ∞ γ s ∧
    ∀ t ∈ interior s, ∀ a : M, γ t ∈ (extChartAt (𝓡∂ d) a).source →
      let e := extChartAt (𝓡∂ d) a
      let x := e ∘ γ
      let v := deriv x t
      let acc := deriv (deriv x) t
      let G := metricInChart g a
      let DG (u y z : Coordinates d) :=
        fderivWithin ℝ (fun x' ↦ G x' y z) e.target (x t) u
      ∀ w : Coordinates d,
        2 * G (x t) acc w + 2 * DG v v w = DG w v v

def IsMaximalGeodesicFrom (g : Metric (d := d) (M := M))
    (p : M) (v : TangentSpace (𝓡∂ d) p) (T : WithTop ℝ) (γ : ℝ → M) : Prop :=
  0 < T ∧ IsGeodesicOn g γ (timeInterval T) ∧
    (⟨γ 0, mfderivWithin 𝓘(ℝ) (𝓡∂ d) γ (timeInterval T) 0 1⟩ :
      TangentBundle (𝓡∂ d) M) = ⟨p, v⟩ ∧
    ∀ (U : WithTop ℝ) (η : ℝ → M), T < U →
      IsGeodesicOn g η (timeInterval U) → ¬ EqOn η γ (timeInterval T)

end

/--
Ali, non-self-intersecting geodesics, https://mathoverflow.net/questions/322226

On a smooth compact orientable Riemannian manifold with smooth boundary of
dimension at least three, fix a maximal geodesic from a boundary point which
exits at a boundary point. Can the initial unit direction be perturbed by an
arbitrarily small amount at the same point so that the resulting maximal
geodesic has no self-intersections?

The smooth manifold is Hausdorff and second countable and uses the closed
Euclidean half-space model, as in smooth manifolds with boundary.
In the sentence describing a geodesic starting at the boundary and exiting the
manifold, the unit directions over the boundary are taken in the ambient
tangent spaces of the manifold restricted to its boundary. Initial velocities
are right derivatives. The phrase maximal geodesic is modeled by forward
nonextendibility in the manifold. The given exit is a finite terminal time at
the boundary. This permits earlier boundary contacts if the geodesic continues
in the manifold. The question about the perturbed geodesic specifies its initial
conditions, so its terminal time is allowed to be infinite. Non-self-intersecting
means injective on the entire forward interval, including its endpoints when
present. Closeness of directions at the same base point uses the norm of their
difference in the given metric.

Not stated here: the edit asks about genericity without specifying a parameter
space or a meaning of generic.

Control: the product of the round unit two-sphere with [-2, 2], quotiented
by (x, z) ↦ (-x, -z), is orientable because each factor map reverses orientation.
For a lift starting at height 2 with spherical speed a and downward speed b,
the exit time is 4 / b. The two times 2 / b ± π / (2 * a) lie strictly before
exit and project to the same point whenever 4 * a > π * b. At those times the
heights are opposite and the spherical points are antipodal. For speed pairs
(cos θ, sin θ) with θ equal to 0.74, π / 4, and 0.83, and spherical azimuths
0, 0.1, and 1.2, a numerical check compared one lifted point with the negative
of the other in ℝ⁴ to within 10⁻¹². It also checked the two times against the
exit time and verified that the projected endpoints were distinct.
-/
theorem main :
    ∀ (d : ℕ) [NeZero d] (M : Type*) [TopologicalSpace M]
      [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
      [T2Space M] [SecondCountableTopology M] [CompactSpace M],
    3 ≤ d → IsOrientable (d := d) (M := M) →
    ∀ (g : Metric (d := d) (M := M)) (p q : M),
    p ∈ (𝓡∂ d).boundary M → q ∈ (𝓡∂ d).boundary M →
    ∀ (v : TangentSpace (𝓡∂ d) p), g.inner p v v = 1 →
    ∀ (T : ℝ) (γ : ℝ → M), IsMaximalGeodesicFrom g p v T γ → γ T = q →
    ∀ ε : ℝ, 0 < ε →
      ∃ (w : TangentSpace (𝓡∂ d) p) (U : WithTop ℝ) (η : ℝ → M),
        g.inner p w w = 1 ∧ g.inner p (w - v) (w - v) < ε ^ 2 ∧
        IsMaximalGeodesicFrom g p w U η ∧ InjOn η (timeInterval U) := by
  sorry

end OMA.S_mo_322226
