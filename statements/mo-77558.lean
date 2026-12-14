import Mathlib

/-!
# Area of distance sphere in manifold with Ricci ≥ 0

Source: https://mathoverflow.net/questions/77558 (user16750, CC BY-SA 3.0).

Let `M` be an open complete Riemannian manifold with nonnegative Ricci curvature (`Ric ≥ 0`).
By the Calabi–Yau theorem, the volume growth of `M` is at least linear. The MathOverflow question
asks whether, for any fixed point `p ∈ M` and any `R > 0`, there exists a constant `c = c(p, R) > 0`
such that `Area(∂ B(p, r)) ≥ c` for all `r > R`, where `B(p, r)` is the distance ball of radius `r`
centered at `p`.

Conventions:
* An open complete smooth Riemannian manifold without boundary has dimension `n + 1 ≥ 1` (since a
  connected `0`-manifold is a single point and hence compact), modeled on
  `Model (n + 1) := EuclideanSpace ℝ (Fin (n + 1))` with `[MetricSpace M]`, `[CompleteSpace M]`,
  `[ConnectedSpace M]`, `[NoncompactSpace M]`, `[SecondCountableTopology M]`,
  `[ChartedSpace (Model (n + 1)) M]`, `[IsManifold (𝓡 (n + 1)) ∞ M]`, and Mathlib's Riemannian
  manifold typeclasses `[RiemannianBundle ...]`, `[IsContMDiffRiemannianBundle ...]`, and
  `[IsRiemannianManifold (𝓡 (n + 1)) M]`.
* The metric tensor, Levi-Civita Christoffel symbols, Riemann curvature tensor, and Ricci tensor
  are computed in the local coordinate chart `chartAt (Model (n + 1)) p` at each point `p : M`,
  using the sign convention in which the round sphere has positive Ricci curvature.
* `RicciNonneg (n + 1) M` states that the Ricci quadratic form is positive semidefinite at every
  point `p : M`.
* `hypersurfaceArea n s` is the `n`-dimensional Hausdorff measure normalized to match Euclidean
  `n`-dimensional volume via `volume (Metric.closedBall (0 : Model n) (1 / 2)) * μH[n] s`.
  For `n = 0` (dimension `1`), this is counting measure; for `n ≥ 1`, it is the standard
  Riemannian `n`-dimensional hypersurface area.
* `frontier (Metric.ball p r)` is the topological boundary `∂ B(p, r)` of the open distance ball
  `B(p, r)`.
* Mathematical status: Anton Petrunin gave an affirmative answer on MathOverflow 77558 using
  Busemann functions (and in comments via radial projection along minimizing geodesics from a point
  at distance `2r` and Bishop–Gromov area comparison).
-/

namespace OMA.S_mo_77558

open Manifold Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators Bundle ENNReal Topology

/-- The Euclidean model space `ℝ^m`. -/
abbrev Model (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The Riemannian metric tensor pulled back to the chart around `p`. -/
noncomputable def chartMetric (m : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model m) M] [IsManifold (𝓡 m) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 m) x)]
    (p : M) (x : Model m) : Matrix (Fin m) (Fin m) ℝ :=
  let inv := (chartAt (Model m) p).symm
  let D := mfderiv (𝓡 m) (𝓡 m) inv x
  fun i j =>
    inner ℝ (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

/-- Partial derivative `∂ / ∂x^i` on `Model m`. -/
noncomputable def coordinateDerivative {m : ℕ} (i : Fin m)
    (f : Model m → ℝ) (x : Model m) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Christoffel symbols `Γ^a_{i j}` of the Levi-Civita connection in coordinates. -/
noncomputable def christoffel {m : ℕ} (g : Model m → Matrix (Fin m) (Fin m) ℝ)
    (x : Model m) (a i j : Fin m) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((g x)⁻¹) a b *
    (coordinateDerivative i (fun y => g y j b) x +
      coordinateDerivative j (fun y => g y i b) x -
      coordinateDerivative b (fun y => g y i j) x)

/-- Riemann curvature tensor component `R^a_{i j k}` in coordinates. -/
noncomputable def curvature {m : ℕ} (g : Model m → Matrix (Fin m) (Fin m) ℝ)
    (x : Model m) (a i j k : Fin m) : ℝ :=
  coordinateDerivative i (fun y => christoffel g y a j k) x -
    coordinateDerivative j (fun y => christoffel g y a i k) x +
    ∑ b, (christoffel g x a i b * christoffel g x b j k -
      christoffel g x a j b * christoffel g x b i k)

/-- Ricci tensor component `Ric_{j k} = ∑ a, R^a_{a j k}` (positive on round spheres). -/
noncomputable def ricci {m : ℕ} (g : Model m → Matrix (Fin m) (Fin m) ℝ)
    (x : Model m) (j k : Fin m) : ℝ :=
  ∑ a, curvature g x a a j k

/-- Nonnegative Ricci curvature at every point of `M`. -/
def RicciNonneg (m : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Model m) M] [IsManifold (𝓡 m) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 m) x)] : Prop :=
  ∀ (p : M) (v : Fin m → ℝ),
    0 ≤ ∑ j, ∑ k, ricci (chartMetric m p) (chartAt (Model m) p p) j k * v j * v k

/-- Normalized `n`-dimensional Hausdorff measure (Riemannian hypersurface area). -/
noncomputable def hypersurfaceArea (n : ℕ) {M : Type} [MetricSpace M] (s : Set M) : ℝ≥0∞ :=
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  volume (Metric.closedBall (0 : Model n) (1 / 2)) * Measure.hausdorffMeasure (n : ℝ) s

/-- MathOverflow 77558: on any open complete Riemannian manifold `M` with nonnegative Ricci
curvature, for every `p ∈ M` and `R > 0`, there exists `c > 0` such that
`Area(∂ B(p, r)) ≥ c` for all `r > R`. -/
theorem main :
    ∀ (n : ℕ) (M : Type)
      [MetricSpace M] [CompleteSpace M] [ConnectedSpace M] [NoncompactSpace M]
      [SecondCountableTopology M]
      [ChartedSpace (Model (n + 1)) M] [IsManifold (𝓡 (n + 1)) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace (𝓡 (n + 1)) x)]
      [IsContMDiffRiemannianBundle (𝓡 (n + 1)) ∞ (Model (n + 1))
        (fun x : M => TangentSpace (𝓡 (n + 1)) x)]
      [IsRiemannianManifold (𝓡 (n + 1)) M],
      RicciNonneg (n + 1) M →
      ∀ (p : M) (R : ℝ), 0 < R →
        ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, R < r →
          ENNReal.ofReal c ≤ hypersurfaceArea n (frontier (Metric.ball p r)) := by
  sorry

end OMA.S_mo_77558
