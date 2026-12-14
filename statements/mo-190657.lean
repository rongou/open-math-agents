import Mathlib

namespace OMA.S_mo_190657

open AlgebraicTopology CategoryTheory
open scoped BigOperators ContDiff Manifold

universe u

abbrev Coordinates := Fin 2 → ℝ
noncomputable abbrev surfaceModel := 𝓘(ℝ, Coordinates)

section

variable {S : Type u} [TopologicalSpace S] [ChartedSpace Coordinates S]

abbrev SurfaceDiffeomorph (S : Type u) [TopologicalSpace S] [ChartedSpace Coordinates S] :=
  Diffeomorph surfaceModel surfaceModel S S ∞

noncomputable def asContinuousMap (f : SurfaceDiffeomorph S) : ContinuousMap S S :=
  ⟨f, f.continuous⟩

abbrev SurfaceMetric (S : Type u) [TopologicalSpace S] [ChartedSpace Coordinates S]
    [IsManifold surfaceModel ∞ S] :=
  Bundle.ContMDiffRiemannianMetric surfaceModel ∞ Coordinates (TangentSpace surfaceModel : S → Type)

variable [IsManifold surfaceModel ∞ S]

noncomputable def coordinateMetric (g : SurfaceMetric S) (p : S) (z : Coordinates) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let chart := chartAt Coordinates p
  let D := mfderiv surfaceModel surfaceModel chart.symm z
  fun i j ↦ g.inner (chart.symm z) (D (Pi.single i 1)) (D (Pi.single j 1))

noncomputable def partialCoordinate (i : Fin 2) (a : Coordinates → ℝ) (z : Coordinates) : ℝ :=
  fderiv ℝ a z (Pi.single i 1)

/-- The coefficients of the Levi-Civita connection in the given coordinates. -/
noncomputable def christoffel (G : Coordinates → Matrix (Fin 2) (Fin 2) ℝ)
    (k i j : Fin 2) (z : Coordinates) : ℝ :=
  (∑ l : Fin 2, ((G z)⁻¹) k l *
    (partialCoordinate i (fun y ↦ G y j l) z +
     partialCoordinate j (fun y ↦ G y i l) z -
     partialCoordinate l (fun y ↦ G y i j) z)) / 2

/-- Gaussian curvature is the inner product of R(∂₀, ∂₁)∂₁ with ∂₀
divided by the determinant of the metric. -/
noncomputable def gaussianCurvature (g : SurfaceMetric S) (p : S) : ℝ :=
  let G := coordinateMetric g p
  let z := chartAt Coordinates p p
  let Γ := christoffel G
  (∑ k : Fin 2, G z 0 k *
    (partialCoordinate 0 (Γ k 1 1) z - partialCoordinate 1 (Γ k 0 1) z +
      ∑ l : Fin 2, (Γ k 0 l z * Γ l 1 1 z - Γ k 1 l z * Γ l 0 1 z))) / (G z).det

noncomputable def geometricDilatation (g : SurfaceMetric S) (h : SurfaceDiffeomorph S) : ℝ :=
  sSup {a : ℝ | ∃ (p : S) (v : TangentSpace surfaceModel p), v ≠ 0 ∧
    let w := mfderiv surfaceModel surfaceModel (h : S → S) p v
    a = Real.sqrt (g.inner (h p) w w) / Real.sqrt (g.inner p v v)}

end

noncomputable abbrev complexHomology (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℂ :=
  (singularHomologyFunctor (ModuleCat.{u} ℂ) n).obj (ModuleCat.of ℂ (ULift.{u} ℂ))

noncomputable abbrev homology (n : ℕ) (S : Type u) [TopologicalSpace S] : ModuleCat.{u} ℂ :=
  (complexHomology.{u} n).obj (TopCat.of S)

noncomputable def homologicalDilatation {S : Type u} [TopologicalSpace S]
    [ChartedSpace Coordinates S] (f : SurfaceDiffeomorph S) : ℝ :=
  let fStar : Module.End ℂ (homology 1 S) :=
    ((complexHomology.{u} 1).map (TopCat.ofHom (asContinuousMap f))).hom
  sSup {r : ℝ | ∃ μ : ℂ, fStar.HasEigenvalue μ ∧ r = ‖μ‖}

/--
Andrey Gogolev asked whether for every positive ε one can find a smooth
diffeomorphism homotopic to f whose dilatation in the fixed metric is strictly
less than the homological dilatation of f plus ε.
Source is https://mathoverflow.net/questions/190657.

The opening sentence is read in the closed, connected, orientable surface
convention. The manifold is smooth and without boundary, modeled on ℝ².
For a closed connected surface, complex H₂ of dimension one expresses
orientability, and complex H₁ of dimension at least four expresses genus at
least two under that orientability condition.
The same opening sentence supplies a smooth self-diffeomorphism with no
orientation restriction and its induced map on singular H₁. The occurrence
of M in H₁(M) refers to S. Complex coefficients give the complexification of
the homology action for the sentence specifying absolute values of eigenvalues.
The sentence fixing a negatively curved metric gives a smooth Riemannian metric
with negative Gaussian curvature at every point. The example of a hyperbolic
metric leaves the full curvature range in place.
The question about ε uses ordinary homotopy of continuous maps. In the displayed
derivative ratio the tangent vector is nonzero and both norms use the fixed
metric at their respective base points. The supremum equals the displayed
maximum by homogeneity and compactness of the unit tangent bundle.

Numerical controls used centered differences on the coordinate curvature
formula. The Euclidean metric gave zero and the upper half-plane metric
gave −1 within 10⁻⁶ at (0, 1) and (0.4, 2), as expected.

Not stated here: the two infimum questions ask for further bounds, Q2 uses a
different comparison dilatation, and Q3 asks about broader dependence.
The comment about joint realization by a map and a hyperbolic metric is also
a separate question.
-/
theorem main :
    ∀ {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
      [CompactSpace S] [ConnectedSpace S] [ChartedSpace Coordinates S]
      [IsManifold surfaceModel ∞ S]
      (orientable : Module.finrank ℂ (homology 2 S) = 1)
      (higherGenus : 4 ≤ Module.finrank ℂ (homology 1 S))
      (f : SurfaceDiffeomorph S) (g : SurfaceMetric S)
      (negativeCurvature : ∀ p : S, gaussianCurvature g p < 0)
      (ε : ℝ) (hε : 0 < ε),
      ∃ h : SurfaceDiffeomorph S, (asContinuousMap h).Homotopic (asContinuousMap f) ∧
        geometricDilatation g h < homologicalDilatation f + ε := by
  sorry

end OMA.S_mo_190657
