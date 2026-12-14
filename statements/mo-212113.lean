import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Dirichlet energy of barycentric interpolation in hyperbolic triangles

Source: https://mathoverflow.net/questions/212113
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

We give a quadrature over the open two-dimensional weight simplex. At a
weight vector, its ingredients are the two Karcher means, elementary
functions of their distances to the vertices, and real two-by-two matrices.
The derivative of the interpolation does not appear in the quadrature.
The Karcher maps use the squared-distance minimizers from the source.
-/

namespace OMA.S_mo_212113

open MeasureTheory
open scoped Matrix

abbrev Point := EuclideanSpace ℝ (Fin 2)
abbrev Triangle := Fin 3 → Point
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- Time coordinate on the positive hyperboloid in spatial coordinates. -/
noncomputable def height (x : Point) : ℝ := Real.sqrt (1 + ∑ i : Fin 2, (x i) ^ 2)

/-- The Lorentz scalar equal to the hyperbolic cosine of the distance. -/
noncomputable def coshDistance (x p : Point) : ℝ :=
  height x * height p - ∑ i : Fin 2, x i * p i

noncomputable def metricMatrix (x : Point) : Mat :=
  fun i j => (if i = j then 1 else 0) - x i * x j / (height x) ^ 2

noncomputable def klein (x : Point) : Point := (height x)⁻¹ • x

noncomputable def triangleInterior (P : Triangle) : Set Point :=
  klein ⁻¹' (interior (convexHull ℝ (Set.range fun i => klein (P i))))

/-- The two free coordinates of a strictly positive weight vector. -/
def weightTriangle : Set Point := {u | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}

def weight (u : Point) : Fin 3 → ℝ := ![u 0, u 1, 1 - u 0 - u 1]

noncomputable def weightedPotential (P : Triangle) (u x : Point) : ℝ :=
  ∑ i : Fin 3, weight u i * (Real.arcosh (coshDistance x (P i))) ^ 2 / 2

/-- A parametrization of the interior by unique squared-distance minimizers. -/
def KarcherCoordinates (P : Triangle) (c : Point → Point) : Prop :=
  Set.BijOn c weightTriangle (triangleInterior P) ∧
    ∀ u ∈ weightTriangle, ∀ x,
      weightedPotential P u (c u) ≤ weightedPotential P u x ∧
      (weightedPotential P u (c u) = weightedPotential P u x → x = c u)

noncomputable def coshGradient (x p : Point) (i : Fin 2) : ℝ :=
  height p * x i / height x - p i

/-- First derivative of half the squared distance, as a function of its cosh. -/
noncomputable def potentialSlope (q : ℝ) : ℝ := Real.arcosh q / Real.sqrt (q ^ 2 - 1)

/-- Second derivative of the same scalar function for q greater than one. -/
noncomputable def potentialCurvature (q : ℝ) : ℝ :=
  1 / (q ^ 2 - 1) - q * Real.arcosh q / (Real.sqrt (q ^ 2 - 1)) ^ 3

noncomputable def vertexHessian (x p : Point) : Mat := fun i j =>
  let q := coshDistance x p
  potentialCurvature q * coshGradient x p i * coshGradient x p j +
    potentialSlope q * (height p / height x) * metricMatrix x i j

noncomputable def weightColumns (P : Triangle) (x : Point) : Mat := fun i j =>
  let p := P (Fin.castSucc j)
  let z := P 2
  potentialSlope (coshDistance x p) * coshGradient x p i -
    potentialSlope (coshDistance x z) * coshGradient x z i

/-- The metric on the weight simplex using the explicit implicit-derivative matrix. -/
noncomputable def weightMetric (P : Triangle) (u x : Point) : Mat :=
  let H := ∑ i : Fin 3, weight u i • vertexHessian x (P i)
  let J := H⁻¹ * weightColumns P x
  J.transpose * metricMatrix x * J

noncomputable def derivativeMatrix (f : Point → Point) (x : Point) : Mat :=
  fun i j => fderiv ℝ f x (EuclideanSpace.single j 1) i

noncomputable def dirichletEnergy (P : Triangle) (f : Point → Point) : ℝ :=
  (∫ x in triangleInterior P,
    let g := metricMatrix x
    let D := derivativeMatrix f x
    (g⁻¹ * D.transpose * metricMatrix (f x) * D).trace * Real.sqrt g.det) / 2

noncomputable def weightEnergy (P Q : Triangle) (c d : Point → Point) : ℝ :=
  (∫ u in weightTriangle,
    let G := weightMetric P u (c u)
    let G' := weightMetric Q u (d u)
    (G⁻¹ * G').trace * Real.sqrt G.det) / 2

theorem main :
    ∀ (P Q : Triangle), AffineIndependent ℝ (fun i => klein (P i)) →
      AffineIndependent ℝ (fun i => klein (Q i)) →
      ∃ c d f : Point → Point,
        KarcherCoordinates P c ∧ KarcherCoordinates Q d ∧
        ContDiffOn ℝ 1 c weightTriangle ∧ ContDiffOn ℝ 1 d weightTriangle ∧
        ContDiffOn ℝ 1 f (triangleInterior P) ∧
        (∀ u ∈ weightTriangle, f (c u) = d u) ∧
        dirichletEnergy P f = weightEnergy P Q c d := by
  sorry

end OMA.S_mo_212113
