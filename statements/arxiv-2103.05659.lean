import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gromov minimal volume of closed Einstein 4-manifolds

Antoine Song, *Essential minimal volume of Einstein 4-manifolds*,
§2.8, the conjecture that Theorem 7 holds for `MinVol`.
Source: https://arxiv.org/html/2103.05659
Credit: @samuelmichelich (Codex, gpt-6.2-sol)
-/

namespace OMA.S_arxiv_2103_05659

open Manifold Bundle MeasureTheory Set
open scoped Manifold ContDiff BigOperators

universe u

noncomputable section

abbrev Coordinates := EuclideanSpace ℝ (Fin 4)

abbrev SmoothMetric (M : Type u) [TopologicalSpace M]
    [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ Coordinates (TangentSpace (𝓡 4) (M := M))

abbrev MetricCoefficients := Coordinates → Matrix (Fin 4) (Fin 4) ℝ

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Coordinates M]
    [IsManifold (𝓡 4) ∞ M]

/-- Pull the metric back along the inverse chart and evaluate on coordinate vectors. -/
def chartMetric (g : SmoothMetric M) (p : M) : MetricCoefficients :=
  fun z =>
    let inv := (chartAt Coordinates p).symm
    let D := mfderiv (𝓡 4) (𝓡 4) inv z
    fun i j => g.inner (inv z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

def coordinateDerivative (i : Fin 4) (f : Coordinates → ℝ) (z : Coordinates) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

/-- Christoffel symbols of the Levi-Civita connection. -/
def christoffel (G : MetricCoefficients) (z : Coordinates) (a i j : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((G z)⁻¹) a b *
    (coordinateDerivative i (fun y => G y j b) z +
      coordinateDerivative j (fun y => G y i b) z -
      coordinateDerivative b (fun y => G y i j) z)

/-- Component `a` of the curvature vector `R(∂ᵢ, ∂ⱼ) ∂ₖ`. -/
def curvature (G : MetricCoefficients) (z : Coordinates) (a i j k : Fin 4) : ℝ :=
  coordinateDerivative i (fun y => christoffel G y a j k) z -
    coordinateDerivative j (fun y => christoffel G y a i k) z +
    ∑ b, (christoffel G z a i b * christoffel G z b j k -
      christoffel G z a j b * christoffel G z b i k)

def IsEinstein (g : SmoothMetric M) : Prop :=
  ∃ c : ℝ, ∀ p : M,
    let G := chartMetric g p
    let z := chartAt Coordinates p p
    ∀ j k, (∑ a, curvature G z a a j k) = c * G z j k

def metricPairing (G : Matrix (Fin 4) (Fin 4) ℝ) (v w : Coordinates) : ℝ :=
  ∑ i, ∑ j, G i j * v i * w j

/-- All sectional curvatures lie in `[-1, 1]`, expressed before division by
the squared area of the spanning pair. Dependent pairs satisfy the inequality
identically. -/
def HasUnitSectionalBound (g : SmoothMetric M) : Prop :=
  ∀ p : M,
    let G := chartMetric g p
    let z := chartAt Coordinates p p
    ∀ v w : Coordinates,
      |∑ a, ∑ i, ∑ j, ∑ k, ∑ l,
        curvature G z a i j k * G z a l * v i * w j * w k * v l| ≤
      metricPairing (G z) v v * metricPairing (G z) w w - (metricPairing (G z) v w)^2

/-- Curvature with all indices lowered, in the order `i, j, k, l`. -/
def curvatureCovariant (G : MetricCoefficients) (z : Coordinates) (I : Fin 4 → Fin 4) : ℝ :=
  ∑ a, G z a (I 3) * curvature G z a (I 0) (I 1) (I 2)

/-- The full squared covariant tensor norm, contracting all four indices using
the inverse metric. -/
def curvatureNormSq (G : MetricCoefficients) (z : Coordinates) : ℝ :=
  ∑ I : Fin 4 → Fin 4, ∑ J : Fin 4 → Fin 4,
    (∏ k : Fin 4, ((G z)⁻¹) (I k) (J k)) *
      curvatureCovariant G z I * curvatureCovariant G z J

/-- Disjoint pieces of the finite cover in its given order. -/
def chartPiece {n : ℕ} (p : Fin n → M) (i : Fin n) : Set M :=
  (chartAt Coordinates (p i)).source \ ⋃ j ∈ {j : Fin n | j < i},
    (chartAt Coordinates (p j)).source

def integrateMetric {n : ℕ} (p : Fin n → M) (g : SmoothMetric M)
    (density : MetricCoefficients → Coordinates → ℝ) : ℝ :=
  ∑ i : Fin n,
    ∫ z in (chartAt Coordinates (p i)) '' chartPiece p i,
      density (chartMetric g (p i)) z * Real.sqrt (Matrix.det (chartMetric g (p i) z))

/-- Gromov's minimal volume, using all smooth metrics with `|sec| ≤ 1`. -/
def minVol {n : ℕ} (p : Fin n → M) : ℝ :=
  sInf {v : ℝ | ∃ g : SmoothMetric M,
    HasUnitSectionalBound g ∧ v = integrateMetric p g (fun _ _ => 1)}

/-- Euler characteristic on a closed Einstein 4-manifold by Chern–Gauss–Bonnet.
The squared norm of the covariant curvature tensor is four times that of the
curvature operator on two-forms in the normalization of Song's equation (2). -/
def eulerCharacteristic {n : ℕ} (p : Fin n → M) (g : SmoothMetric M) : ℝ :=
  integrateMetric p g curvatureNormSq / (32 * Real.pi^2)

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [CompactSpace M] [ChartedSpace Coordinates M] [IsManifold (𝓡 4) ∞ M]
        (g : SmoothMetric M) (_ : IsEinstein g) (n : ℕ) (p : Fin n → M)
        (_ : (⋃ i : Fin n, (chartAt Coordinates (p i)).source) = Set.univ),
        C⁻¹ * eulerCharacteristic p g ≤ minVol p ∧
          minVol p ≤ C * eulerCharacteristic p g := by
  sorry

end

end OMA.S_arxiv_2103_05659
