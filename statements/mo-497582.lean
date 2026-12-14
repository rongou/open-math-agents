import Mathlib

/-!
# First eigen-(one)form

Source: https://mathoverflow.net/questions/497582
Asker: stuart
Credit: @evnsnclr

On every compact smooth Riemannian manifold with vanishing first de Rham
cohomology, is every one-form in the lowest eigenspace of the Hodge Laplacian
closed?

The first paragraph specifies the range more precisely as compact manifolds
with vanishing first de Rham cohomology. The code expresses this vanishing by
requiring a smooth global primitive for every closed smooth one-form.
The question invokes the Hodge theorem for harmonic one-forms without boundary
conditions. The manifold is therefore modeled on full Euclidean space, as
for the round sphere in the question. The smooth manifolds use the usual
Hausdorff and second-countable conventions. The Riemannian volume density
defines the codifferential on orientable and nonorientable manifolds alike.

The sentence asking whether first eigenforms are closed is read universally
over nonzero one-forms at the least eigenvalue. The least eigenvalue is taken
over all real eigenvalues. In the stated cohomology range the harmonic
one-form space vanishes, as indicated by the question. The sign convention
is the nonnegative operator dδ + δd, consistent with the positive spherical
eigenvalue in the question and its use of dd* on exact forms.

Not stated here: The round sphere example is motivation. The remarks about
positive eigenvalues when first cohomology is nonzero do not specify a claim.

Robert Bryant gives round real projective three-space and a Berger metric
on the three-sphere as counterexamples.
https://mathoverflow.net/questions/497582#comment1296098_497582
https://mathoverflow.net/questions/497582#comment1296174_497582

Controls. For the flat polar metric dr² + r² dθ² and the one-form
r³ dr + r⁴ dθ, centered differences with step 10⁻⁵ matched the analytic
Laplacian coefficients (−8r, −8r²) at radii 1/2, 1, and 2 to within 10⁻⁷.
For the round and Berger metrics in the thread, exact rational arithmetic
gave invariant one-form eigenvalues (4, 4, 4) and (25/2, 2, 2) respectively,
using the squared norm ratios of dξᵢ and ξᵢ for coclosed ξᵢ. These agree
with the eigenvalues exhibited in the comments.
-/

namespace OMA.S_mo_497582

open scoped Manifold ContDiff BigOperators
open Bundle

noncomputable section

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

abbrev Tangent (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] (p : M) := TangentSpace 𝓘(ℝ, Coordinates n) p

abbrev Metric (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
    (TangentSpace 𝓘(ℝ, Coordinates n) : M → Type)

abbrev OneForm (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Coordinates n) M] :=
  (p : M) → Tangent n p →L[ℝ] ℝ

def chart (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] (p : M) := extChartAt 𝓘(ℝ, Coordinates n) p

def coordinateVector (p : M) (x : Coordinates n) (i : Fin n) :
    Tangent n ((chart n p).symm x) :=
  mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) (chart n p).symm x
    (EuclideanSpace.single i 1)

def coefficients (α : OneForm n M) (p : M) (i : Fin n) (x : Coordinates n) : ℝ :=
  α ((chart n p).symm x) (coordinateVector p x i)

def Smooth (α : OneForm n M) : Prop :=
  ∀ (p : M) (i : Fin n), ContDiffOn ℝ ∞ (coefficients α p i) (chart n p).target

def coordinateDerivative (i : Fin n) (f : Coordinates n → ℝ) (x : Coordinates n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

def exteriorDerivative (a : Fin n → Coordinates n → ℝ)
    (i j : Fin n) (x : Coordinates n) : ℝ :=
  coordinateDerivative i (a j) x - coordinateDerivative j (a i) x

def Closed (α : OneForm n M) : Prop :=
  ∀ (p : M) (x : Coordinates n), x ∈ (chart n p).target →
    ∀ i j, exteriorDerivative (coefficients α p) i j x = 0

def FirstDeRhamVanishes (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] : Prop :=
  ∀ α : OneForm n M, Smooth α → Closed α →
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ (p : M) (v : Tangent n p), α p v = mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℝ) f p v

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

def metricMatrix (g : Metric n M) (p : M) (x : Coordinates n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ g.inner ((chart n p).symm x) (coordinateVector p x i) (coordinateVector p x j)

def volumeDensity (G : Coordinates n → Matrix (Fin n) (Fin n) ℝ)
    (x : Coordinates n) : ℝ :=
  Real.sqrt (G x).det

def codifferentialOne (G : Coordinates n → Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → Coordinates n → ℝ) (x : Coordinates n) : ℝ :=
  -(∑ i, coordinateDerivative i (fun y ↦ volumeDensity G y * ∑ j, (G y)⁻¹ i j * a j y) x) /
    volumeDensity G x

def codifferentialTwo (G : Coordinates n → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → Fin n → Coordinates n → ℝ) (k : Fin n) (x : Coordinates n) : ℝ :=
  -(∑ j, G x k j * ∑ i, coordinateDerivative i (fun y ↦ volumeDensity G y *
    ∑ r, ∑ s, (G y)⁻¹ i r * (G y)⁻¹ j s * b r s y) x) / volumeDensity G x

def hodgeLaplacianOne (G : Coordinates n → Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → Coordinates n → ℝ) (k : Fin n) (x : Coordinates n) : ℝ :=
  coordinateDerivative k (codifferentialOne G a) x +
    codifferentialTwo G (exteriorDerivative a) k x

def Eigenform (g : Metric n M) (eigenvalue : ℝ) (α : OneForm n M) : Prop :=
  Smooth α ∧ α ≠ 0 ∧
    ∀ (p : M) (x : Coordinates n), x ∈ (chart n p).target → ∀ k,
      hodgeLaplacianOne (metricMatrix g p) (coefficients α p) k x =
        eigenvalue * coefficients α p k x

theorem main :
  ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] (g : Metric n M)
    (h : FirstDeRhamVanishes n M) (eigenvalue : ℝ) (α : OneForm n M)
    (hα : Eigenform g eigenvalue α)
    (hLeast : IsLeast {μ : ℝ | ∃ β : OneForm n M, Eigenform g μ β} eigenvalue),
    Closed α := by
  sorry

end

end OMA.S_mo_497582
