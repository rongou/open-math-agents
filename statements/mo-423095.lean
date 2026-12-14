import Mathlib

namespace OMA.S_mo_423095

open MeasureTheory
open scoped BigOperators ContDiff Manifold Topology

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord n) M]

abbrev Tangent (x : M) := TangentSpace (𝓘(ℝ, Coord n)) x

abbrev OneForm (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Coord n) M] :=
  (x : M) → (Tangent (n := n) x →L[ℝ] Tangent (n := n) x)

noncomputable def coordVector (c : M) (y : Coord n) (i : Fin n) :
    Tangent (n := n) ((chartAt (Coord n) c).symm y) :=
  mfderiv (𝓘(ℝ, Coord n)) (𝓘(ℝ, Coord n)) (chartAt (Coord n) c).symm y
    (EuclideanSpace.single i 1)

noncomputable def formComponent (A : OneForm n M) (c : M) (i a : Fin n) (y : Coord n) : ℝ :=
  let chart := chartAt (Coord n) c
  let v : Coord n := mfderiv (𝓘(ℝ, Coord n)) (𝓘(ℝ, Coord n)) chart (chart.symm y)
    (A (chart.symm y) (coordVector c y i))
  v a

def SmoothOneForm (A : OneForm n M) : Prop :=
  ∀ (c : M) (i a : Fin n),
    ContDiffOn ℝ ∞ (formComponent A c i a) (chartAt (Coord n) c).target

noncomputable def metricMatrix
    (g : (x : M) → Tangent (n := n) x →L[ℝ] Tangent (n := n) x →L[ℝ] ℝ)
    (c : M) (y : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => g ((chartAt (Coord n) c).symm y) (coordVector c y i) (coordVector c y j)

/-- A positive definite symmetric bilinear form on each tangent space with smooth coefficients. -/
structure SmoothMetric (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Coord n) M] where
  inner (x : M) : Tangent (n := n) x →L[ℝ] Tangent (n := n) x →L[ℝ] ℝ
  symm (x : M) (u v : Tangent (n := n) x) : inner x u v = inner x v u
  pos (x : M) (u : Tangent (n := n) x) : u ≠ 0 → 0 < inner x u u
  smooth (c : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y => metricMatrix inner c y i j) (chartAt (Coord n) c).target

noncomputable def coordDeriv (i : Fin n) (f : Coord n → ℝ) (y : Coord n) : ℝ :=
  fderiv ℝ f y (EuclideanSpace.single i 1)

/-- Christoffel symbols with lower indices i and j and upper index a. -/
noncomputable def christoffel (g : SmoothMetric n M) (c : M) (y : Coord n)
    (i j a : Fin n) : ℝ :=
  let G := metricMatrix g.inner c
  (∑ b : Fin n, (G y)⁻¹ a b *
    (coordDeriv i (fun z => G z j b) y + coordDeriv j (fun z => G z i b) y -
      coordDeriv b (fun z => G z i j) y)) / 2

/-- Components of the induced covariant derivative of a tangent-valued one-form. -/
noncomputable def covariantComponent (g : SmoothMetric n M) (A : OneForm n M)
    (c : M) (y : Coord n) (i j a : Fin n) : ℝ :=
  coordDeriv i (formComponent A c j a) y +
    ∑ b : Fin n, (christoffel g c y i b a * formComponent A c j b y -
      christoffel g c y i j b * formComponent A c b a y)

/-- The contraction with one metric factor and one inverse metric factor per covariant index. -/
noncomputable def tensorNormSq {k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (A : (Fin k → Fin n) → Fin n → ℝ) : ℝ :=
  ∑ i : Fin k → Fin n, ∑ j : Fin k → Fin n, ∑ a : Fin n, ∑ b : Fin n,
    (∏ r : Fin k, G⁻¹ (i r) (j r)) * G a b * A i a * A j b

/-- The first chart in the cover whose source contains a point supplies its volume integral. -/
def chartPiece {m : ℕ} (centers : Fin m → M) (s : Fin m) : Set (Coord n) :=
  let chart := chartAt (Coord n) (centers s)
  chart.target ∩ {y | ∀ t : Fin m, t < s → chart.symm y ∉ (chartAt (Coord n) (centers t)).source}

noncomputable def integrate {m : ℕ} (g : SmoothMetric n M) (centers : Fin m → M)
    (f : M → Coord n → ℝ) : ℝ :=
  ∑ s : Fin m, ∫ y in chartPiece centers s,
    f (centers s) y * Real.sqrt (metricMatrix g.inner (centers s) y).det

noncomputable def h1NormSq {m : ℕ} (g : SmoothMetric n M) (centers : Fin m → M)
    (A : OneForm n M) : ℝ :=
  integrate g centers (fun c y =>
    let G := metricMatrix g.inner c y
    tensorNormSq (k := 1) G (fun i a => formComponent A c (i 0) a y) +
    tensorNormSq (k := 2) G (fun i a => covariantComponent g A c y (i 0) (i 1) a))

noncomputable def exteriorL2NormSq {m : ℕ} (g : SmoothMetric n M) (centers : Fin m → M)
    (A : OneForm n M) : ℝ :=
  integrate g centers (fun c y =>
    tensorNormSq (k := 2) (metricMatrix g.inner c y) (fun i a =>
      covariantComponent g A c y (i 0) (i 1) a -
      covariantComponent g A c y (i 1) (i 0) a) / 2)

def CauchyFor {V : Type*} [Sub V] (normSq : V → ℝ) (A : ℕ → V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p q : ℕ, N ≤ p → N ≤ q → normSq (A p - A q) < ε

/--
MathOverflow 423095 by MyShepherd, https://mathoverflow.net/questions/423095.

On every compact Riemannian manifold, does the exterior covariant derivative
on tangent-valued one-forms have closed range from H¹ into L² of
tangent-valued two-forms?

The opening assumption of a compact Riemannian manifold uses the usual
smooth, Hausdorff, second-countable, boundaryless convention. The dimension
is arbitrary. The opening definitions of the H¹ and L² inner products give
the squared norms used here, with the induced Levi-Civita connection in
coordinates and the Riemannian volume density √det(g). Compactness gives a
finite chart cover. Assigning each point to the first chart that contains it
integrates over the manifold once, with no orientability assumption.
The prescription dE = Alt(∇E) uses the difference of the two orders of the
first two indices, viewed as a two-form. The induced two-form norm counts each
unordered pair once, giving the factor 1/2 in the contraction over ordered
pairs. Normalizing the alternation itself by 1/2 yields the same range.

The sentence asking whether d from H¹ to L² has closed range is expressed
using the completions of smooth sections. Every L²-Cauchy sequence of images
of smooth inputs must have the same L² limit as the images of an H¹-Cauchy
sequence of smooth inputs. Density and continuity identify these latter
limits with the range of the extended operator. The Cauchy and convergence
conditions use squared norms, which give the same conditions as the norms.

Numerical controls used centered finite differences on coordinate formulas.
For g = exp(2x) dx² and the one-form with component x², the covariant
component at x = 0.3 was 0.6 and its alternation was zero, as expected.
For the constant two-dimensional metric with diagonal entries 2 and
off-diagonal entries 1, the squared two-form norm of d(x₁ dx₂ ⊗ ∂₁)
was 0.6666666667, compared with g₁₁ / det(g) = 2/3.
For the round unit sphere times a unit circle, the components of
d(∇∂θ)(∂θ, ∂φ) at θ = 0.8 were (0, −1.00000007, 0), compared with the
product curvature components (0, −1, 0).

Not stated here: the introductory splitting for the gradient and the
estimates in the attempted argument are background for the closed-range question.
-/
theorem main : ∀ {n : ℕ} (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Coord n) M]
    [IsManifold (𝓘(ℝ, Coord n)) ∞ M]
    (g : SmoothMetric n M) {m : ℕ} (centers : Fin m → M)
    (cover : ∀ x : M, ∃ s : Fin m, x ∈ (chartAt (Coord n) (centers s)).source)
    (A : ℕ → OneForm n M),
    (∀ k, SmoothOneForm (A k)) → CauchyFor (exteriorL2NormSq g centers) A →
    ∃ B : ℕ → OneForm n M, (∀ k, SmoothOneForm (B k)) ∧
      CauchyFor (h1NormSq g centers) B ∧
      Filter.Tendsto (fun k => exteriorL2NormSq g centers (A k - B k)) Filter.atTop (𝓝 0) := by
  sorry

end OMA.S_mo_423095
