import Mathlib

namespace OMA.S_mo_68329

open scoped BigOperators Manifold ContDiff

universe u

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SmoothMetric (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℝ, Coordinates n)) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, Coordinates n)) ∞ (Coordinates n)
    (TangentSpace (𝓘(ℝ, Coordinates n)) : M → Type)

noncomputable def metricCoefficients {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℝ, Coordinates n)) ∞ M]
    (g : SmoothMetric n M) (p : M) (x : Coordinates n) : Matrix (Fin n) (Fin n) ℝ :=
  let chart := extChartAt (𝓘(ℝ, Coordinates n)) p
  let tangentMap := mfderiv (𝓘(ℝ, Coordinates n)) (𝓘(ℝ, Coordinates n)) chart.symm x
  fun i j =>
    g.inner (chart.symm x) (tangentMap (EuclideanSpace.single i 1))
      (tangentMap (EuclideanSpace.single j 1))

abbrev MetricCoefficients (n : ℕ) := Coordinates n → Matrix (Fin n) (Fin n) ℝ

noncomputable def partialDerivative {n : ℕ} (i : Fin n) (f : Coordinates n → ℝ)
    (x : Coordinates n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The Levi-Civita connection coefficients Γ^a_ij. -/
noncomputable def christoffel {n : ℕ} (g : MetricCoefficients n)
    (x : Coordinates n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, (g x)⁻¹ a b *
    (partialDerivative i (fun y => g y j b) x +
     partialDerivative j (fun y => g y i b) x -
     partialDerivative b (fun y => g y i j) x)

/-- The components R^a_bcd, for R(∂c, ∂d)∂b. -/
noncomputable def riemannUpper {n : ℕ} (g : MetricCoefficients n)
    (x : Coordinates n) (a b c d : Fin n) : ℝ :=
  partialDerivative c (fun y => christoffel g y a d b) x -
    partialDerivative d (fun y => christoffel g y a c b) x +
    ∑ m, (christoffel g x a c m * christoffel g x m d b -
          christoffel g x a d m * christoffel g x m c b)

/-- The components R_abcd with all indices lowered. -/
noncomputable def riemann {n : ℕ} (g : MetricCoefficients n)
    (x : Coordinates n) (a b c d : Fin n) : ℝ :=
  ∑ m, g x a m * riemannUpper g x m b c d

noncomputable def ricci {n : ℕ} (g : MetricCoefficients n)
    (x : Coordinates n) (i j : Fin n) : ℝ :=
  ∑ a, riemannUpper g x a i a j

noncomputable def scalarCurvature {n : ℕ} (g : MetricCoefficients n)
    (x : Coordinates n) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * ricci g x i j

noncomputable def ricciRaised {n : ℕ} (g : MetricCoefficients n)
    (x : Coordinates n) (i j : Fin n) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ i a * (g x)⁻¹ j b * ricci g x a b

noncomputable def ricciNormSq {n : ℕ} (g : MetricCoefficients n)
    (x : Coordinates n) : ℝ :=
  ∑ i, ∑ j, ricciRaised g x i j * ricci g x i j

noncomputable def weyl {n : ℕ} (g : MetricCoefficients n)
    (x : Coordinates n) (a b c d : Fin n) : ℝ :=
  riemann g x a b c d -
    (g x a c * ricci g x b d - g x a d * ricci g x b c -
     g x b c * ricci g x a d + g x b d * ricci g x a c) / ((n : ℝ) - 2) +
    scalarCurvature g x * (g x a c * g x b d - g x a d * g x b c) /
      (((n : ℝ) - 1) * ((n : ℝ) - 2))

noncomputable def covDerivRicci {n : ℕ} (g : MetricCoefficients n)
    (x : Coordinates n) (k i j : Fin n) : ℝ :=
  partialDerivative k (fun y => ricci g y i j) x -
    ∑ a, (christoffel g x a k i * ricci g x a j +
          christoffel g x a k j * ricci g x i a)

noncomputable def roughLaplacianRicci {n : ℕ} (g : MetricCoefficients n)
    (x : Coordinates n) (i j : Fin n) : ℝ :=
  ∑ l, ∑ k, (g x)⁻¹ l k *
    (partialDerivative l (fun y => covDerivRicci g y k i j) x -
      ∑ a, (christoffel g x a l k * covDerivRicci g x a i j +
            christoffel g x a l i * covDerivRicci g x k a j +
            christoffel g x a l j * covDerivRicci g x k i a))

noncomputable def equationLhs {n : ℕ} (g : MetricCoefficients n)
    (x : Coordinates n) (i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * roughLaplacianRicci g x i j +
    (∑ m, ∑ l, ricciRaised g x m l * weyl g x m i l j) -
    (3 * (n : ℝ) / (4 * ((n : ℝ) - 1) ^ 2)) * ricci g x i j -
    (2 / ((n : ℝ) - 2)) *
      (∑ l, ∑ a, (g x)⁻¹ l a * ricci g x a j * ricci g x i l)

/--
Viktor Bundle, https://mathoverflow.net/questions/68329

On a closed smooth Riemannian manifold of dimension greater than four, does
constant scalar curvature, constant Ricci norm, and satisfaction of the
displayed tensor equation for a real constant λ imply that g is Einstein?

The opening sentence uses closed in the sense of compact without boundary.
The manifold is Hausdorff and second countable, with smooth charts on real
Euclidean n-space. The metric is Mathlib's smooth tangent-bundle metric,
expressed in the coordinate bases given by the derivatives of inverse charts.
The sentence requiring constant Ricci norm is encoded using its square,
which is equivalent by nonnegativity. In the sentence specifying Ric and W,
the curvature convention is R_abcd = g(R(∂c, ∂d)∂b, ∂a), with
R(X,Y) = ∇_X∇_Y − ∇_Y∇_X − ∇_[X,Y] and positive Ricci curvature on a
round sphere. The specified Laplacian is the metric trace of the second
covariant derivative. The displayed linear Ricci coefficient is used as
printed. In the final sentence, Einstein means that Ric is a constant real
multiple of g.

For a control in dimension five, Deane Yang suggested a sphere times a flat
torus. On a round two-sphere of curvature K times a flat three-torus, Ricci
has eigenvalues K, K, 0, 0, 0. The product connection preserves the two
factors, so Ricci is parallel. At K = 45/32, exact rational arithmetic in
an orthonormal product frame gives scalar curvature 45/16 and squared Ricci
norm 2025/512. The Weyl contraction has diagonal entries K²/2 on the sphere
and −K²/3 on the torus. The full left-hand side has diagonal entries
−675/1024 on both factors and vanishing off-diagonal entries, agreeing
with λg although the Ricci eigenvalues differ.
https://mathoverflow.net/questions/68329#comment172722_68329

For the unit round five-sphere, the same calculation gives Ric = 4g,
vanishing Weyl contraction, and the left-hand side −557/48 times g.
-/
theorem main :
    ∀ {n : ℕ}, 4 < n → ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓘(ℝ, Coordinates n)) ∞ M] (g : SmoothMetric n M),
    (∃ r : ℝ, ∀ (p : M) (x : Coordinates n),
      x ∈ (extChartAt (𝓘(ℝ, Coordinates n)) p).target →
      scalarCurvature (metricCoefficients g p) x = r) →
    (∃ c : ℝ, ∀ (p : M) (x : Coordinates n),
      x ∈ (extChartAt (𝓘(ℝ, Coordinates n)) p).target →
      ricciNormSq (metricCoefficients g p) x = c) →
    (∃ lam : ℝ, ∀ (p : M) (x : Coordinates n),
      x ∈ (extChartAt (𝓘(ℝ, Coordinates n)) p).target →
      ∀ i j, equationLhs (metricCoefficients g p) x i j = lam * metricCoefficients g p x i j) →
    ∃ κ : ℝ, ∀ (p : M) (x : Coordinates n),
      x ∈ (extChartAt (𝓘(ℝ, Coordinates n)) p).target →
      ∀ i j, ricci (metricCoefficients g p) x i j = κ * metricCoefficients g p x i j := by
  sorry

end OMA.S_mo_68329
