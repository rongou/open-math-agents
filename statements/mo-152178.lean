import Mathlib

namespace OMA.S_mo_152178

abbrev HorizontalCoordinates (m : ℕ) := Fin m → ℝ

abbrev Coordinates (m : ℕ) := ℝ × HorizontalCoordinates m

abbrev TotalCoordinates (m : ℕ) := Coordinates m × Coordinates m

def horizontalDot {m : ℕ} (u v : HorizontalCoordinates m) : ℝ :=
  ∑ i, u i * v i

noncomputable def hyperbolicMetric {m : ℕ} (x u v : Coordinates m) : ℝ :=
  u.1 * v.1 + Real.exp (2 * x.1) * horizontalDot u.2 v.2

noncomputable def christoffel {m : ℕ} (x u v : Coordinates m) : Coordinates m :=
  (-Real.exp (2 * x.1) * horizontalDot u.2 v.2,
    u.1 • v.2 + v.1 • u.2)

noncomputable def connectionComponent {m : ℕ} (p V : TotalCoordinates m) : Coordinates m :=
  V.2 + christoffel p.1 V.1 p.2

noncomputable def sasakiMetric {m : ℕ} (p U V : TotalCoordinates m) : ℝ :=
  hyperbolicMetric p.1 U.1 V.1 +
    hyperbolicMetric p.1 (connectionComponent p U) (connectionComponent p V)

noncomputable def productMetric {m : ℕ} (p U V : TotalCoordinates m) : ℝ :=
  hyperbolicMetric p.1 U.1 V.1 + (U.2.1 * V.2.1 + horizontalDot U.2.2 V.2.2)

/--
https://mathoverflow.net/questions/152178
Asker: Hyperbolic Asker.

The first question asks whether the Sasaki metric on the tangent bundle of real
hyperbolic n-space makes it isometric to the Riemannian product of that hyperbolic
space with flat Euclidean n-space.

The phrase ‘hyperbolic n-space’ is represented in upper half-space coordinates,
with height written as exp(-t). The metric has curvature -1 in dimension at least
two, in agreement with the comment giving the product curvature range [-1, 0].
The dimension n in the question is m + 1 in Lean, ranging over positive dimensions
and including the hyperbolic line. The height coordinate accounts for the one
distinguished real coordinate.

For ‘tangent bundle ... endowed with its Sasaki metric’, a bundle point p is a
base point and a tangent vector in the global coordinates. The metric pairs
base velocities and covariant derivatives of fiber vectors using the base
metric. The latter derivatives are computed by adding the Levi-Civita
Christoffel term to each fiber velocity. This is the coordinate formula for the
Sasaki metric in Proposition 2.1 of Musso and Tricerri,
https://doi.org/10.1007/BF01761461.

For ‘H times a flat n-space’, the second factor carries its ordinary Euclidean
dot product. ‘Isometric’ means there is a smooth bijection with smooth inverse
whose differential pulls back the product metric to the Sasaki metric.

Numerical checks used the coordinate metric matrices. In dimension one the two
matrices agreed at three sampled points. In dimensions two and three, centered
finite differences at the coordinate origin gave sectional curvature about -1
for the product base plane and for its horizontal lift at the zero vector.
At a fiber vector of norm 2 lying in the base plane, the horizontal lift had
curvature about -4, below the product lower bound of -1.

Not stated here: the second question asks for the isometry group, a separate
classification.
-/
theorem main :
    ∀ m : ℕ, ∃ f : TotalCoordinates m ≃ TotalCoordinates m,
      ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ f.symm ∧
        ∀ p U V, productMetric (f p) (fderiv ℝ f p U) (fderiv ℝ f p V) =
          sasakiMetric p U V := by
  sorry

end OMA.S_mo_152178
