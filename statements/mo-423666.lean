import Mathlib

/-!
# Is every geodesic space with non-positively curved metric triangulable?

Source: https://mathoverflow.net/questions/423666
Credit: @myonlinecode1988

The source asks (an OPEN yes/no QUESTION, not a claim or conjecture of its author):

  Let (X, d) be a geodesic space which is also a closed manifold. Suppose d is a local CAT(0)
  metric. Is it true that X admits a triangulation? (No requiring the triangulation to be PL.)

`main` is the affirmative polarity of that question. The source does not assert the answer; a proof
of `main` or a proof of its negation both settle the question.

Conventions (Bridson-Haefliger, Metric spaces of non-positive curvature, I.1.3, II.1.1, II.1.2):
* a geodesic from x to y is an isometric embedding of the interval [0, d(x,y)] with endpoints x, y;
  a geodesic space is one in which any two points are joined by a geodesic;
* a CAT(0) space is a geodesic space in which every geodesic triangle is no fatter than its
  comparison triangle in the Euclidean plane;
* a local CAT(0) metric (non-positive curvature): every point x has a ball B(x, r), r > 0, which
  with the induced metric is a CAT(0) space;
* closed manifold = compact topological manifold without boundary (confirmed by the asker in the
  comments: compact without boundary); Hausdorff holds since X is a metric space, and second
  countability follows from compact metric;
* triangulation (not necessarily PL) = a homeomorphism from X onto the underlying space of a
  simplicial complex; as X is compact the complex is finite, so it is realised geometrically in
  some Euclidean space.
-/

namespace OMA.S_mo_423666

/-- `γ` restricted to `[0, dist x y]` is a geodesic from `x` to `y`: an isometric embedding of the
interval `[0, dist x y]` starting at `x` and ending at `y`. -/
def IsGeodesic {Y : Type*} [MetricSpace Y] (γ : ℝ → Y) (x y : Y) : Prop :=
  γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
      dist (γ s) (γ t) = |s - t|

/-- A geodesic (metric) space: any two points are joined by a geodesic. -/
def IsGeodesicSpace (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ x y : Y, ∃ γ : ℝ → Y, IsGeodesic γ x y

/-- A CAT(0) space: a geodesic space in which every geodesic triangle satisfies the CAT(0)
inequality. A geodesic triangle with vertices `x, y, z` has sides `γ₁ : x ⟶ y`, `γ₂ : x ⟶ z`,
`γ₃ : y ⟶ z`; `x' y' z'` is a comparison triangle in the Euclidean plane. Any two points of the
triangle lying on different sides lie on two sides sharing a vertex, which (the condition ranging
over all triangles, hence all labellings and orientations of the sides) may be taken to be `x`;
for two points on the same side the inequality is an equality. -/
def IsCAT0 (Y : Type*) [MetricSpace Y] : Prop :=
  IsGeodesicSpace Y ∧
    ∀ (x y z : Y) (γ₁ γ₂ γ₃ : ℝ → Y),
      IsGeodesic γ₁ x y → IsGeodesic γ₂ x z → IsGeodesic γ₃ y z →
      ∀ x' y' z' : EuclideanSpace ℝ (Fin 2),
        dist x' y' = dist x y → dist x' z' = dist x z → dist y' z' = dist y z →
        ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x z),
          dist (γ₁ s) (γ₂ t) ≤
            dist (AffineMap.lineMap x' y' (s / dist x y) : EuclideanSpace ℝ (Fin 2))
              (AffineMap.lineMap x' z' (t / dist x z))

/-- The metric is locally CAT(0) (non-positively curved): every point is the centre of a ball of
positive radius which, with the induced metric, is a CAT(0) space. -/
def IsLocallyCAT0 (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ r : ℝ, 0 < r ∧ IsCAT0 (Metric.ball x r)

/-- `X` admits a triangulation: it is homeomorphic to the underlying space of a finite geometric
simplicial complex in some Euclidean space. -/
def Triangulable (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))),
    K.faces.Finite ∧ Nonempty (X ≃ₜ K.space)

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X],
      (∃ n : ℕ, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X)) →
      IsGeodesicSpace X → IsLocallyCAT0 X → Triangulable X := by
  sorry

end OMA.S_mo_423666
