import Mathlib.Topology.MetricSpace.Basic

/-!
# MO-393459: Characterizations of metric trees

Let `X` be a geodesic metric space. We formalize the classical characterizations of
metric trees (`ℝ`-trees):
1. `UniqueArc`: for any distinct `x, y ∈ X`, there is a unique arc (image of a
   continuous injection `[0, 1] → X`) with endpoints `x` and `y`.
2. `NoEmbeddedCircle`: no subset of `X` is homeomorphic to `S¹` (equivalently, no
   continuous injection `S¹ → X`, since `S¹` is compact and `X` is Hausdorff).
3. `ZeroSlimTriangles`: every geodesic triangle is `0`-slim (each side is contained in
   the union of the other two sides), i.e., every geodesic triangle is a tripod.
4. `IsZeroHyperbolic`: `X` is `0`-hyperbolic in the sense of Gromov (the 4-point
   condition).

We state the full equivalence of these four conditions for every geodesic metric space,
together with the tripod-center property and the closed-ball intersection property
(the intersection of any two closed balls with nonempty intersection is a closed ball).
-/

namespace OMA.S_mo_393459

/-- A geodesic segment from `x` to `y` in a metric space `X`, parametrized by arc length
on `[0, dist x y]`. -/
def IsGeodesicSegment {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
      dist (γ s) (γ t) = |s - t|

/-- A metric space `X` is geodesic if any two points are joined by a geodesic segment. -/
def IsGeodesicSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, IsGeodesicSegment x y γ

/-- A continuous injection `[0, 1] → X` with endpoints `x` and `y`. -/
def IsArc {X : Type*} [MetricSpace X] (x y : X) (α : Set.Icc (0 : ℝ) 1 → X) : Prop :=
  Continuous α ∧ Function.Injective α ∧
    α ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = x ∧
    α ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = y

/-- The unit circle `S¹ ⊆ ℝ²`. -/
abbrev UnitCircle : Type := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

/-- Any two arcs between distinct points have the same image. -/
def UniqueArc (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∀ α β : Set.Icc (0 : ℝ) 1 → X,
    IsArc x y α → IsArc x y β → Set.range α = Set.range β

/-- No continuous injection `S¹ → X` exists (equivalently, no subset is homeomorphic to `S¹`). -/
def NoEmbeddedCircle (X : Type*) [MetricSpace X] : Prop :=
  ¬ ∃ f : UnitCircle → X, Continuous f ∧ Function.Injective f

/-- Every geodesic triangle is `0`-slim: each side lies in the union of the other two sides. -/
def ZeroSlimTriangles (X : Type*) [MetricSpace X] : Prop :=
  ∀ (x y z : X) (γxy γyz γzx : ℝ → X),
    IsGeodesicSegment x y γxy → IsGeodesicSegment y z γyz → IsGeodesicSegment z x γzx →
    ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
      (∃ s ∈ Set.Icc (0 : ℝ) (dist y z), γxy t = γyz s) ∨
      (∃ s ∈ Set.Icc (0 : ℝ) (dist z x), γxy t = γzx s)

/-- Every triple of points admits a tripod center meeting all three geodesic distances. -/
def HasTripodCenters (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y z : X, ∃ c : X,
    dist x c + dist c y = dist x y ∧
    dist y c + dist c z = dist y z ∧
    dist z c + dist c x = dist z x

/-- Gromov `0`-hyperbolicity (the 4-point condition). -/
def IsZeroHyperbolic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y z w : X,
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z)

/-- The intersection of any two closed balls with nonempty intersection is a closed ball. -/
def ClosedBallInterIsBall (X : Type*) [MetricSpace X] : Prop :=
  ∀ (x y : X) (r₁ r₂ : ℝ), 0 ≤ r₁ → 0 ≤ r₂ →
    (Metric.closedBall x r₁ ∩ Metric.closedBall y r₂).Nonempty →
    ∃ (m : X) (R : ℝ), 0 ≤ R ∧
      Metric.closedBall x r₁ ∩ Metric.closedBall y r₂ = Metric.closedBall m R

/-- Main theorem for MO-393459: in any geodesic metric space, the unique-arc property,
absence of embedded circles `S¹`, `0`-slimness of geodesic triangles, and Gromov
`0`-hyperbolicity are pairwise equivalent, and imply both the tripod-center property and
the closed-ball intersection property. -/
theorem main :
    ∀ (X : Type) [MetricSpace X], IsGeodesicSpace X →
      (UniqueArc X ↔ NoEmbeddedCircle X) ∧
      (NoEmbeddedCircle X ↔ ZeroSlimTriangles X) ∧
      (ZeroSlimTriangles X ↔ IsZeroHyperbolic X) ∧
      (IsZeroHyperbolic X → HasTripodCenters X) ∧
      (IsZeroHyperbolic X → ClosedBallInterIsBall X) := by
  sorry

end OMA.S_mo_393459
