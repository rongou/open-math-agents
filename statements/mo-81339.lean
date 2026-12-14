import Mathlib

/-!
# Poincaré–Hopf and the index of a vector field

MathOverflow question by marc, https://mathoverflow.net/questions/81339.
Tom Goodwillie confirms the claim at https://mathoverflow.net/questions/81339#comment208646_81339.
Credit: @evnsnclr

For a smooth vector field with isolated zeros on a compact smooth manifold without
boundary, the sum of the local indices is the degree of the outward Gauss map of a
Euclidean tube around the manifold. The manifold may be nonorientable.

The sentence describing the extension to a tube and its boundary Gauss map invokes
the compact boundaryless embedded setting of Milnor, *Topology from the
Differentiable Viewpoint*, §6, Theorem 1.
https://people.dm.unipi.it/benedett/MILNOR-TDVPOINT.pdf#page=21
Here a tube is his closed epsilon
neighborhood, with the unique nearest-point projection smooth on a neighborhood
of the tube. Its boundary and the target unit sphere use the outward-normal-first
orientations from the same Euclidean space. Degree is the signed count at a
regular value, summed across all source components. The ambient dimension is
positive, as required for the outward unit normals in the question.

The sentence about defining the index in a small open ball is implemented by
taking the degree of the normalized coordinate field on the sphere bounding a
closed ball inside the chart. The ball contains no other zero. In dimension
zero the local index is one, the sign of the empty determinant. The question
assumes isolated zeros, so the degree definition applies to degenerate zeros too.

Numerical controls at tube radius 0.1 compared the local index sum with the
signed count of Gauss preimages. On the unit circle the angular field
sin³(θ) has two degenerate zeros of indices +1 and -1, and the two boundary
circles contribute +1 and -1 to the Gauss count. For the real projective plane
embedded by trace-shifted rank-one projections, the gradient of the Rayleigh
quotient of diag(-1, 0, 1) / √2 has indices +1, -1, +1 at the eigenlines.
Finite differences gave the same three Gauss signs at that unit normal.

Not stated here: the further identification with the Euler characteristic and the
proof by extension and homotopy. The equality with the Gauss-map degree is the
explicit claim about the index sum in the question.
-/

namespace OMA.S_mo_81339

open Set Metric
open scoped Manifold ContDiff

noncomputable section

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Keep the derivative on the source tangent hyperplane and send the source
unit normal to the target unit normal. The determinant gives the sign in the
two boundary orientations. -/
def sphereDerivativeDet [FiniteDimensional ℝ E] (f : E → E) (normal : E → E)
    (x : E) : ℝ :=
  let n := normal x
  let tangentProjection := ContinuousLinearMap.id ℝ E - InnerProductSpace.rankOne ℝ n n
  let derivative := (fderiv ℝ f x).comp tangentProjection
  LinearMap.det (derivative + InnerProductSpace.rankOne ℝ (f x) n).toLinearMap

def RegularSphereValue [FiniteDimensional ℝ E] (S : Set E) (normal f : E → E)
    (y : E) : Prop :=
  ∀ x ∈ S, f x = y → sphereDerivativeDet f normal x ≠ 0

/-- Degree of a map from an oriented Euclidean hypersurface into the unit
sphere. The ambient map supplies the derivative along the hypersurface. -/
def HasSphereDegree [FiniteDimensional ℝ E] (S : Set E) (normal f : E → E)
    (degree : ℤ) : Prop :=
  MapsTo f S (sphere 0 1) ∧
  (∃ y ∈ sphere 0 1, RegularSphereValue S normal f y) ∧
  ∀ y ∈ sphere 0 1, RegularSphereValue S normal f y →
    let fiber := {x ∈ S | f x = y}
    fiber.Finite ∧
      (∑ᶠ x : fiber, (if sphereDerivativeDet f normal x.1 < 0 then (-1 : ℤ) else 1)) =
        degree

def tube (S : Set E) (ε : ℝ) : Set E :=
  {x | ∃ p ∈ S, dist x p ≤ ε}

def IsTubularProjection (S : Set E) (ε : ℝ) (r : E → E) : Prop :=
  0 < ε ∧ ∃ U : Set E, IsOpen U ∧ tube S ε ⊆ U ∧ ContDiffOn ℝ ∞ r U ∧
    ∀ x ∈ U, r x ∈ S ∧ ∀ p ∈ S, dist x p ≤ dist x (r x) → p = r x

def gaussMap (ε : ℝ) (r : E → E) (x : E) : E :=
  ε⁻¹ • (x - r x)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]

abbrev euclideanModel (n : ℕ) := modelWithCornersSelf ℝ (Euclidean n)

def coordinateField (v : ∀ p : M, TangentSpace (euclideanModel n) p)
    (p : M) (x : Euclidean n) : Euclidean n :=
  VectorField.mpullback (euclideanModel n) (euclideanModel n)
    (extChartAt (euclideanModel n) p).symm v x

def HasLocalIndex (v : ∀ p : M, TangentSpace (euclideanModel n) p)
    (p : M) (index : ℤ) : Prop :=
  if n = 0 then index = 1 else
    let chart := extChartAt (euclideanModel n) p
    let center := chart p
    let w := coordinateField v p
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall center ρ ⊆ chart.target ∧
      (∀ x ∈ closedBall center ρ, w x = 0 ↔ x = center) ∧
      HasSphereDegree (sphere center ρ) (fun x => ρ⁻¹ • (x - center))
        (fun x => ‖w x‖⁻¹ • w x) index

theorem main : ∀ {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
    [IsManifold (euclideanModel n) ∞ M] [CompactSpace M]
    (e : M → Euclidean (k + 1))
    (he : Manifold.IsSmoothEmbedding (euclideanModel n) (euclideanModel (k + 1)) ∞ e)
    (v : ∀ p : M, TangentSpace (euclideanModel n) p)
    (hv : ContMDiff (euclideanModel n) (euclideanModel n).tangent ∞
      (fun p => (⟨p, v p⟩ : TangentBundle (euclideanModel n) M)))
    (hzeros : IsDiscrete {p | v p = 0})
    (ε : ℝ) (r : Euclidean (k + 1) → Euclidean (k + 1))
    (hr : IsTubularProjection (range e) ε r),
    ∃ index : {p // v p = 0} → ℤ,
      (∀ p, HasLocalIndex v p.1 (index p)) ∧
      HasSphereDegree (frontier (tube (range e) ε)) (gaussMap ε r) (gaussMap ε r)
        (∑ᶠ p, index p) := by
  sorry

end

end OMA.S_mo_81339
