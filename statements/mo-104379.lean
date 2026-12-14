import Mathlib

/-!
# Are open convex PL subsets of `ℝ^n` PL homeomorphic to `ℝ^n`?

Source: https://mathoverflow.net/questions/104379
Credit: @markbentzjr

The question asks whether every nonempty open convex piecewise-linear subset of Euclidean
`n`-space is piecewise-linearly homeomorphic to all of Euclidean `n`-space.

## Conventions

* Mathlib's `Geometry.SimplicialComplex` is a geometric simplicial complex whose vertices are
  points of the ambient vector space and whose faces are their convex hulls. A PL subset is one
  that is the underlying space of such a complex. No finiteness or local-finiteness condition is
  imposed; neither is needed for the statement.
* A map is piecewise affine on a complex if, on every simplex of the complex, it agrees with one
  affine endomorphism of the ambient space. This is the usual affine-on-each-simplex formulation
  of a PL map; passing to a common subdivision is left implicit, as is standard.
* A PL homeomorphism from `s` onto the ambient space is represented by globally defined maps
  `f` and `g` that are inverse to one another between `s` and the whole space. Continuity of `f`
  is required on `s`, while the inverse `g` is continuous globally. The map `f` is piecewise
  affine on a triangulation of `s` and `g` is piecewise affine on a triangulation of the whole
  space.
* The informal word “convex” implicitly excludes the empty set; the nonempty hypothesis is made
  explicit.
-/

namespace OMA.S_mo_104379

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset is polyhedral in the PL sense when it is the underlying space of a geometric
simplicial complex. -/
def IsPolyhedralSubset (s : Set E) : Prop :=
  ∃ K : Geometry.SimplicialComplex ℝ E, K.space = s

/-- A map is piecewise affine on a geometric simplicial complex. -/
def PiecewiseAffineOn (K : Geometry.SimplicialComplex ℝ E) (f : E → E) : Prop :=
  ∀ σ ∈ K.faces, ∃ A : E →ᵃ[ℝ] E,
    ∀ x ∈ convexHull ℝ (σ : Set E), f x = A x

/-- A piecewise-affine homeomorphism between `s` and the ambient Euclidean space. -/
def IsPLHomeomorphismOn (s : Set E) : Prop :=
  ∃ f g : E → E,
    ContinuousOn f s ∧ Continuous g ∧
      (∀ x ∈ s, g (f x) = x) ∧
      (∀ y, g y ∈ s ∧ f (g y) = y) ∧
      (∃ K L : Geometry.SimplicialComplex ℝ E,
        K.space = s ∧ L.space = (Set.univ : Set E) ∧
          PiecewiseAffineOn K f ∧ PiecewiseAffineOn L g)

/-- The positive answer to the question: every nonempty open convex PL subset of Euclidean
`n`-space is PL homeomorphic to the whole space. -/
def OpenConvexPLSubsetsArePLHomeomorphicToSpace : Prop :=
  ∀ (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin n))),
    IsOpen s → Convex ℝ s → s.Nonempty → IsPolyhedralSubset s →
      IsPLHomeomorphismOn s

/-- Is every open convex PL subset of `ℝ^n` PL homeomorphic to `ℝ^n`? -/
theorem main : OpenConvexPLSubsetsArePLHomeomorphicToSpace := by
  sorry

end OMA.S_mo_104379
