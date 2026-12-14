import Mathlib

/-!
# A Question about an article by Birman, Series

Source: https://mathoverflow.net/questions/446330
Asker: Amirhossein

Choose three different fundamental regions of the hyperbolic surface so that
every simple complete geodesic avoids the projected vertices of at least one.

The question refers to section 2 of Birman and Series
(https://www.math.columbia.edu/~jb/bdd-int.no-sparce.pdf).
Section 2 opens by assuming compactness and refers the noncompact case to
section 5. Its standing setting is the compact curvature −1 Riemann surface
of section 1. The question explicitly allows boundary. We use the surface
convention of geodesic boundary, as in the paper's polygonal covering model.
The surface is represented by the quotient of a closed geodesically convex
region with interior by a free, properly discontinuous, cocompact group of
orientation-preserving isometries. The upper half-plane replaces the Poincaré
disk, with its origin corresponding to UpperHalfPlane.I. Klein coordinates
send geodesic segments and complete geodesic lines to straight segments and
open chords.

Section 2 fixes a fundamental region containing the origin and having
finitely many geodesic sides. We use closed polygons whose translates cover
the universal cover with disjoint interiors, with the vertices recorded in
cyclic order. Section 2 defines an exceptional geodesic using the vertices
of the projected boundary or self-intersections on the projected boundary.
For the simple geodesics asked about, only vertex incidence applies. The
introduction describes complete geodesics as either smooth closed geodesics or
open geodesics infinite in both directions, and as avoiding the boundary.
Their lifts here are complete lines in the interior. Simplicity permits
coincident translates of a lift, as for a closed geodesic, and excludes
intersections between distinct translates. A vertex is avoided on the surface
exactly when its entire orbit misses the lifted line.

Not stated here: the nowhere-density and dimension results are background.
Section 2 also asserts the three-region claim for geodesics with bounded
self-intersections, whereas the question asks for the simple case.

Controls: Numerically compared Klein coordinates of points on vertical lines
and semicircles with their affine line equations. Checked disjoint vertical
translates, a dilation preserving the imaginary axis, and an intersecting
pair of translated semicircles against the lift condition for simplicity.
-/

namespace OMA.S_mo_446330

open Set
open scoped UpperHalfPlane MatrixGroups

noncomputable def klein (z : ℍ) : ℝ × ℝ :=
  let s := z.re ^ 2 + z.im ^ 2
  (2 * z.re / (s + 1), (s - 1) / (s + 1))

def IsGeodesicLine (L : Set ℍ) : Prop :=
  L.Nonempty ∧
    ∃ p v : ℝ × ℝ, v ≠ 0 ∧ L = klein ⁻¹' {q | ∃ t : ℝ, q = p + t • v}

noncomputable def deck {Γ : Subgroup (ℍ ≃ᵢ ℍ)} (g : Γ) : ℍ → ℍ :=
  fun z => (g : ℍ ≃ᵢ ℍ) z

def IsCompactHyperbolicSurfaceCover (U : Set ℍ) (Γ : Subgroup (ℍ ≃ᵢ ℍ)) : Prop :=
  IsClosed U ∧ (interior U).Nonempty ∧ UpperHalfPlane.I ∈ U ∧
  Convex ℝ (klein '' U) ∧
  (∀ z ∈ frontier U, ∃ L : Set ℍ, IsGeodesicLine L ∧ z ∈ L ∧ L ⊆ frontier U) ∧
  (∀ g : Γ, ∃ A : SL(2, ℝ), ∀ z : ℍ, A • z = deck g z) ∧
  (∀ g : Γ, deck g '' U = U) ∧
  (∀ (g : Γ) (z : ℍ), z ∈ U → deck g z = z → g = 1) ∧
  (∀ K : Set ℍ, K ⊆ U → IsCompact K → {g : Γ | (deck g '' K ∩ K).Nonempty}.Finite) ∧
  (∃ K : Set ℍ, IsCompact K ∧ (⋃ g : Γ, deck g '' K) = U)

structure GeodesicPolygon where
  carrier : Set ℍ
  extraSides : ℕ
  vertex : Fin (extraSides + 3) → ℍ
  vertex_injective : Function.Injective vertex
  compact : IsCompact carrier
  interior_nonempty : (interior carrier).Nonempty
  frontier_eq : frontier carrier =
    ⋃ i, klein ⁻¹' segment ℝ (klein (vertex i)) (klein (vertex (i + 1)))
  openSides_disjoint : Pairwise fun i j =>
    Disjoint (openSegment ℝ (klein (vertex i)) (klein (vertex (i + 1))))
      (openSegment ℝ (klein (vertex j)) (klein (vertex (j + 1))))
  vertices_avoid_openSides : ∀ i j,
    klein (vertex i) ∉ openSegment ℝ (klein (vertex j)) (klein (vertex (j + 1)))

def IsFundamentalRegion (U : Set ℍ) (Γ : Subgroup (ℍ ≃ᵢ ℍ))
    (R : GeodesicPolygon) : Prop :=
  UpperHalfPlane.I ∈ R.carrier ∧
  (⋃ g : Γ, deck g '' R.carrier) = U ∧
  Pairwise fun g h : Γ =>
    Disjoint (deck g '' interior R.carrier) (deck h '' interior R.carrier)

def IsSimpleCompleteGeodesic (U : Set ℍ) (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (L : Set ℍ) : Prop :=
  IsGeodesicLine L ∧ L ⊆ interior U ∧
    ∀ g : Γ, deck g '' L = L ∨ Disjoint (deck g '' L) L

def IsNonexceptional (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (L : Set ℍ) (R : GeodesicPolygon) : Prop :=
  ∀ (i : Fin (R.extraSides + 3)) (g : Γ), deck g (R.vertex i) ∉ L

theorem main :
    ∀ (U : Set ℍ) (Γ : Subgroup (ℍ ≃ᵢ ℍ)), IsCompactHyperbolicSurfaceCover U Γ →
    ∃ R : Fin 3 → GeodesicPolygon,
      (∀ i, IsFundamentalRegion U Γ (R i)) ∧
      Function.Injective (fun i => (R i).carrier) ∧
      ∀ L : Set ℍ, IsSimpleCompleteGeodesic U Γ L → ∃ i, IsNonexceptional Γ L (R i) := by
  sorry

end OMA.S_mo_446330
