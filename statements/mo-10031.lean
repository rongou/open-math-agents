import Mathlib

/-!
# Collapsing the medial axis of a polytope

Shinpei asks whether the medial axis of every convex polyhedron in hyperbolic
three-space is collapsible. https://mathoverflow.net/questions/10031

Following the title's use of polytope, the domain consists of compact convex
hulls of finitely many points in hyperbolic space. The definition with
inscribed round balls treats the polyhedron as a solid with nonempty interior. We use the
Klein model, where these convex hulls are ordinary Euclidean convex hulls
inside the open unit ball. The ball formula tests the hyperbolic cosine of
distance against the hyperbolic cosine of the radius.

The asker's definition of the medial axis specifies maximality under set
inclusion and at least two distinct tangency points on the boundary.
Tangency means contact between the sphere and the boundary of the solid.
The sentence about adding the boundary 1-skeleton specifies the polygonal
completion used for collapsing. Its cells are the closures of the
medial-center strata with a fixed set of tangent facets, together with the
boundary vertices and edges. The definition of collapsibility by simplicial
homotopies removing single cells is represented by elementary simplicial
collapses on the barycentric triangulation of these polygonal cells.

Numerical controls compared the affine facet-distance minima at sample points
with the expected tangencies in a regular tetrahedron and cube centered at the
Klein origin. The center-to-facet contacts were also checked with the ball
formula. The completed cell counts (vertices, edges, polygons) were (5, 10, 6)
and (9, 20, 12), respectively. Free-face deletion collapsed their barycentric
triangulations in 56 and 112 elementary steps.

Not stated here: The Euclidean analogue and contractibility are background
to the hyperbolic collapsibility question.
-/

namespace OMA.S_mo_10031

abbrev Point := EuclideanSpace ℝ (Fin 3)

def kleinSpace : Set Point := {x | ‖x‖ < 1}

noncomputable def coshDistance (x y : Point) : ℝ :=
  (1 - inner ℝ x y) / (Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2))

def roundBall (x : Point) (r : ℝ) : Set Point :=
  {y ∈ kleinSpace | coshDistance x y ≤ Real.cosh r}

def onSphere (x : Point) (r : ℝ) (y : Point) : Prop :=
  y ∈ kleinSpace ∧ coshDistance x y = Real.cosh r

def IsMedialBall (X : Set Point) (x : Point) (r : ℝ) : Prop :=
  x ∈ kleinSpace ∧ 0 < r ∧ roundBall x r ⊆ X ∧
    (∀ y ∈ kleinSpace, ∀ s > 0,
      roundBall y s ⊆ X → roundBall x r ⊆ roundBall y s →
      roundBall y s ⊆ roundBall x r) ∧
    ∃ p ∈ frontier X, ∃ q ∈ frontier X, p ≠ q ∧ onSphere x r p ∧ onSphere x r q

def IsFace (X F : Set Point) : Prop :=
  F.Nonempty ∧ ∃ (u : Point) (b : ℝ), u ≠ 0 ∧
    (∀ x ∈ X, inner ℝ u x ≤ b) ∧ F = {x ∈ X | inner ℝ u x = b}

noncomputable def faceDimension (F : Set Point) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ F).direction

def tangentFacets (X : Set Point) (x : Point) (r : ℝ) : Set (Set Point) :=
  {F | IsFace X F ∧ faceDimension F = 2 ∧ ∃ y ∈ F, onSphere x r y}

def medialCells (X : Set Point) : Set (Set Point) :=
  {F | IsFace X F ∧ faceDimension F ≤ 1} ∪
    {F | F.Nonempty ∧ ∃ A : Set (Set Point),
      F = closure {x | ∃ r, IsMedialBall X x r ∧ tangentFacets X x r = A}}

abbrev Simplex := Finset (Set Point)

def barycentricSimplices (cells : Set (Set Point)) : Set Simplex :=
  {s | s.Nonempty ∧ (∀ F ∈ s, F ∈ cells) ∧
    ∀ F ∈ s, ∀ G ∈ s, F ⊆ G ∨ G ⊆ F}

def ElementaryCollapse (K L : Set Simplex) : Prop :=
  ∃ s ∈ K, ∃ t ∈ K, s ⊂ t ∧ t.card = s.card + 1 ∧
    (∀ u ∈ K, s ⊂ u → u = t) ∧ L = {u ∈ K | u ≠ s ∧ u ≠ t}

def Collapsible (K : Set Simplex) : Prop :=
  ∃ F : Set Point, Relation.ReflTransGen ElementaryCollapse K
    ({({F} : Simplex)} : Set Simplex)

theorem main :
    ∀ V : Finset Point, (↑V : Set Point) ⊆ kleinSpace →
    (interior (convexHull ℝ (↑V : Set Point))).Nonempty →
    Collapsible (barycentricSimplices (medialCells (convexHull ℝ (↑V : Set Point)))) := by
  sorry

end OMA.S_mo_10031
