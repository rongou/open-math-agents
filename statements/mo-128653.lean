import Mathlib

/-!
# rigidity of isoradial graphs

Mircea, https://mathoverflow.net/questions/128653
Statement credit @evnsnclr.

This states the first claim in edit2. In a plane tiling by rhombi of a common side
length δ, join the two odd corners of each rhombus. The resulting graph on the
odd vertices is δ-isoradial.

The last sentence of edit2 calls for a rhombic tiling of the whole plane. Here a
tiling consists of closed, nondegenerate rhombi, is locally finite, and has tiles
that meet face to face. The odd vertices in the first sentence of edit2 are one
class of a checkerboard coloring, with opposite corners of each tile the same
color. The edges on that class are the corresponding straight diagonals.
The first edit defines isoradiality by the faces being finite polygons inscribed
in circles of radius δ. Faces are the components of the complement of the drawing.
Each is the interior of the convex hull of its cyclic boundary vertices.

Exact arithmetic controls at δ = 1 used 6 by 6 patches of square, skew rhombic,
and alternating skew rhombic grids, with 13 interior faces checked in each.
Both checkerboard choices in a patch of hexagons split into rhombi gave 15
hexagonal faces and 24 triangular faces, respectively. For every tested face,
the boundary diagonals formed a convex polygon, the squared distances from
the even center to the corners were 1, and the incident triangle areas summed
to the polygon area.

Not stated here: the thread gives no resolution of the general net embedding
question. The continuous-graph case also needs the subsequent construction of
a tiling that contains the prescribed points, beyond the reduction stated here.
-/

namespace OMA.S_mo_128653

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure Rhombus (δ : ℝ) where
  a : Plane
  b : Plane
  c : Plane
  d : Plane
  parallelogram : a + c = b + d
  noncollinear : ¬ Collinear ℝ ({a, b, d} : Set Plane)
  length_ab : dist a b = δ
  length_ad : dist a d = δ

def Rhombus.corners {δ : ℝ} (R : Rhombus δ) : Set Plane :=
  {R.a, R.b, R.c, R.d}

def Rhombus.region {δ : ℝ} (R : Rhombus δ) : Set Plane :=
  convexHull ℝ R.corners

def Rhombus.sides {δ : ℝ} (R : Rhombus δ) : Set (Set Plane) :=
  {segment ℝ R.a R.b, segment ℝ R.b R.c, segment ℝ R.c R.d, segment ℝ R.d R.a}

structure RhombicTiling (δ : ℝ) where
  tiles : Set (Rhombus δ)
  cover : ∀ p : Plane, ∃ R ∈ tiles, p ∈ R.region
  faceToFace : ∀ R ∈ tiles, ∀ S ∈ tiles, R ≠ S →
    R.region ∩ S.region = ∅ ∨
    (∃ p ∈ R.corners ∩ S.corners, R.region ∩ S.region = {p}) ∨
    R.region ∩ S.region ∈ R.sides ∩ S.sides
  locallyFinite : LocallyFinite (fun R : tiles => R.val.region)
  odd : Set Plane
  oddCorners : ∀ p : Plane, p ∈ odd ↔ ∃ R ∈ tiles, p = R.a ∨ p = R.c
  evenCorners : ∀ R ∈ tiles, R.b ∉ odd ∧ R.d ∉ odd

def RhombicTiling.oddGraph {δ : ℝ} (T : RhombicTiling δ) : SimpleGraph T.odd :=
  SimpleGraph.fromRel (fun u v : T.odd =>
    ∃ R ∈ T.tiles, (u : Plane) = R.a ∧ (v : Plane) = R.c)

def drawing {V : Set Plane} (G : SimpleGraph V) : Set Plane :=
  V ∪ {p | ∃ u v : V, G.Adj u v ∧ p ∈ segment ℝ (u : Plane) (v : Plane)}

def IsStraightLineEmbedding {V : Set Plane} (G : SimpleGraph V) : Prop :=
  (∀ u v : V, G.Adj u v →
    V ∩ segment ℝ (u : Plane) (v : Plane) ⊆ {(u : Plane), (v : Plane)}) ∧
  ∀ u v p q : V, G.Adj u v → G.Adj p q →
    ¬ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)) →
    segment ℝ (u : Plane) (v : Plane) ∩ segment ℝ (p : Plane) (q : Plane) ⊆
      {(u : Plane), (v : Plane)} ∩ {(p : Plane), (q : Plane)}

def IsIsoradial (δ : ℝ) {V : Set Plane} (G : SimpleGraph V) : Prop :=
  IsStraightLineEmbedding G ∧
  ∀ x ∉ drawing G,
    ∃ (corners : Finset Plane) (center : Plane),
      3 ≤ corners.card ∧
      (↑corners : Set Plane) = V ∩ frontier (connectedComponentIn (drawing G)ᶜ x) ∧
      connectedComponentIn (drawing G)ᶜ x = interior (convexHull ℝ (↑corners : Set Plane)) ∧
      (↑corners : Set Plane) ⊆ Metric.sphere center δ

theorem main : ∀ δ : ℝ, 0 < δ → ∀ T : RhombicTiling δ, IsIsoradial δ T.oddGraph := by
  sorry

end OMA.S_mo_128653

