import Mathlib

/-!
# Generalized mean curvature of a square

Source: https://mathoverflow.net/questions/94727, asked by Dorian.
Answer: https://mathoverflow.net/a/94781, by Deane Yang.

The question asks what the generalized mean curvature of a square is.
In the sense of the question's first-variation identity, a square has no
generalized mean curvature vector. Its first variation has atoms at the
corners, while its boundary length measure gives those points zero mass.

The question specifies the Euclidean plane and uses the boundary perimeter
of the BV set. For a square this gives its four sides with multiplicity one,
represented here by unit-speed parametrizations. A square has positive side
length and perpendicular unit side directions. The source's identity for
δV(g) is tested on compactly supported C¹ vector fields. The tangential
divergence on each straight side is the inner product of the unit tangent
with the directional derivative of g along it. Since the square boundary is
compact, the locally integrable curvature density in that identity would
be integrable against its length measure.

Not stated here: The preceding characterization and ball questions, and
the search for singular BV examples, leave open how constancy of the
vector-valued H should be understood. The square question uses only
existence of H as defined in the post.

Numerical controls: On the unit square, used test fields agreeing with
(1 - x)^n (1 - y)^n (1, 0) on a neighborhood of the square. For n = 1, 4,
16, 64, midpoint quadrature on the four sides matched first variation -1
from the endpoint formula and boundary L¹ norms 2 / (n + 1), each within
2 × 10⁻⁷.
-/

namespace OMA.S_mo_94727

open MeasureTheory
open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure Square where
  corner : Plane
  u : Plane
  v : Plane
  side : ℝ
  side_pos : 0 < side
  norm_u : ‖u‖ = 1
  norm_v : ‖v‖ = 1
  orthogonal : inner ℝ u v = 0

def Square.edgeStart (S : Square) (i : Fin 4) : Plane :=
  ![S.corner, S.corner + S.side • S.v, S.corner, S.corner + S.side • S.u] i

def Square.edgeTangent (S : Square) (i : Fin 4) : Plane :=
  ![S.u, S.u, S.v, S.v] i

def Square.edgePoint (S : Square) (i : Fin 4) (t : ℝ) : Plane :=
  S.edgeStart i + t • S.edgeTangent i

noncomputable def Square.lengthMeasure (S : Square) : Measure Plane :=
  ∑ i : Fin 4, Measure.map (S.edgePoint i) (volume.restrict (Set.Icc 0 S.side))

noncomputable def Square.firstVariation (S : Square) (g : Plane → Plane) : ℝ :=
  ∑ i : Fin 4, ∫ t in Set.Icc 0 S.side,
    inner ℝ (S.edgeTangent i) (fderiv ℝ g (S.edgePoint i t) (S.edgeTangent i))

theorem main : ∀ S : Square,
    ¬ ∃ H : Plane → Plane, Integrable H S.lengthMeasure ∧
      ∀ g : Plane → Plane, ContDiff ℝ 1 g → HasCompactSupport g →
        S.firstVariation g = -(∫ x, inner ℝ (g x) (H x) ∂S.lengthMeasure) := by
  sorry

end OMA.S_mo_94727
