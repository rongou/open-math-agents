import Mathlib

/-!
# Tetrahedron incenter iteration tree

Source: https://mathoverflow.net/questions/215068
Credit: @bufoproover

Start with a tetrahedron T with vertices a, b, c, d. Let x be the center of
its largest inscribed sphere. Subdivide T into the four tetrahedra with
vertices (a, b, c, x), (a, b, d, x), (a, c, d, x), and (b, c, d, x).
Repeat this subdivision on every child, and join each incenter to the
incenters of its children to form a tree.

The source describes a regular tetrahedral hull in the regular example
and asks what shape the hull approaches for an irregular starting
tetrahedron. The proposed answer is that the limit is still a tetrahedron,
not necessarily regular.

The vertices of each tetrahedron are four affinely independent points in
Euclidean three-space, indexed by 0 through 3. Child i replaces vertex i
by the incenter and keeps the other three vertices in their original slots.
Depth 0 consists of T alone. The hull at depth n includes the incenters at
all depths from 0 through n; the connecting segments do not change that
convex hull. The limit is taken in Hausdorff distance and is the closed
convex hull of all the incenters. The conjecture is that for every starting
tetrahedron whose edge lengths are not all equal, this limiting set is the
convex hull of four affinely independent points. The eight iterations shown
in the source are illustrative; no convergence rate is asserted. The
source also mentions replacing incenters by centroids as a separate variant.
-/

namespace OMA.S_mo_215068

open scoped Topology

abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev Tetrahedron := Affine.Simplex ℝ E 3

noncomputable def generation (T : Tetrahedron) : ℕ → Set Tetrahedron
  | 0 => {T}
  | n + 1 =>
      {S | ∃ U ∈ generation T n, ∃ i : Fin 4,
        S.points = Function.update U.points i U.incenter}

noncomputable def finiteHull (T : Tetrahedron) (n : ℕ) : Set E :=
  convexHull ℝ {p | ∃ k ≤ n, ∃ S ∈ generation T k, p = S.incenter}

noncomputable def limitHull (T : Tetrahedron) : Set E :=
  closure (convexHull ℝ {p | ∃ k : ℕ, ∃ S ∈ generation T k, p = S.incenter})

theorem main : ∀ T : Tetrahedron, ¬ T.Equilateral →
    ∃ S : Tetrahedron,
      limitHull T = convexHull ℝ (Set.range S.points) ∧
      Filter.Tendsto
        (fun n : ℕ =>
          Metric.hausdorffDist (finiteHull T n) (convexHull ℝ (Set.range S.points)))
        Filter.atTop (𝓝 0) := by
  sorry

end OMA.S_mo_215068
