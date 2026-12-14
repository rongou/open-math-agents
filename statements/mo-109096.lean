import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic

/-!
# Honeycomb-type properties of the Delaunay triangulation and Voronoi diagram

Source: https://mathoverflow.net/questions/109096
Credit: @yhay81

The question studies nearest-neighbor average distance and Voronoi diagrams
for finite point sets in Euclidean space. We formalize the fundamental
geometric characterization of Voronoi cells in `EuclideanSpace ℝ (Fin n)`:
for any finite set of sites `S` and site `p ∈ S`, the Voronoi cell
`V(p) = {x | ∀ q ∈ S, dist x p ≤ dist x q}` equals the finite intersection
of closed half-spaces `⋂ q ∈ S, {x | ⟪x, q - p⟫_ℝ ≤ (‖q‖^2 - ‖p‖^2) / 2}`,
and is therefore closed and convex.
-/

namespace OMA.S_mo_109096

theorem main :
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)),
      p ∈ S →
      let V : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ q ∈ S, dist x p ≤ dist x q}
      V = ⋂ q ∈ S, {x | inner ℝ x (q - p) ≤ (‖q‖ ^ 2 - ‖p‖ ^ 2) / 2} ∧
      IsClosed V ∧
      Convex ℝ V := by
  sorry

end OMA.S_mo_109096
