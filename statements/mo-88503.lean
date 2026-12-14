import Mathlib

/-!
# Mean number of vertices in small components of a random geometric graph

Source: https://mathoverflow.net/questions/88503

The sample consists of independent uniform points in a Euclidean disk. For each
possible vertex set of size at most `k`, integrate the indicator of its internal
connectivity over its own point locations. Conditional on these locations, each
outside point must independently avoid the union of the distance-`D` disks
centered at those locations. This gives an exact finite sum of integrals.
-/

namespace OMA.S_mo_88503

open MeasureTheory
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def disk (R : ℝ) : Set Plane := Metric.closedBall 0 R

noncomputable def uniformDisk (R : ℝ) : Measure Plane :=
  (volume (disk R))⁻¹ • volume.restrict (disk R)

/-- The geometric graph on labeled sample points, including edges at distance exactly `D`. -/
def geometricGraph {ι : Type} (D : ℝ) (x : ι → Plane) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ dist (x i) (x j) ≤ D
  symm := ⟨fun {i j} h => ⟨h.1.symm, by simpa only [dist_comm (x j) (x i)] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The event that the vertex set is exactly one connected component. -/
def isComponent {ι : Type} (D : ℝ) (x : ι → Plane) (S : Finset ι) : Prop :=
  ∃ C : (geometricGraph D x).ConnectedComponent, C.supp = (S : Set ι)

/-- Count the vertices in all connected components with at most `k` vertices. -/
noncomputable def smallVertexCount {N : ℕ} (D : ℝ) (k : ℕ) (x : Fin N → Plane) : ℝ≥0∞ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun S => S.card ≤ k),
    (S.card : ℝ≥0∞) * Set.indicator {x | isComponent D x S} 1 x

/-- The locations of one point that has no edge to the candidate component. -/
def avoidance {ι : Type} (D : ℝ) (y : ι → Plane) : Set Plane :=
  {z | ∀ i, D < dist (y i) z}

/-- The expected count under the independent uniform disk law. The measure of
`avoidance D y` is the uncovered fraction of the sampling disk. -/
theorem main : ∀ (N k : ℕ) (R D : ℝ), 0 < R → 0 ≤ D →
    (∫⁻ x, smallVertexCount D k x ∂Measure.pi (fun _ : Fin N => uniformDisk R)) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun S => S.card ≤ k),
        (S.card : ℝ≥0∞) *
          ∫⁻ y, Set.indicator {y : (↑S : Type) → Plane | (geometricGraph D y).Connected}
              (fun y => uniformDisk R (avoidance D y) ^ (N - S.card)) y
            ∂Measure.pi (fun _ : (↑S : Type) => uniformDisk R) := by
  sorry

end OMA.S_mo_88503
