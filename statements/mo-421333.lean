import Mathlib

/-!
# On rigid packings of the plane with a constraint

Source: https://mathoverflow.net/questions/421333
Credit: @gabrielmontufar

This states the question of approaching density one for every unit-area triangle.
A copy is the image of a closed triangle under a Euclidean isometry. Rigidity
means local translational rigidity of each individual copy with the other copies
fixed. Density is the upper asymptotic fraction of area covered in disks
centered at the origin.
-/

namespace OMA.S_mo_421333

open Set
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsUnitAreaTriangle (T : Set Plane) : Prop :=
  (∃ vertices : Fin 3 → Plane, T = convexHull ℝ (range vertices)) ∧
    MeasureTheory.volume T = 1

structure IsConstrainedRigidPacking (T : Set Plane) (P : Set (Set Plane)) : Prop where
  congruent : ∀ A ∈ P, ∃ e : Plane ≃ᵢ Plane, e '' T = A
  disjointInteriors : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint (interior A) (interior B)
  pointContacts : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).Subsingleton
  rigid : ∀ A ∈ P, ∃ δ : ℝ, 0 < δ ∧ ∀ v : Plane, v ≠ 0 → ‖v‖ < δ →
    ∃ B ∈ P, B ≠ A ∧ ¬Disjoint (interior ((fun x => x + v) '' A)) (interior B)

/-- Upper asymptotic area fraction of the union of the tiles. -/
noncomputable def upperDensity (P : Set (Set Plane)) : ℝ≥0∞ :=
  Filter.limsup
    (fun r : ℝ =>
      MeasureTheory.volume ((⋃₀ P) ∩ Metric.ball (0 : Plane) r) /
        MeasureTheory.volume (Metric.ball (0 : Plane) r))
    Filter.atTop

theorem main : ∀ T : Set Plane, IsUnitAreaTriangle T → ∀ ρ : ℝ≥0∞, ρ < 1 →
    ∃ P : Set (Set Plane), IsConstrainedRigidPacking T P ∧ ρ < upperDensity P := by
  sorry

end OMA.S_mo_421333
