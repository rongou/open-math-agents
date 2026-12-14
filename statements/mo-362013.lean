import Mathlib

/-!
# Aperiodic densest packings of disks

James Propp asks whether a finite set of disk radii admits an aperiodic packing of
maximum density and whether every periodic packing with those radii has smaller
density. He clarifies that he intends aperiodicity in the sense of a Penrose tiling.
<https://mathoverflow.net/questions/362013>

We use topological aperiodicity in the sense of Baake and Grimm, Definition 1.
The translation hull uses their local rubber topology, with the radius as the mark
of each center. Aperiodicity requires the period group of every hull element to
be trivial. For the comparison with periodic packings we use two linearly independent
periods, following the distinction between periodic and directionally periodic
structures in the question. <https://arxiv.org/abs/1210.0157>

Density is the upper limit of the covered area fraction in centered squares,
as in Section 3 of Fernique. <https://arxiv.org/abs/2305.12919>
-/

namespace OMA.S_mo_362013

open Filter MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A disk is recorded by its center and its radius. -/
abbrev Configuration := Set (Plane × ℝ)

/-- Disks may use any of the allowed radii, and may touch along their boundaries. -/
def IsPacking (radii : Finset ℝ) (P : Configuration) : Prop :=
  (∀ d ∈ P, d.2 ∈ radii) ∧
    P.Pairwise (fun d e => Disjoint (Metric.ball d.1 d.2) (Metric.ball e.1 e.2))

def translate (t : Plane) (P : Configuration) : Configuration :=
  (fun d : Plane × ℝ => (t + d.1, d.2)) '' P

def DoublyPeriodic (P : Configuration) : Prop :=
  ∃ u v : Plane, LinearIndependent ℝ ![u, v] ∧ translate u P = P ∧ translate v P = P

/-- Every center of the first configuration in the window has a nearby center
of the same radius in the second configuration. -/
def MatchesIn (P Q : Configuration) (R ε : ℝ) : Prop :=
  ∀ d ∈ P, ‖d.1‖ ≤ R → ∃ e ∈ Q, d.2 = e.2 ∧ dist d.1 e.1 < ε

/-- In each bounded window a single translate of the entire packing approximates
the other configuration, with matching in both directions. -/
def InTranslationHull (P Q : Configuration) : Prop :=
  ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t : Plane,
    MatchesIn (translate t P) Q R ε ∧ MatchesIn Q (translate t P) R ε

def TopologicallyAperiodic (P : Configuration) : Prop :=
  ∀ Q, InTranslationHull P Q → ∀ t : Plane, translate t Q = Q → t = 0

/-- The fraction uses the Euclidean area inside the square of side length `2 * r`. -/
noncomputable def upperDensity (P : Configuration) : ℝ :=
  let covered : Set Plane := {x | ∃ d ∈ P, x ∈ Metric.closedBall d.1 d.2}
  let square (r : ℝ) : Set Plane := {x | ∀ i : Fin 2, |x i| ≤ r}
  limsup (fun r : ℝ => (volume (square r ∩ covered)).toReal / (2 * r) ^ 2) atTop

theorem main :
    ∃ radii : Finset ℝ, radii.Nonempty ∧ (∀ r ∈ radii, 0 < r) ∧
      ∃ P : Configuration, IsPacking radii P ∧ TopologicallyAperiodic P ∧
        (∀ Q, IsPacking radii Q → upperDensity Q ≤ upperDensity P) ∧
        (∀ Q, IsPacking radii Q → DoublyPeriodic Q → upperDensity Q < upperDensity P) := by
  sorry

end OMA.S_mo_362013
