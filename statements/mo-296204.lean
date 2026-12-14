import Mathlib

/-!
# Tileability and computability

Source: https://mathoverflow.net/questions/296204
Credit: @Eloitor

We identify the plane with ℂ. The input is an ordered tuple, closing the last
edge at (x₁, y₁) (reading (x₁, x₁) in the post as a typo). The author clarifies
that copies may be translated and rotated, with no reflections, in
https://mathoverflow.net/questions/296204#comment736476_296204.

The post permits crossings without specifying a fill rule. We use the
even–odd rule and take the closure of the filled faces to include their edges.
See https://reference.wolfram.com/language/ref/CrossingPolygon.html.
-/

namespace OMA.S_mo_296204

/-- The horizontal ray to the right of z crosses edge i. Including the lower
endpoint and excluding the upper handles rays through vertices. -/
def Crosses {n : ℕ} (p : Polygon ℂ n) (z : ℂ) (i : Fin n) : Prop :=
  let a := (p i).im
  let b := (p (finRotate n i)).im
  min a b ≤ z.im ∧ z.im < max a b ∧
    ∃ w ∈ p.edgeSet ℝ i, w.im = z.im ∧ z.re < w.re

/-- Count edges with multiplicity, even when two edges meet the ray at the same point. -/
def region {n : ℕ} (p : Polygon ℂ n) : Set ℂ :=
  closure {z | z ∉ p.boundary ℝ ∧ Odd {i : Fin n | Crosses p z i}.ncard}

/-- A unit complex multiplier rotates the tile before translation. -/
def place (P : Set ℂ) (g : Circle × ℂ) : Set ℂ :=
  (fun z => (g.1 : ℂ) * z + g.2) '' P

def TilesPlane (P : Set ℂ) : Prop :=
  ∃ G : Set (Circle × ℂ), (⋃ g ∈ G, place P g) = Set.univ ∧
    G.PairwiseDisjoint (fun g => interior (place P g))

/-- Membership in the source's T(n), using the cyclic order of the input. -/
def Tileable {n : ℕ} (v : Fin n → ℕ × ℕ) : Prop :=
  let p : Polygon ℂ n := ⟨fun i => (v i).1 + (v i).2 * Complex.I⟩
  ¬ Collinear ℝ (Set.range p.vertices) ∧ TilesPlane (region p)

/-- The affirmative conjecture asks for computability separately for each n > 2. -/
theorem main : ∀ n : ℕ, 2 < n → ComputablePred (Tileable (n := n)) := by
  sorry

end OMA.S_mo_296204

