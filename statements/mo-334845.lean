import Mathlib

/-!
# Visibility in a growing orchard

Source: https://mathoverflow.net/questions/334845 (Joseph O'Rourke, CC BY-SA 4.0)
Credit: @journeyseeker29-dotcom

A variant of Pólya's orchard problem. Trees are planted at random in the first quadrant, with
mean density `d` points per unit lattice square. All trees are disks of the same radius `r`; a
tree is visible if at least one point of its bounding circle has a clear line of sight to the
origin. `V(r)` is the number of visible trees. Question Q1 asks for the expected form of `V(r)`
as `r` grows from `0` ("Perhaps `V(r) ∼ 1/r²`?"), and the question's own update fits the data to
fedja's constant `V(r) = π / (4 d r²)`. Anders Kaseorg's answer derives the same value
heuristically (first-order approximations, "should be about"): a tree at distance `s` is visible
with probability about `(1 + rsd) e^{-2rsd}`, and `∫₀^∞ (π/2) s d (1 + rsd) e^{-2rsd} ds = π/(4r²d)`.
No proof is known (the question is unanswered). Related rigorous work on visibility in Boolean
models (Calka, Michel, Porret-Blanc, arXiv:0905.4874; arXiv:2304.10298) studies the probability
that directions are unobstructed, not the number of visible disks.

## The precise statement

Q1 made precise with the constant of the question: `r² · E[V(r)] → π / (4d)` as `r → 0⁺`.
Question Q2 (an optimal deterministic planting) is a separate question and is not stated here.

## Modelling choices (all from the question)

* Random planting: "distribute points uniform-randomly in that quadrant so that each `1 × 1`
  lattice square has a mean density of `d` points", i.e. a Poisson point process of intensity
  `d` on the quadrant (the model of Kaseorg's computation). It is built in the standard way: each
  unit square `[i, i+1] × [j, j+1]`, `i, j ∈ ℕ`, independently receives a `Poisson(d)` number of
  trees, placed at independent uniform positions in the square (`cellLaw`, `orchardLaw`; the
  boundaries of the squares have measure zero). Every factor of the infinite products is a
  probability measure (`Po(d)`, and Lebesgue measure on `[0,1]²`), so `Measure.infinitePi` is the
  genuine product measure, not its junk value `0`.
* Distances are Euclidean: points live in `EuclideanSpace ℝ (Fin 2)` (not `ℝ × ℝ`, whose Mathlib
  metric is the max metric).
* Visibility: tree `t` is visible when some point `p` of its circle (`dist p c_t = r`) is joined
  to the origin by a segment that enters no open disk of any tree, its own included; so a tree
  hidden behind another, or a point on the far side of its own trunk, does not count, and when a
  tree engulfs the origin no tree is visible (as in the question). Tangencies (`dist = r`) have
  probability zero and do not matter.
* `V(r)` counts visible trees (`Set.encard`, a value in `ℕ∞`), and `E[V(r)]` is its Lebesgue
  integral against the law of the orchard (the visibility events are Borel: for each tree they
  say that a countable intersection of closed subsets of the compact circle is nonempty).
-/

namespace OMA.S_mo_334845

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The randomness of one unit lattice square: a number of trees and a sequence of positions in
the unit square, of which the first `count` are used. -/
abbrev Cell := ℕ × (ℕ → unitInterval × unitInterval)

/-- Law of one cell: a `Poisson(d)` count, independent of i.i.d. uniform positions. -/
noncomputable def cellLaw (d : ℝ≥0) : Measure Cell :=
  (poissonMeasure d).prod
    (Measure.infinitePi fun _ : ℕ => (volume : Measure (unitInterval × unitInterval)))

/-- An orchard: one cell for each unit square `[i, i+1] × [j, j+1]` of the first quadrant. -/
abbrev Orchard := ℕ × ℕ → Cell

/-- The random orchard of mean density `d`: independent cells (a Poisson process of
intensity `d` on the quadrant). -/
noncomputable def orchardLaw (d : ℝ≥0) : Measure Orchard :=
  Measure.infinitePi fun _ : ℕ × ℕ => cellLaw d

/-- A potential tree: its square `(i, j)` and its number `k` in that square. -/
abbrev TreeIndex := ℕ × ℕ × ℕ

/-- `(i, j, k)` is a tree of the orchard when `k` is less than the count of square `(i, j)`. -/
def IsTree (ω : Orchard) (t : TreeIndex) : Prop :=
  t.2.2 < (ω (t.1, t.2.1)).1

/-- The centre of a tree: the corner `(i, j)` of its square plus its uniform offset. -/
def center (ω : Orchard) (t : TreeIndex) : Plane :=
  !₂[(t.1 : ℝ) + (((ω (t.1, t.2.1)).2 t.2.2).1 : ℝ),
     (t.2.1 : ℝ) + (((ω (t.1, t.2.1)).2 t.2.2).2 : ℝ)]

/-- Tree `t` is visible when its trees have radius `r`: some point `p` of its bounding circle
sees the origin along a segment that enters no open disk of radius `r` around any tree. -/
def Visible (ω : Orchard) (r : ℝ) (t : TreeIndex) : Prop :=
  IsTree ω t ∧ ∃ p : Plane, dist p (center ω t) = r ∧
    ∀ s, IsTree ω s → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω s)

/-- `V(r)`: the number of visible trees. -/
noncomputable def visibleCount (ω : Orchard) (r : ℝ) : ℕ∞ :=
  {t | Visible ω r t}.encard

/-- **Q1 with the conjectured constant**: in the random orchard of density `d`, the expected
number of visible trees satisfies `E[V(r)] ∼ π / (4 d r²)` as `r → 0⁺`. -/
theorem main :
    ∀ d : ℝ≥0, 0 < d →
      Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ 2) *
          ∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.pi / (4 * d)))) := by
  sorry

end OMA.S_mo_334845
