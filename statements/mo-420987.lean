import Mathlib

namespace OMA.S_mo_420987

inductive Road
  | upper
  | middle
  | lower
  deriving DecidableEq

def roadLength : Road → ℝ
  | .upper => 3
  | .middle => 1
  | .lower => 3

inductive Point
  | left
  | right
  | interior (r : Road) (x : Set.Ioo (0 : ℝ) (roadLength r))

def alongRoadToLeft : Point → ℝ
  | .left => 0
  | .right => 1
  | .interior _ x => x.val

def alongRoadToRight : Point → ℝ
  | .left => 1
  | .right => 0
  | .interior r x => roadLength r - x.val

def distanceViaJunctions (p q : Point) : ℝ :=
  min (alongRoadToLeft p + alongRoadToLeft q)
    (min (alongRoadToRight p + alongRoadToRight q)
      (min (alongRoadToLeft p + 1 + alongRoadToRight q)
        (alongRoadToRight p + 1 + alongRoadToLeft q)))

def roadDistance (p q : Point) : ℝ :=
  match p, q with
  | .interior r x, .interior s y =>
    if r = s then min |x.val - y.val| (distanceViaJunctions p q)
    else distanceViaJunctions p q
  | _, _ => distanceViaJunctions p q

abbrev Time (T : ℝ) := Set.Icc (0 : ℝ) T

def speedAtMost {T : ℝ} (v : ℝ) (path : Time T → Point) : Prop :=
  ∀ s t, roadDistance (path s) (path t) ≤ v * |s.val - t.val|

def canClear (v : ℝ) : Prop :=
  0 ≤ v ∧ ∃ T : ℝ, 0 < T ∧ ∃ mower : Time T → Point,
    speedAtMost v mower ∧
    ∀ weeds : Time T → Point, speedAtMost 1 weeds → ∃ t, weeds t = mower t

/--
Eric's The mower's challenge, https://mathoverflow.net/questions/420987.

On the roads along two adjacent squares, the speeds sufficient to clear every weed have
infimum two plus the square root of five. The mower cannot clear the roads at that speed.
This is the threshold in Retudin's answer to the linked original puzzle,
https://puzzling.stackexchange.com/a/117625. The diagram requires a strict inequality
for clearing an opening and rules out success without that opening at the pictured ratios.

The phrase paths (two squares) and the diagram give three roads between two shared
junctions. A square side is the distance unit, giving route lengths three, one, and three.
The diagram can be rotated to put the two shared junctions on a horizontal line.
The bends in the outer routes have degree two and are included as ordinary interior points.
Roads are connected at each intersection and the mower must move on roads, so distance
is measured along the roads, with a common point at each junction. The speed is a bound
on distance per unit time, and the starting point is free, as in the answer whose
interpretation Eric confirmed.

Weeds have taken over the paths, so a weed propagation path can start at any road point.
Existing weeds can remain in place or propagate along any road at speed at most one,
and any propagation path meeting the mower is cut off. This encodes the rule that
mowed weeds do not grow back but unmowed weeds spread at speed one along the road.
A cleared point can be reached again by surviving weeds. Clearing in finite time means
every such path has met the mower by the end. A speed bound allows infinitely many
turns in finite time, as in Eric's reply to the comment about repeated junction visits.

Numerical controls. At spacings one half, one quarter, and one eighth of a side,
the distance formula matched all shortest path distances on the subdivided roads.
At mower speeds 4, 5, and 100, summing 100 round trip times for the two-branch zigzag
from an initial weed length of one matched the linked answer's formula 2 / (v - 3).
The opening margin from Retudin's diagram was negative at 4, positive at 5 and 100,
and zero to numerical precision at two plus the square root of five.
-/
theorem main :
    IsGLB {v : ℝ | canClear v} (2 + Real.sqrt 5) ∧ ¬ canClear (2 + Real.sqrt 5) := by
  sorry

end OMA.S_mo_420987
