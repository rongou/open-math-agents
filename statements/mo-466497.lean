import Mathlib

/-!
# Mutants or not?

Credit: @evnsnclr
-/

namespace OMA.S_mo_466497

abbrev Space := ℝ × ℂ

def point (x y z : ℝ) : Space := (x, ⟨y, z⟩)

def cylinder (halfLength radius : ℝ) : Set Space :=
  {p | |p.1| ≤ halfLength ∧ ‖p.2‖ ≤ radius}

def outerBall : Set Space := cylinder 8 5

def mutationBall : Set Space := cylinder 6 4

def fourEnds (halfLength : ℝ) : Set Space :=
  {point (-halfLength) 1 0, point (-halfLength) (-1) 0,
   point halfLength 1 0, point halfLength (-1) 0}

def sixBox : Set Space :=
  {p | |p.1| ≤ 1 ∧ |p.2.re| ≤ 3 / 2 ∧ |p.2.im| ≤ 1 / 2}

def sixEnds : Set Space := fourEnds 1 ∪ {point (-1) 0 0, point 1 0 0}

def IsSixTangle (T : Set Space) : Prop :=
  ∃ (n : ℕ) (arcs : Fin 3 × unitInterval → Space)
    (loops : Fin n × Metric.sphere (0 : ℂ) 1 → Space),
    Continuous arcs ∧ Continuous loops ∧ Function.Injective (Sum.elim arcs loops) ∧
    T = Set.range (Sum.elim arcs loops) ∧ T ⊆ sixBox ∧
    T ∩ frontier sixBox = sixEnds ∧
    {p | ∃ i : Fin 3, p = arcs (i, 0) ∨ p = arcs (i, 1)} = sixEnds ∧
    ∃ (k : ℕ) (u v : Fin k → Space), T = ⋃ i, segment ℝ (u i) (v i)

def polyline : List Space → Set Space
  | p :: q :: rest => segment ℝ p q ∪ polyline (q :: rest)
  | [p] => {p}
  | [] => ∅

def cappedCore (T : Set Space) : Set Space :=
  T ∪
    polyline [point (-1) 1 0, point (-4) 1 0, point (-4) 0 0,
      point (-3) 0 0, point (-2) (-1 / 2) (-1), point (-1) (-1) 0] ∪
    polyline [point (-6) (-1) 0, point (-3) (-1) 0, point (-2) (-1 / 2) 1,
      point (-1) 0 0] ∪
    polyline [point 1 1 0, point 2 (1 / 2) 1, point 3 0 0, point 4 0 0,
      point 5 1 0, point 6 1 0] ∪
    polyline [point 1 0 0, point 2 (1 / 2) (-1), point 3 1 0, point 4 1 0,
      point 4 3 0, point (-5) 3 0, point (-5) 1 0, point (-6) 1 0] ∪
    segment ℝ (point 1 (-1) 0) (point 6 (-1) 0)

def collar (a b : ℝ) (angle : ℝ → ℝ) : Set Space :=
  {p | p.1 ∈ Set.Icc a b ∧
    let z : ℂ := ⟨Real.cos (angle p.1), Real.sin (angle p.1)⟩
    p.2 = z ∨ p.2 = -z}

def upperTangle (T : Set Space) : Set Space :=
  cappedCore T ∪ collar (-8) (-6) (fun x => Real.pi * (|x + 7| - 1)) ∪
    collar 6 8 (fun _ => 0)

def lowerTangle (T : Set Space) : Set Space :=
  cappedCore T ∪ collar (-8) (-6) (fun x => Real.pi * (x + 8) / 2) ∪
    collar 6 8 (fun x => Real.pi * (8 - x) / 2)

def AmbientIsotopic (A B : Set Space) : Prop :=
  ∃ H : unitInterval → (Space ≃ₜ Space),
    Continuous (fun tp : unitInterval × Space => H tp.1 tp.2) ∧
    (∀ t p, p ∉ interior outerBall → H t p = p) ∧
    (∀ p, H 0 p = p) ∧ H 1 '' A = B

inductive Axis
  | longitudinal
  | vertical
  | depth

def halfTurn (axis : Axis) (p : Space) : Space :=
  match axis with
  | .longitudinal => (p.1, -p.2)
  | .vertical => (-p.1, ⟨p.2.re, -p.2.im⟩)
  | .depth => (-p.1, ⟨-p.2.re, p.2.im⟩)

def StraightAtEnds (A : Set Space) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ fourEnds 6,
    A ∩ Metric.ball p ε = {q | q.2 = p.2} ∩ Metric.ball p ε

def ConwayMutation (A B : Set Space) : Prop :=
  ∃ (h : Space ≃ₜ Space) (axis : Axis),
    h '' mutationBall ⊆ interior outerBall ∧
    A ∩ h '' (frontier mutationBall) = h '' fourEnds 6 ∧
    StraightAtEnds (h ⁻¹' A) ∧
    B = (A \ h '' mutationBall) ∪ h '' (halfTurn axis '' (h ⁻¹' A ∩ mutationBall))

def ConwayMutants (A B : Set Space) : Prop :=
  ∃ A' B' : Set Space, AmbientIsotopic A A' ∧ ConwayMutation A' B' ∧ AmbientIsotopic B' B

/--
Source: https://mathoverflow.net/questions/466497
Asker: Hauke Reddmann

For every six-ended tangle placed in the box marked 6, the two four-ended
tangles in the alternate drawing are Conway mutants.

The alternate version with ends at the same point uses ambient isotopy
relative to the boundary of the outer ball. The box marked 6, confirmed in
the comments to have six ends, ranges over unoriented tame tangles
represented by three polygonal arcs and any finitely many polygonal
circles. Cylinders serve as the outer and mutation balls. The shared cap
and four leads follow the alternate drawing, with positive depth towards
the viewer. The upper drawing has two opposite half-twists on the left.
The lower drawing has a half-twist at each end, with opposite signs in
left-to-right coordinates.

The request to prove that the tangles are always mutants is stated using
one Conway half-turn of an interior ball, with ambient isotopy before and
after. In the coordinates of the mutation ball, the four strands at the
boundary meet it in straight transverse segments.

Exact rational segment checks matched the six box ends, the four ends of
the capped core and its two projected crossings with the drawing.
Tracing all fifteen matchings of the six box ends gave identical
outer endpoint pairings for the two diagrams.

Not stated here: the preference for algebraic counterexamples, since the
question also asks whether the unrestricted pair is always mutant.
-/
theorem main : ∀ T : Set Space, IsSixTangle T → ConwayMutants (upperTangle T) (lowerTangle T) := by
  sorry

end OMA.S_mo_466497
