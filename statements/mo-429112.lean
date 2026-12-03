import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The least-perimeter ellipse enclosing a triangle

Source: https://mathoverflow.net/questions/429112
Credit: @davidNbreslauer

A filled ellipse is described by its center, axis angle and two positive semiaxis
lengths. Its perimeter is the arc-length integral of its standard parametrization,
split into quarter turns. To test a proposed ellipse, one checks containment and
five scalar moment equations with three nonnegative contact weights. The two
center equations and all three independent entries of the symmetric second moment
are included. The characterization also applies to circles and counts different
axis parametrizations of the same geometric ellipse only once.
-/

namespace OMA.S_mo_429112

noncomputable section

abbrev Point := ℝ × ℝ
abbrev Triangle := Fin 3 → Point

def Noncollinear (v : Triangle) : Prop :=
  ((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) ≠
    ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)

structure Ellipse where
  center : Point
  angle : ℝ
  a : ℝ
  b : ℝ
  a_pos : 0 < a
  b_pos : 0 < b

/-- Coordinates in the principal-axis frame, with the ellipse scaled to the unit disk. -/
def coord (E : Ellipse) (p : Point) : Point :=
  let x := p.1 - E.center.1
  let y := p.2 - E.center.2
  ((Real.cos E.angle * x + Real.sin E.angle * y) / E.a,
   (-Real.sin E.angle * x + Real.cos E.angle * y) / E.b)

def radiusSq (z : Point) : ℝ := z.1 ^ 2 + z.2 ^ 2

def region (E : Ellipse) : Set Point := {p | radiusSq (coord E p) ≤ 1}

/-- A filled ellipse is convex, so testing the vertices tests the entire triangle. -/
def Encloses (v : Triangle) (E : Ellipse) : Prop := ∀ i, v i ∈ region E

def speed (a b t : ℝ) : ℝ := Real.sqrt ((a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2)

/-- The four quarter turns of the parametrization with axial coordinates
`(a sin t, -b cos t)` have speeds alternating between the two displayed terms. -/
def perimeter (a b : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..(Real.pi / 2), (speed a b t + speed b a t)

/-- First partial derivative of the perimeter with respect to the first semiaxis.
The derivative in the second semiaxis is obtained by swapping the two arguments. -/
def axisSlope (a b : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..(Real.pi / 2),
    (a * (Real.cos t) ^ 2 / speed a b t + a * (Real.sin t) ^ 2 / speed b a t)

def Least (v : Triangle) (E : Ellipse) : Prop :=
  Encloses v E ∧ ∀ F : Ellipse, Encloses v F → perimeter E.a E.b ≤ perimeter F.a F.b

/-- The contact equations involve only the three vertices and the candidate ellipse. -/
def Certificate (v : Triangle) (E : Ellipse) : Prop :=
  let y := fun i => coord E (v i)
  ∃ μ : Fin 3 → ℝ,
    (∀ i, 0 ≤ μ i) ∧
    (∀ i, μ i * (radiusSq (y i) - 1) = 0) ∧
    (∑ i, μ i * (y i).1) = 0 ∧
    (∑ i, μ i * (y i).2) = 0 ∧
    (∑ i, μ i * (y i).1 * (y i).2) = 0 ∧
    (∑ i, μ i * (y i).1 ^ 2) = E.a * axisSlope E.a E.b ∧
    (∑ i, μ i * (y i).2 ^ 2) = E.b * axisSlope E.b E.a

/-- A least-perimeter enclosure exists. Its filled region is unique, the
three vertices lie on its boundary, and its optimality is tested by the
finite contact equations together with the two explicit axis integrals. -/
theorem main : ∀ v : Triangle, Noncollinear v →
    (∃ E : Ellipse, Least v E ∧ ∀ F : Ellipse, Least v F → region F = region E) ∧
    (∀ E : Ellipse, Least v E ↔ Encloses v E ∧ Certificate v E) ∧
    (∀ E : Ellipse, Least v E → ∀ i, radiusSq (coord E (v i)) = 1) := by
  sorry

end

end OMA.S_mo_429112
