import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compass and straightedge addition for Sharygin triangles and a four-bar interpretation
Source: https://mathoverflow.net/questions/264273
Credit: @LDJAI

Use the signed, labeled, projective side convention from the source and its author's
triangle implementation (ocfnash/sharygin_isosceles). The distinguished flex is [1:-1:0].
Specify all group cases, including infinity. The explicit formulas use field operations
on the given coordinates. Circle intersection draws the representative whenever it
is an ordinary triangle. For the second question we exhibit a labeled four-bar
mechanism modulo rigid motions including reflection. Crossings are allowed. In the
normalized frame the hinges are (0,0) and (d,0), and the first elbow is above the axis.
The bounded connected component of the affine Weierstrass model is the nonidentity
component of the real projective cubic. Specifying the coordinate map prevents a
mere equicardinality assertion.
-/
noncomputable section
namespace OMA.S_mo_264273

def cubic (a b c : ℝ) : ℝ :=
  a^3 + a^2*b + a*b^2 + b^3 + (a^2+a*b+b^2)*c - (a+b)*c^2 - c^3

def model : WeierstrassCurve.Affine ℝ := ⟨0,29,0,240,576⟩

def z (a b c : ℝ) : ℝ := c + 2*(a+b)

def wx (a b c : ℝ) : ℝ := -12*(a+b)/z a b c

def wy (a b c : ℝ) : ℝ := 12*(a-b)/z a b c

def decode (x y : ℝ) : ℝ × ℝ × ℝ := (y-x,-x-y,24+4*x)

def coordinates : model.Point → Option (ℝ × ℝ)
  | .zero => none
  | .some x y _ => some (x,y)

def chord (x y X Y : ℝ) : Option (ℝ × ℝ) :=
  if x = X ∧ y = -Y then none else
    let m := if x = X then (3*x^2+58*x+240)/(2*y) else (y-Y)/(x-X)
    let r := m^2-29-x-X
    some (r, m*(x-r)-y)

def constructSum : Option (ℝ × ℝ) → Option (ℝ × ℝ) → Option (ℝ × ℝ)
  | none,Q => Q
  | P,none => P
  | some (x,y),some (X,Y) => chord x y X Y

def lo : ℝ := (7-Real.sqrt 17)/4

def hi : ℝ := 3/2

def outer : ℝ := (7+Real.sqrt 17)/4

def barA : ℝ := Real.sqrt outer / 2

def barC : ℝ := (Real.sqrt hi + Real.sqrt lo)/2

def barD : ℝ := (Real.sqrt hi - Real.sqrt lo)/2

def distSq (x y : ℝ) : ℝ := x^2+y^2

def leftRoot : ℝ := (-21-3*Real.sqrt 17)/2

def polynomial (x : ℝ) : ℝ := x^3 + 29*x^2 + 240*x + 576

def realCurve : Set (ℝ × ℝ) := {w | w.2^2 = polynomial w.1}

structure Placement where
  d : ℝ
  ex : ℝ
  ey : ℝ
  fx : ℝ
  fy : ℝ
  diagPos : 0 < d
  elbowPos : 0 < ey
  ae : distSq ex ey = barA^2
  be : distSq (ex-d) ey = barA^2
  af : distSq fx fy = barC^2
  bf : distSq (fx-d) fy = barD^2

def apexX (a b : ℝ) : ℝ := (b^2-a^2+1)/2

def apexY (a b : ℝ) : ℝ := Real.sqrt (b^2-(apexX a b)^2)

theorem main :
  (∀ a b c : ℝ, z a b c ≠ 0 →
    (model.Nonsingular (wx a b c) (wy a b c) ↔ cubic a b c = 0)) ∧
  (∀ a b c : ℝ, cubic a b c = 0 → z a b c = 0 → b = -a ∧ c = 0) ∧
  (∀ x y : ℝ, z (y-x) (-x-y) (24+4*x) = 24 ∧
    wx (y-x) (-x-y) (24+4*x) = x ∧ wy (y-x) (-x-y) (24+4*x) = y) ∧
  (∀ a b c : ℝ, z a b c ≠ 0 → decode (wx a b c) (wy a b c) =
    (24*a/z a b c,24*b/z a b c,24*c/z a b c)) ∧
  (∀ P Q : model.Point,
    constructSum (coordinates P) (coordinates Q) = coordinates (P + Q)) ∧
  (∀ a b : ℝ, (∃ x y : ℝ, distSq x y = b^2 ∧ distSq (x-1) y = a^2) →
    distSq (apexX a b) (apexY a b) = b^2 ∧
    distSq (apexX a b-1) (apexY a b) = a^2) ∧
  (∃ F : Placement ≃ connectedComponentIn realCurve (leftRoot,0), ∀ s : Placement,
    (F s).val = (-12/s.d^2,24*(2*s.d*s.ey)*(2*s.d*s.fy)/(s.d^2)^2)) := by
  sorry

end OMA.S_mo_264273
