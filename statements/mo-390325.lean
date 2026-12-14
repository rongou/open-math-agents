import Mathlib
/-! # On a theorem of Eisenbud and Koh
https://mathoverflow.net/questions/390325

Counterexample to the proposed theorem including its multilinear separator assertion.
In the affine chart Z=1 of the projective plane take the disjoint union of the
jet (y-x²,x³) and the reduced point p=(1,0). The jet is a complete intersection
(eliminate y, then x³ is regular in Q[x]); the point is smooth. The jet algebra
is Q[t]/t³ with x=t,y=t². Thus the plane intersection has length 3+1.
For a line aZ+bX+cY, jetLen is its intersection length on the jet (the
truncated order of a+bt+ct²); the other summand is its intersection length
at p. These coordinates include the line at infinity. A split quadric containing
the colength-one subscheme consisting of the jet must restrict to zero modulo
t³ on the jet and be nonzero at p.
-/
namespace OMA.S_mo_390325
open Polynomial
structure Line where
  a : ℚ
  b : ℚ
  c : ℚ
def atP (l : Line) := l.a + l.b
noncomputable def onJet (l : Line) : ℚ[X] := C l.a + C l.b * X + C l.c * X^2
def jetLen (l : Line) : ℕ := if l.a ≠ 0 then 0 else if l.b ≠ 0 then 1 else if l.c ≠ 0 then 2 else 3

theorem main : (3 + 1 < 2*2+2) ∧
    (∀ l : Line, (l.a ≠ 0 ∨ l.b ≠ 0 ∨ l.c ≠ 0) → jetLen l + (if atP l = 0 then 1 else 0) < 2*1+2) ∧
    ¬ ∃ l m : Line, (X^3 : ℚ[X]) ∣ onJet l * onJet m ∧ atP l * atP m ≠ 0 := by sorry
end OMA.S_mo_390325
