import Mathlib

/-!
# Rational points on the cubic of MathOverflow 506265

Source: https://mathoverflow.net/questions/506265
Credit: Agbanwa Jamal for the curve and the substitution n = M x + r.

The question asks how to find an affine rational point and whether the
reported rank lower bound actually yields such a point. We give an invertible
change of variables to a small integral Mordell model. The last conjunct asks
for a rational point on the original cubic whose image has infinite order.
This establishes a positive algebraic rank without a parity assumption.
The question's numerical comparisons of search algorithms and its request
for general height heuristics are outside this arithmetic assertion.
-/

namespace OMA.S_mo_506265

def original (x y : ℚ) : Prop :=
  y^2 = 102516622445224071181618629075661543598435443927642055302797028500*x^3 +
    170288003150088713211165229564777675866712767658935950737783670400*x^2 +
    94287161519712324562577411784076704909304399983333523978591825920*x +
    17402026102819032989296434839371590967156048128533655419095307484

def toX (x : ℚ) := 171*(3782234599225650235415*x + 2094194294170672539119)+1083
def toY (y : ℚ) := 3249*y/2

def model : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, -320198697⟩

theorem main :
    (∀ x y : ℚ, original x y ↔ model.Equation (toX x) (toY y)) ∧
    Function.Bijective (fun p : ℚ × ℚ => (toX p.1, toY p.2)) ∧
    ∃ x y : ℚ, original x y ∧ ∃ h : model.Nonsingular (toX x) (toY y),
      addOrderOf (WeierstrassCurve.Affine.Point.some (toX x) (toY y) h) = 0 := by
  sorry

end OMA.S_mo_506265
