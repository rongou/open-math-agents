import Mathlib

/-!
# Ternary addition on the Poncelet incidence curve
Source: https://mathoverflow.net/questions/355513

For a general pair of complex conics the flag incidence curve is smooth of
bidegree (2,2) in the two conic parameters. Sending one ramification flag to
(infinity,infinity) gives the equation L(s)t² + N(s)t + M(s) = 0 below.
Every pair of parameters, including both projective infinities, is represented.
The proposed construction uses the explicit rational coordinate maps and the
chord-and-tangent group law on their Weierstrass cubic.
-/

namespace OMA.S_mo_355513
noncomputable section

structure Coeff where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ
  f : ℂ
  g : ℂ

namespace Coeff
def L (q : Coeff) (s : ℂ) := q.a*s+q.b
def N (q : Coeff) (s : ℂ) := q.c*s+q.d
def M (q : Coeff) (s : ℂ) := q.e*s^2+q.f*s+q.g
def h (q : Coeff) := -4*q.a*q.e
def I (q : Coeff) := q.c^2-4*(q.a*q.f+q.b*q.e)
def J (q : Coeff) := 2*q.c*q.d-4*(q.a*q.g+q.b*q.f)
def K (q : Coeff) := q.d^2-4*q.b*q.g
def cubic (q : Coeff) : WeierstrassCurve ℂ :=
  ⟨0, q.I, 0, q.h*q.J, q.h^2*q.K⟩
abbrev FlagCoord := Option ℂ × Option ℂ
def incident (q : Coeff) : FlagCoord → Prop
  | (none, t) => t = none
  | (some s, none) => q.L s = 0
  | (some s, some t) => q.L s*t^2 + q.N s*t + q.M s = 0
def encode (q : Coeff) : FlagCoord → Option (ℂ × ℂ)
  | (none, _) => none
  | (some s, none) => some (q.h*s, -(q.h*q.N s))
  | (some s, some t) => some (q.h*s, q.h*(2*q.L s*t+q.N s))
def coords (q : Coeff) : q.cubic.toAffine.Point → Option (ℂ × ℂ)
  | .zero => none
  | .some x y _ => some (x,y)
def decode (q : Coeff) : q.cubic.toAffine.Point → FlagCoord
  | .zero => (none, none)
  | .some x y _ =>
    let s := x/q.h
    let v := y/q.h
    (some s, if q.L s ≠ 0 then some ((v-q.N s)/(2*q.L s))
        else if v = -q.N s then none else some (-(q.M s)/q.N s))
end Coeff

/-- On a Weierstrass cubic the third point of the chord (or tangent) is the
negative of the sum. This includes the projective cases involving infinity. -/
def third (q : Coeff) (p r : q.cubic.toAffine.Point) : q.cubic.toAffine.Point :=
  -(p+r)

/-- The explicit coordinate maps identify the whole incidence curve with the
nonsingular Weierstrass cubic. Two successive third intersections, first at
the outer two arguments and then at the middle one, return the unique flag
representing the natural ternary sum. -/
theorem main : ∀ (q : Coeff) [q.cubic.IsElliptic], q.a ≠ 0 → q.e ≠ 0 →
    (∀ s, q.L s = 0 → q.N s = 0 → q.M s ≠ 0) →
    ∃ E : {z : Coeff.FlagCoord // q.incident z} ≃ q.cubic.toAffine.Point,
      (∀ z, q.coords (E z) = q.encode z.1) ∧
      (∀ P, (E.symm P).1 = q.decode P) ∧
      ∀ z₁ z₂ z₃,
        let P := E z₁ - E z₂ + E z₃
        let out := q.decode (third q (third q (E z₁) (E z₃)) (E z₂))
        q.incident out ∧ q.encode out = q.coords P ∧
          ∀ z, q.incident z → q.encode z = q.coords P → z = out := by
  sorry

end
end OMA.S_mo_355513
