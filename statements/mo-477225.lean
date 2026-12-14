import Mathlib

/-!
# Proper intersection on a projective bundle over the Hirzebruch surface

Source: https://mathoverflow.net/questions/477225

Use the convention that a projectivized vector bundle parametrizes lines.
The blowdown of the negative section of the Hirzebruch surface is the incidence
model with coordinates `([u:v], [z:x:y])` and equation `uy = vx`.
The negative section is over `[1:0:0]`, and the positive section is the
inverse image of the line `z = 0`. Consequently
`O(-2 C∞)` is the pullback of `O(-2)` from the plane.

The entire inverse image of the negative section lies over `z ≠ 0`.
There the two charts `u ≠ 0` and `v ≠ 0` have plane coordinates
`[1:t:ts]` and `[1:ts:t]` respectively, with the negative section
given by `t = 0` in both charts. The split projective bundle is trivial
there using the frame of `O(-2)` determined by `z²`. Write its fiber
coordinates as `[A:B]`. This frame is the same in both charts, so the
fiber coordinates agree on the overlap. The infinity section is `A = 0`.

The members of its linear system have equations `a A + Q(z,x,y) B = 0`
in these trivializations, where `Q` is a homogeneous quadratic and
`Q(z,x,y)` is evaluated at `z = 1`. Globally, these sections come from
the first projection of the split bundle and from quadratic forms pulled
back from the plane and paired with the second projection. They are linearly
independent: restriction to the zero section detects `a`, and restriction
to the infinity section detects the quadratic on the plane under the
surjective blowdown. The dimension seven of global sections in the question
therefore shows that these are all the members, with nonzero coefficient
vectors taken up to scale.

In each chart the relative homogeneous coordinate ring is `k[s,t][A,B]`,
graded by the degrees in `A,B`. Equality of the homogeneous ideals in the
theorem identifies the scheme-theoretic intersections on that chart.
The condition `a ≠ 0` is the nonempty standard affine open in the
projective space of sections. The corresponding divisors avoid the
zero section `B = 0` and are sections over the Hirzebruch surface.
On this open the intersection has equation
`[A:B] = [-Q(1,0,0)/a:1]` over the entire negative section. It is a
copy of that section, of codimension two in the threefold, so the
intersection is proper. The exceptional case with both coefficients
zero contains the entire inverse image of the negative section.
-/

namespace OMA.S_mo_477225

open MvPolynomial

/-- The coefficient order is `z², zx, zy, x², xy, y²`. -/
abbrev QuadraticCoefficients (k : Type*) := Fin 6 → k

abbrev ChartRing (k : Type*) [CommSemiring k] := MvPolynomial (Fin 4) k

/-- The base chart variables are `s = X 0` and `t = X 1`.
The degree-one fiber variables are `A = X 2` and `B = X 3`. -/
noncomputable def quadOnChart {k : Type*} [Field k] (q : QuadraticCoefficients k)
    (secondChart : Bool) : ChartRing k :=
  let s : ChartRing k := X 0
  let t : ChartRing k := X 1
  let x := if secondChart then t * s else t
  let y := if secondChart then t else t * s
  C (q 0) + C (q 1) * x + C (q 2) * y + C (q 3) * x ^ 2 +
    C (q 4) * x * y + C (q 5) * y ^ 2

/-- The two defining equations of the intersection on a base chart. -/
noncomputable def intersectionIdeal {k : Type*} [Field k] (a : k) (q : QuadraticCoefficients k)
    (secondChart : Bool) : Ideal (ChartRing k) :=
  Ideal.span {X 1, C a * X 2 + quadOnChart q secondChart * X 3}

/-- The exact scheme-theoretic intersection on both charts. If the member is
an infinity section, the first equality describes the same section over the
negative curve on both charts. When `a = 0`, the other two cases distinguish
the zero section over the negative curve from containment of the entire
inverse image of that curve. -/
theorem main :
    ∀ {k : Type*} [Field k],
    ∀ (a : k) (q : QuadraticCoefficients k) (secondChart : Bool),
      (a ≠ 0 →
        intersectionIdeal a q secondChart =
          Ideal.span {X 1, X 2 + C (q 0 / a) * X 3}) ∧
      (a = 0 → q 0 ≠ 0 →
        intersectionIdeal a q secondChart = Ideal.span {X 1, X 3}) ∧
      (a = 0 → q 0 = 0 →
        intersectionIdeal a q secondChart = Ideal.span {X 1}) := by
  sorry

end OMA.S_mo_477225
