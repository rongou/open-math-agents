import Mathlib

/-!
# An elliptic curve trivial over any extension unramified outside 7 and infinity?

Source: https://mathoverflow.net/questions/213033
Listed on the desk as https://lefttosolve.com/p/mo-213033

The question (MathOverflow, 2015, no answers or comments): is there an elliptic curve `E` over
`ℚ` such that `E(K)` is trivial for every finite extension `K/ℚ` whose discriminant is a power
of `7`? Here `E(K)` trivial means that the only `K`-rational point of `E` is the point at
infinity. The title of the question rephrases the condition on `K` as "unramified outside `7`
and infinity".

What is stated. `main` is the affirmative answer: there exists an elliptic curve `E / ℚ` such
that for every number field `K` with `|disc K| = 7 ^ n` for some `n : ℕ`, every point of
`E(K)` is the point at infinity. A proof answers the question yes; a proof of the negation
(every elliptic curve over `ℚ` has a nontrivial point over some number field whose
discriminant has absolute value a power of `7`) answers it no.

Why `|disc K|`. The discriminant of a number field has sign `(-1) ^ r₂`, so it is `± 7 ^ n`
rather than literally `7 ^ n` for fields with an odd number of complex places, such as
`ℚ(√-7)` with discriminant `-7`. The title ("unramified outside 7 and infinity") shows the
intended condition: by Dedekind's discriminant theorem a prime ramifies in `K` exactly when it
divides `disc K`, so `K` is unramified at every finite prime other than `7` exactly when
`|disc K|` is a power of `7`, while ramification at infinity (complex places, i.e. the sign)
is allowed. So the condition is `(NumberField.discr K).natAbs = 7 ^ n`. The exponent `n = 0`
is allowed: `K = ℚ` (discriminant `1`) is one of the fields, so in particular `E(ℚ)` must be
trivial.

Conventions.
- An elliptic curve over `ℚ` is a `WeierstrassCurve ℚ` with `IsElliptic` (nonzero
  discriminant); every elliptic curve over `ℚ` has such a Weierstrass model, and the property
  "`E(K)` is trivial" does not depend on the model chosen.
- A finite extension `K/ℚ` is a number field `K` (`[Field K] [NumberField K]`, with its unique
  `ℚ`-algebra structure). The fields are quantified over `Type`; every number field is
  isomorphic to one in `Type` (for instance a subfield of `ℂ`), and both the discriminant and
  the triviality of `E(K)` are invariant under isomorphism, so nothing is lost.
- `E(K)` is the group of nonsingular points of the base change `E ⁄ K` in affine coordinates,
  `(E.baseChange K).toAffine.Point`, whose zero `0` is the point at infinity.
-/

namespace OMA.S_mo_213033

/-- `K` is unramified outside `7` and infinity: the absolute value of the discriminant of the
number field `K` is a power of `7` (the exponent `0` allowed). -/
def AbsDiscrIsPowSeven (K : Type*) [Field K] [NumberField K] : Prop :=
  ∃ n : ℕ, (NumberField.discr K).natAbs = 7 ^ n

/-- `E(K)` is trivial: the only `K`-rational point of `E` (a nonsingular point of the base
change of `E` to `K`) is the point at infinity `0`. -/
def PointsTrivial (E : WeierstrassCurve ℚ) (K : Type*) [Field K] [Algebra ℚ K] : Prop :=
  ∀ P : (E.baseChange K).toAffine.Point, P = 0

/-- There is an elliptic curve `E / ℚ` with `E(K)` trivial for every number field `K` whose
discriminant has absolute value a power of `7`. -/
theorem main :
    ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧
      ∀ (K : Type) [Field K] [NumberField K], AbsDiscrIsPowSeven K → PointsTrivial E K := by
  sorry

end OMA.S_mo_213033
