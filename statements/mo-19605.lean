import Mathlib

/-!
# Bounded doubling orbits of a non-torsion point on an elliptic curve

Source: https://mathoverflow.net/questions/19605 (question by defgh, 2010)

The question. Let `P = (x₁, y₁)` be a non-torsion point on an elliptic curve `y² = x³ + Ax + B`,
and let `(xₙ, yₙ) = P^{2ⁿ}`. The author notes that the `xₙ, yₙ` are rationals whose heights grow
rapidly, and asks: can `{xₙ}` and `{yₙ}` stay bounded? The title asks the same thing:
"Is it possible for the repeated doubling of a non torsion point of an elliptic curve stays
bounded in the affine plane?". The question is existential ("is it possible"), so `main` states
that there exist a curve and a point with the bounded-doubling property. This is an open question
as of the source; the statement is the question itself, not its answer.

What is stated and why.
* The curve is `y² = x³ + Ax + B` over `ℚ`, with `A, B ∈ ℚ`. The body says the points are rational
  (`xₙ, yₙ` are rationals), so the curve and `P` are taken over `ℚ`. The existential ranges over
  all such `A, B`. The curve is required to be an elliptic curve, i.e. nonsingular: `Δ ≠ 0`.
  Here `Δ = -16 (4A³ + 27B²)` for the Weierstrass model `⟨0, 0, 0, A, B⟩`.
* `P` is a point of `E(ℚ)` in Mathlib's affine-with-zero point type `W.toAffine.Point`, with the
  group law of the curve. "Non-torsion" is Mathlib's `¬ IsOfFinAddOrder P`, i.e. `m • P ≠ 0` for
  every `m ≥ 1`. Such a `P` is not the point at infinity, so it has affine coordinates `(x₁, y₁)`.
* `(xₙ, yₙ) = P^{2ⁿ}` is the additive `2ⁿ • P` in the group. Since `P` is non-torsion, every
  `2ⁿ • P` is an affine point. "Bounded in the affine plane" means there is a single bound
  `M` with `|xₙ| ≤ M` and `|yₙ| ≤ M` for all `n ≥ 0`. The statement quantifies over every
  affine point `(x, y)` that equals `2ⁿ • P`. Non-torsion makes that set exactly one point for
  each `n`, so the quantifier is not vacuous. The source's indexing is loose (`P = (x₁, y₁)` yet
  `(xₙ, yₙ) = P^{2ⁿ}`); whether the orbit starts at `P` or at `2P` changes finitely many terms,
  so boundedness is the same either way.
* The bound `M` is taken in `ℚ`. Boundedness of a real sequence of rationals is the same
  condition whether `M` is read in `ℚ` or in `ℝ`, since a real `M` can be replaced by a rational
  one above it.

Conventions and readings.
* Reading: the source sentence "`xₙ, yₙ` are rationals" fixes the field as `ℚ`, and a comment
  on the source ("P seems to be rational") reads it the same way. Over `ℝ` the question is
  different and easy: an answer on the source notes that real points with bounded doubling orbits
  exist (choose the elliptic logarithm with no long runs of equal binary digits). So the
  restriction to rational `A, B` and a rational point `P` is essential, not a simplification.
* The point at infinity `O` is excluded from the bounded-orbit condition: it is never hit by
  `2ⁿ • P` for non-torsion `P`.

Source-quote anchor: "Let P=(x_1,y_1) be a non torsion point on an elliptic curve y^2=x^3+Ax+B."
-/

namespace OMA.S_mo_19605

/-- The Weierstrass curve `y² = x³ + A x + B` over `ℚ`, in the model with `a₁ = a₂ = a₃ = 0`. -/
def ecurve (A B : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

/-- The repeated-doubling orbit `(xₙ, yₙ) = P^{2ⁿ} = 2ⁿ • P` stays bounded in the affine plane:
there is one bound `M` with `|xₙ| ≤ M` and `|yₙ| ≤ M` for every `n`. The affine point `2ⁿ • P`
is written `Point.some x y h`, and the condition is required for every such representation. -/
def DoublingBounded {W : WeierstrassCurve ℚ} (P : W.toAffine.Point) : Prop :=
  ∃ M : ℚ, ∀ n : ℕ, ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y),
    (2 ^ n : ℕ) • P = WeierstrassCurve.Affine.Point.some x y h → |x| ≤ M ∧ |y| ≤ M

/-- Is it possible for the repeated doubling of a non-torsion point of an elliptic curve over `ℚ`
to stay bounded in the affine plane? There exist rational `A, B` with `y² = x³ + Ax + B`
nonsingular, and a non-torsion rational point `P` on it, whose doublings `2ⁿ • P` stay bounded. -/
theorem main : ∃ A B : ℚ, (ecurve A B).Δ ≠ 0 ∧
    ∃ P : (ecurve A B).toAffine.Point, ¬ IsOfFinAddOrder P ∧ DoublingBounded P := by
  sorry

end OMA.S_mo_19605
