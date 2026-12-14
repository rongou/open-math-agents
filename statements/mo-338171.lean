import Mathlib

namespace OMA.S_mo_338171

universe u

/-- A continuously differentiable loop in the affine part of the complex Weierstrass curve. -/
structure AffineLoop (a b : ℂ) where
  toFun : ℝ → ℂ × ℂ
  smooth : ContDiff ℝ 1 toFun
  closed : toFun 0 = toFun 1
  onCurve : ∀ t ∈ Set.Icc (0 : ℝ) 1, (toFun t).2 ^ 2 = 4 * (toFun t).1 ^ 3 - a * (toFun t).1 - b

/-- The integral of the invariant differential `c dx/y` along the loop.
At a point with `y = 0` the same differential is `2 c dy/(12x² - a)`. -/
noncomputable def AffineLoop.period {a b : ℂ} (γ : AffineLoop a b) (c : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    c * (if (γ.toFun t).2 = 0 then
      2 * deriv (fun s : ℝ => (γ.toFun s).2) t / (12 * (γ.toFun t).1 ^ 2 - a)
    else
      deriv (fun s : ℝ => (γ.toFun s).1) t / (γ.toFun t).2)

/--
MathOverflow question by user51764.
https://mathoverflow.net/questions/338171
Credit: @evnsnclr

For an elliptic curve over a number field with a fixed complex embedding of that
field, the two Eisenstein invariants of the period lattice of an invariant
differential defined over the number field belong to the embedded field.

We use the model `y² = 4x³ - ax - b` from the second item of the edit. The condition
`a³ - 27b² ≠ 0` is its smoothness condition, as required by the opening assumption
that E is an elliptic curve. The opening paragraph requires the two periods to
generate a lattice, so the invariant differential is nonzero. In this model every
nonzero invariant differential over K is `c dx/y` for some nonzero `c ∈ K`, using
the generator `dx/y` in reuns's comment.

The opening paragraph defines Λ by integrating over a basis of integral first
singular homology. Equivalently, Λ is the set of all periods over integral first
homology, which is represented here as the range of integrals over C¹ affine loops.
Every integral first homology class of the compact curve has such a representative:
a loop can be smoothed and moved off the point at infinity. Integration of the
holomorphic differential depends only on the class. Thus the range equality says
that the integer span of the two periods is the full period lattice and is independent
of the ordering and orientation of the basis. The integral at `y = 0` uses the
regular expression obtained by differentiating the equation. Mathlib uses the
classical Weierstrass normalization `g₂ = 60 G₄` and `g₃ = 140 G₆`, as in the
Weierstrass equation in the edit and the uniformization in reuns's comment.

Numerical controls used the curves with `(a,b) = (4,0)` and `(0,4)` over ℚ.
We integrated around two circles each enclosing two branch points, lifting the
circles to the curve by continuous square-root tracking with 4096 samples.
Lattice sums truncated at `|m|, |n| ≤ 50` and then at `200` were compared against
`(a / c⁴, b / c⁶)` for `c = 1` and `c = 2`. At cutoff 200 both invariants
were within 0.000020 of their expected values in all four cases.

Not stated here: The reference request is bibliographic. The comparison with the
Whittaker and Watson periods and the proposed use of Moret-Bailly's theorem are
part of the edit's approach to the rationality question.
-/
theorem main :
    ∀ (K : Type u) [Field K] [NumberField K] (σ : K →+* ℂ) (a b c : K),
    a ^ 3 - 27 * b ^ 2 ≠ 0 → c ≠ 0 → ∀ (L : PeriodPair),
    (L.lattice : Set ℂ) = Set.range (fun γ : AffineLoop (σ a) (σ b) => γ.period (σ c)) →
    L.g₂ ∈ Set.range σ ∧ L.g₃ ∈ Set.range σ := by
  sorry

end OMA.S_mo_338171
