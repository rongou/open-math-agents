import Mathlib

/-!
# Fubini and Newton–Leibniz for the pointwise Laplace counterexample

Sources: https://mathoverflow.net/questions/509162 and
https://mathoverflow.net/a/127764.

In dimension three Lowther's example is the function `f = xyz / r^7`, with
zero value at the origin. Pairing it with the harmonic polynomial `P = xyz`
gives the Green current `P ∇f - f ∇P`. After dividing the current by `-7`,
its components are `x P²/r^9`, `y P²/r^9`, and `z P²/r^9`.

The pointwise divergence of this current vanishes everywhere. On the cube,
each coordinate derivative admits an ordinary iterated integral starting in
the direction of differentiation. Newton–Leibniz gives a strictly positive
value in each direction. A linear extension whose domain contains these
three derivatives therefore cannot obey Fubini for all three orders.

Each derivative is homogeneous of degree `-3` away from the origin. Its
angular factor has both signs, so its positive and negative parts each have
a divergent radial integral near zero. Ordinary Fubini on integrable
functions is consistent with the example.

The pointwise equality for `f` concerns coordinate derivatives. On each
positive cube `[t, 2t]³`, the absolute integral has a lower bound of order
`1/t`. Every neighborhood of zero therefore has divergent absolute
integral. Smooth compactly supported tests exhibit failure of both the
regular distribution pairing and the ordinary weak Laplace pairing.
A distributional extension across the singularity would require a
different pairing. For a distributional approach to extending integration,
see Talvila, *The
distributional Denjoy integral*, Theorem 4 and Section 12
(https://arxiv.org/abs/math/0606537).
-/

namespace OMA.S_mo_509162

open MeasureTheory
open scoped ContDiff Interval

abbrev Point := ℝ × ℝ × ℝ

def turn (p : Point) : Point := (p.2.1, p.2.2, p.1)

def sqRadius (p : Point) : ℝ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

def poly (p : Point) : ℝ := p.1 * p.2.1 * p.2.2

noncomputable def f (p : Point) : ℝ :=
  poly p * sqRadius p ^ (-(7 : ℝ) / 2)

noncomputable def dx (u : Point → ℝ) (p : Point) : ℝ :=
  deriv (fun t => u (t, p.2.1, p.2.2)) p.1

noncomputable def dy (u : Point → ℝ) (p : Point) : ℝ :=
  deriv (fun t => u (p.1, t, p.2.2)) p.2.1

noncomputable def dz (u : Point → ℝ) (p : Point) : ℝ :=
  deriv (fun t => u (p.1, p.2.1, t)) p.2.2

noncomputable def pointwiseLaplacian (u : Point → ℝ) (p : Point) : ℝ :=
  dx (dx u) p + dy (dy u) p + dz (dz u) p

/-- A smooth test function whose closed support lies in the given open set. -/
def TestFunctionIn (s : Set Point) (φ : Point → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ s

/-- All three classical coordinate derivatives exist at the given point. -/
def CoordinateDifferentiableAt (u : Point → ℝ) (p : Point) : Prop :=
  DifferentiableAt ℝ (fun t => u (t, p.2.1, p.2.2)) p.1 ∧
  DifferentiableAt ℝ (fun t => u (p.1, t, p.2.2)) p.2.1 ∧
  DifferentiableAt ℝ (fun t => u (p.1, p.2.1, t)) p.2.2

noncomputable def currentX (p : Point) : ℝ :=
  p.1 * poly p ^ 2 * sqRadius p ^ (-(9 : ℝ) / 2)

noncomputable def currentY (p : Point) : ℝ := currentX (turn p)
noncomputable def currentZ (p : Point) : ℝ := currentX (turn (turn p))

noncomputable def flux (a b : ℝ) : ℝ :=
  currentX (1, a, b) - currentX (-1, a, b)

noncomputable def iteratedX (u : Point → ℝ) : ℝ :=
  ∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, u (t, a, b)

noncomputable def iteratedY (u : Point → ℝ) : ℝ :=
  ∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, u (b, t, a)

noncomputable def iteratedZ (u : Point → ℝ) : ℝ :=
  ∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, u (a, b, t)

/-- All the integrations in the indicated order exist as Lebesgue integrals. -/
def Iterable (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ a b, IntervalIntegrable (fun t => u t a b) volume (-1) 1) ∧
  (∀ b, IntervalIntegrable (fun a => ∫ t in (-1 : ℝ)..1, u t a b) volume (-1) 1) ∧
  IntervalIntegrable (fun b => ∫ a in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, u t a b)
    volume (-1) 1

/-- A Fubini rule for a linear integral on the cube, in the three cyclic orders.
The rule only prescribes a value when all the successive one-variable
Lebesgue integrals exist. -/
def CyclicFubini (D : Submodule ℝ (Point → ℝ)) (J : D →ₗ[ℝ] ℝ) : Prop :=
  (∀ u : D, Iterable (fun t a b => u.val (t, a, b)) → J u = iteratedX u.val) ∧
  (∀ u : D, Iterable (fun t a b => u.val (b, t, a)) → J u = iteratedY u.val) ∧
  (∀ u : D, Iterable (fun t a b => u.val (a, b, t)) → J u = iteratedZ u.val)

/-- The pointwise Laplace example fails the regular distribution and weak
Laplace pairings in every ball about zero. Its pointwise Green identity
obstructs a linear extension of integration with all three Fubini orders,
even though the fibers satisfy the ordinary Newton–Leibniz hypotheses. -/
theorem main :
    (∀ p, CoordinateDifferentiableAt f p ∧ CoordinateDifferentiableAt (dx f) p ∧
      CoordinateDifferentiableAt (dy f) p ∧ CoordinateDifferentiableAt (dz f) p ∧
      pointwiseLaplacian f p = 0) ∧
    ¬ ContinuousAt f (0, 0, 0) ∧
    (∀ r : ℝ, 0 < r →
      let U := Metric.ball (0 : Point) r
      ¬ IntegrableOn f U ∧
      (∃ φ, TestFunctionIn U φ ∧ ¬ IntegrableOn (fun p => f p * φ p) U) ∧
      (∃ ψ, TestFunctionIn U ψ ∧
        ¬ IntegrableOn (fun p => f p * pointwiseLaplacian ψ p) U)) ∧
    (∀ p, -7 * currentX p = poly p * dx f p - f p * dx poly p ∧
      -7 * currentY p = poly p * dy f p - f p * dy poly p ∧
      -7 * currentZ p = poly p * dz f p - f p * dz poly p) ∧
    (∀ p, dx currentX p + dy currentY p + dz currentZ p = 0) ∧
    (∀ a b, ContDiff ℝ 1 (fun t => currentX (t, a, b)) ∧
      (∫ t in (-1 : ℝ)..1, dx currentX (t, a, b)) = flux a b ∧
      (∫ t in (-1 : ℝ)..1, dy currentY (b, t, a)) = flux a b ∧
      (∫ t in (-1 : ℝ)..1, dz currentZ (a, b, t)) = flux a b) ∧
    (∀ (D : Submodule ℝ (Point → ℝ)) (J : D →ₗ[ℝ] ℝ),
      dx currentX ∈ D → dy currentY ∈ D → dz currentZ ∈ D → ¬ CyclicFubini D J) := by
  sorry

end OMA.S_mo_509162
