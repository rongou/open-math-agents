import Mathlib

/-!
# A function whose derivatives belong to BMO on Euclidean space

MathOverflow question by Gio67.
https://mathoverflow.net/questions/459757

A locally integrable function on Euclidean space whose distributional coordinate
derivatives belong to BMO defines a tempered distribution.

The first paragraph gives the coordinate-derivative characterization of
membership in the order-one BMO potential space. We use that characterization
to express the premise for an ordinary locally integrable function, before
requiring any temperedness. The index range from 1 to n is represented by
`Fin n` in positive dimension. BMO uses the Lebesgue mean oscillation of scalar
functions on axis-parallel cubes. We take the scalar functions in the Fourier
formulation to be complex-valued, including real-valued functions by inclusion.
Open or closed cubes give the same averages.

The asker clarifies that the locally integrable function already defines a
distribution and asks why it is tempered. Here this means that its action on
smooth compactly supported tests extends to a tempered distribution. Compactly
supported Schwartz functions are exactly those tests. This formulation uses
representatives as distributions, including when an affine polynomial is
added, as allowed by the degree-at-most-one convention in the question.
https://mathoverflow.net/questions/459757#comment1192038_459757
https://mathoverflow.net/questions/459757#comment1192045_459757

Not stated here: the second-difference characterization in Theorem 3.3, which
is background, and the tentative pointwise interpretation of growth, since the
asker clarifies the conclusion using distributions.

Numerical controls in dimension one used midpoint quadrature. For `f = |x|`,
the oscillations of its weak derivative on `(-1,1)`, `(-1,3)`, and `(2,4)`
matched the exact values `1`, `3/4`, and `0`. For `f = |x|` and
`f = 3x - 2`, the two integrals in the weak derivative identity agreed to
within `1e-9` on a smooth compactly supported test.
-/

namespace OMA.S_mo_459757

open MeasureTheory
open scoped SchwartzMap

abbrev Space (n : ℕ) := Fin n → ℝ

def cube {n : ℕ} (center : Space n) (radius : ℝ) : Set (Space n) :=
  {x | ∀ i, |x i - center i| < radius}

def BMO {n : ℕ} (g : Space n → ℂ) : Prop :=
  LocallyIntegrable g volume ∧
    ∃ bound : ℝ, ∀ (center : Space n) (radius : ℝ), 0 < radius →
      let Q := cube center radius
      let mean := ⨍ x in Q, g x
      (⨍ x in Q, ‖g x - mean‖) ≤ bound

def IsWeakPartial {n : ℕ} (f g : Space n → ℂ) (i : Fin n) : Prop :=
  ∀ φ : 𝓢(Space n, ℂ), HasCompactSupport φ →
    (∫ x, f x * fderiv ℝ φ x (Pi.single i 1)) = -(∫ x, g x * φ x)

def DefinesTemperedDistribution {n : ℕ} (f : Space n → ℂ) : Prop :=
  ∃ T : 𝓢'(Space n, ℂ), ∀ φ : 𝓢(Space n, ℂ), HasCompactSupport φ →
    T φ = ∫ x, f x * φ x

theorem main :
    ∀ n : ℕ, 0 < n → ∀ f : Space n → ℂ, LocallyIntegrable f volume →
      (∀ i : Fin n, ∃ g : Space n → ℂ, BMO g ∧ IsWeakPartial f g i) →
      DefinesTemperedDistribution f := by
  sorry

end OMA.S_mo_459757
