import Mathlib

/-!
# The degree-8 polynomial equation of Cayley ovals and its superfluous components (Section 3)

Source: https://arxiv.org/abs/2505.21028 (Thierry Dana-Picard and Daniel Tsirkin, "Exploration
of offsets of Cayley ovals and their singularities"), Section 3 ("Cayley ovals").

A Cayley oval with foci F₁ = (-a, 0), F₂ = (a, 0) is the locus 1/MF₁ + 1/MF₂ = 2/b. The paper
says that squaring twice turns this into the degree-8 polynomial equation P(x, y) = 0 of its
display (2). It says that GeoGebra-Discovery's equations for a = 3, b = 2, 3, 4, 6 are special
cases of P. For b = a (e = 1) the curve looks like a lemniscate. The polynomial locus has
superfluous components (internal loops) whose points do not satisfy the bifocal definition.

Formalisation:
- every point of the oval (away from the foci, b ≠ 0) satisfies P(x, y) = 0. Along the way,
  P = (4UV - b²(U + V))² - 4b⁴UV with U = MF₁², V = MF₂²;
- the four GeoGebra-Discovery equations (a = 3, b = 2, 3, 4, 6) are exactly P/16;
- for b = a > 0 the origin lies on the oval (the double point of the lemniscate-like curve);
- a superfluous point: for a = 3, b = 2 the point (1 - √10, 0) satisfies P = 0 but is not on
  the oval.

Not formalised: the shape classification by e = b/a, irreducibility, offsets, envelopes and
singular points (studied experimentally in the paper).
-/

namespace OMA.S_arxiv_2505_21028

/-- The Cayley oval with foci `(±a, 0)` and harmonic-mean parameter `b`:
`1/MF₁ + 1/MF₂ = 2/b`. -/
def OnCayleyOval (a b x y : ℝ) : Prop :=
  1 / Real.sqrt ((x + a)^2 + y^2) + 1 / Real.sqrt ((x - a)^2 + y^2) = 2 / b

/-- The degree-8 polynomial `P(x, y)` of equation (2). -/
def P (a b x y : ℝ) : ℝ :=
  16*a^8 - 16*a^6*b^2 - 64*a^6*x^2 + 64*a^6*y^2 + 16*a^4*b^2*x^2 - 48*a^4*b^2*y^2 + 96*a^4*x^4
  - 64*a^4*x^2*y^2 + 96*a^4*y^4 + 16*a^2*b^4*x^2 + 16*a^2*b^2*x^4 - 32*a^2*b^2*x^2*y^2
  - 48*a^2*b^2*y^4 - 64*a^2*x^6 - 64*a^2*x^4*y^2 + 64*a^2*x^2*y^4 + 64*a^2*y^6 - 16*b^2*x^6
  - 48*b^2*x^4*y^2 - 48*b^2*x^2*y^4 - 16*b^2*y^6 + 16*x^8 + 64*x^6*y^2 + 96*x^4*y^4
  + 64*x^2*y^6 + 16*y^8

theorem main :
    (∀ a b x y : ℝ, b ≠ 0 → (x + a)^2 + y^2 ≠ 0 → (x - a)^2 + y^2 ≠ 0 →
      OnCayleyOval a b x y → P a b x y = 0) ∧
    (∀ x y : ℝ, P 3 2 x y = 16 * (x^8 + 4*x^6*y^2 - 40*x^6 + 6*x^4*y^4 - 48*x^4*y^2 + 522*x^4
      + 4*x^2*y^6 + 24*x^2*y^4 - 396*x^2*y^2 - 2448*x^2 + y^8 + 32*y^6 + 378*y^4 + 1944*y^2
      + 3645)) ∧
    (∀ x y : ℝ, P 3 3 x y = 16 * (x^8 + 4*x^6*y^2 - 45*x^6 + 6*x^4*y^4 - 63*x^4*y^2 + 567*x^4
      + 4*x^2*y^6 + 9*x^2*y^4 - 486*x^2*y^2 - 1458*x^2 + y^8 + 27*y^6 + 243*y^4 + 729*y^2)) ∧
    (∀ x y : ℝ, P 3 4 x y = 16 * (x^8 + 4*x^6*y^2 - 52*x^6 + 6*x^4*y^4 - 84*x^4*y^2 + 630*x^4
      + 4*x^2*y^6 - 12*x^2*y^4 - 612*x^2*y^2 + 684*x^2 + y^8 + 20*y^6 + 54*y^4 - 972*y^2
      - 5103)) ∧
    (∀ x y : ℝ, P 3 6 x y = 16 * (x^8 + 4*x^6*y^2 - 72*x^6 + 6*x^4*y^4 - 144*x^4*y^2 + 810*x^4
      + 4*x^2*y^6 - 72*x^2*y^4 - 972*x^2*y^2 + 11664*x^2 + y^8 - 486*y^4 - 5832*y^2
      - 19683)) ∧
    (∀ a : ℝ, 0 < a → OnCayleyOval a a 0 0) ∧
    (P 3 2 (1 - Real.sqrt 10) 0 = 0 ∧ ¬ OnCayleyOval 3 2 (1 - Real.sqrt 10) 0) := by
  sorry

end OMA.S_arxiv_2505_21028
