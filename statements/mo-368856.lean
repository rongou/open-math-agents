import Mathlib

/-!
# Does every plane quartic give rise to a cubic surface?

Source: https://mathoverflow.net/questions/368856
Asker: user39380
Credit: @evnsnclr

Every smooth plane quartic has a double cover which is the blow-up of a smooth cubic
surface at a point, with the covering map given by projection from that point.

The sentence beginning *When C is smooth* and the reply identifying the resulting
surface as a smooth cubic specify the smooth setting. The ground field is left
implicit. The comment invoking the 28 bitangents and the square-root cover
y² = s are read in the classical geometric setting of an algebraically closed
field of characteristic different from two. Making Y into a cubic is read as
the existence of a contraction, as in the reply at
https://mathoverflow.net/questions/368856#comment930888_368856.

Use coordinates in which the chosen point is [0:0:0:1] and the projection keeps
the first three coordinates, as in the opening projection construction. Write
the cubic as l W² + 2q W + g, with coefficients of degrees one, two and three.
Smoothness uses the projective hypersurface Jacobian criterion. The equality
s = q² - l g expresses that projection gives the very cover y² = s from the
question. On a base coordinate chart the blow-up has equation
l W² + 2q T W + g T² = 0 in fiber coordinates [T:W]. The square-root coordinate
is l W/T + q when T is nonzero and -q - g T/W when W is nonzero. Conversely,
the pairs [l:y-q] and [y+q:-g] recover the fiber coordinate wherever the
corresponding pair is nonzero. Smoothness of s excludes l = q = g = 0 on the
base, so at least one inverse pair is defined.

Not stated here: The parenthetical moduli dimension count is motivation for the
existence question.

Controls checked numerically with l = x₀, q = x₂² and g = x₀³ + x₁³.
Compared the cubic fiber equation, both square-root formulas on their domains,
and the inverse pairs at six fiber points, including an ordinary branch point,
two points above a base point with l = 0, and the hyperflex on l = 0.
-/

namespace OMA.S_mo_368856

open MvPolynomial

universe u

def SmoothHypersurface {K : Type u} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) : Prop :=
  ∀ a : Fin n → K, a ≠ 0 → eval a f = 0 → ∃ i, eval a (pderiv i f) ≠ 0

noncomputable def cubicEquation {K : Type u} [Field K]
    (l q g : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 4) K :=
  rename Fin.castSucc l * X 3 ^ 2 + 2 * rename Fin.castSucc q * X 3 +
    rename Fin.castSucc g

theorem main :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
      (s : MvPolynomial (Fin 3) K), s.IsHomogeneous 4 → SmoothHypersurface s →
      ∃ l q g : MvPolynomial (Fin 3) K,
        l.IsHomogeneous 1 ∧ q.IsHomogeneous 2 ∧ g.IsHomogeneous 3 ∧
        SmoothHypersurface (cubicEquation l q g) ∧ s = q ^ 2 - l * g := by
  sorry

end OMA.S_mo_368856
