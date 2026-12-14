import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span

namespace OMA.S_mo_171596

/--
Even integral cohomology ring $H^{\mathrm{even}}(\mathbb{R}P^7; \mathbb{Z}) \cong \mathbb{Z}[X]/(2X, X^4)$.
-/
abbrev CohomRP7 : Type :=
  Polynomial ℤ ⧸ Ideal.span ({2 * Polynomial.X, Polynomial.X ^ 4} : Set (Polynomial ℤ))

/--
Complex $K$-theory ring $K^0(\mathbb{R}P^7) \cong \mathbb{Z}[Y]/(Y^2 + 2Y, Y^4)$, where
$Y = [E] - 1$ for the complexified tautological line bundle $E = \gamma_{\mathbb{R}} \otimes \mathbb{C}$.
-/
abbrev KTheoryRP7 : Type :=
  Polynomial ℤ ⧸ Ideal.span ({Polynomial.X ^ 2 + 2 * Polynomial.X, Polynomial.X ^ 4} : Set (Polynomial ℤ))

/--
In MathOverflow question 171596 ("Complex non stably trivial complex vector bundle with
vanishing Chern classes"), the asker seeks an example on an orientable manifold of a
non-stably-trivial complex vector bundle (a nonzero class in reduced complex $K$-theory
$\widetilde{K}^0$) whose positive Chern classes all vanish.

As established in the comments, on the closed orientable $7$-manifold $\mathbb{R}P^7$,
letting $E = \gamma_{\mathbb{R}} \otimes \mathbb{C}$ be the complexified tautological
line bundle with $c_1(E) = x \in H^2(\mathbb{R}P^7; \mathbb{Z})$ and $y = [E] - 1 \in
\widetilde{K}^0(\mathbb{R}P^7)$:
1. In $H^{\mathrm{even}}(\mathbb{R}P^7; \mathbb{Z}) \cong \mathbb{Z}[x]/(2x, x^4)$,
   $x \ne 0$, yet the total Chern class of $F = 4 E$ is $c(4 E) = (1 + x)^4 = 1$ (so all
   positive Chern classes of $4 E$ vanish).
2. In $K^0(\mathbb{R}P^7) \cong \mathbb{Z}[y]/(y^2 + 2y, y^4)$, we have $y^2 = -2y$,
   $y^4 = 0$, $8 y = 0$ (so $8 E$ is stably trivial), while $4 y \ne 0$ (so $[4 E] - 4 = 4 y$
   is a nonzero class in $\widetilde{K}^0(\mathbb{R}P^7) \cong \mathbb{Z}/8\mathbb{Z}$,
   meaning $4 E$ is not stably trivial).

Credit: @yhay81
-/
theorem main :
    let x : CohomRP7 := Ideal.Quotient.mk _ Polynomial.X
    let y : KTheoryRP7 := Ideal.Quotient.mk _ Polynomial.X
    x ≠ 0 ∧
    (1 + x) ^ 4 = 1 ∧
    y ^ 2 = -2 * y ∧
    y ^ 4 = 0 ∧
    8 * y = 0 ∧
    4 * y ≠ 0 := by
  sorry

end OMA.S_mo_171596
