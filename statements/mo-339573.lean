import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Pseudodifferential operator associated to a self-adjoint extension of a symmetric operator on an incomplete manifold

Source: https://mathoverflow.net/questions/339573 (question Q3 and the comment on the question).

Question Q3 asks whether $A s = B s$, where $A = (\sqrt{E} + i)^{-1}$ with $E$ a positive
self-adjoint extension of $D^2$ and $B = (D + i)^{-1}$. As the comment observes, $D$ can have
eigenvalues of both signs while $\sqrt{E}$ is positive, so $A \ne B$ in general.

We formalize the finite-dimensional matrix version of Q3 as a false universal statement (to be
disproved): for every $n \ge 1$, every Hermitian $n \times n$ complex matrix $D$ with
$D^2 \ge I$, and every positive definite matrix $S$ with $S^2 = D^2$ (representing
$\sqrt{D^2}$), does $(S + i I)^{-1} = (D + i I)^{-1}$ hold?

Conventions: self-adjoint operators are represented by `Matrix.IsHermitian`, positive
square roots by `Matrix.PosDef` with `S * S = D * D`, and resolvents by matrix inverses
`(S + Complex.I • 1)⁻¹` and `(D + Complex.I • 1)⁻¹`.

Credit: @yhay81

Not stated here: the infinite-dimensional manifold and spinor-bundle setting of questions Q1,
Q2, and Q4 (smoothness and pseudodifferential properties of $A$ and $B$).
-/

namespace OMA.S_mo_339573

open scoped ComplexOrder

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (D S : Matrix (Fin n) (Fin n) ℂ),
      D.IsHermitian →
      S.PosDef →
      S * S = D * D →
      (S + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
        (D + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ := by
  sorry

end OMA.S_mo_339573
