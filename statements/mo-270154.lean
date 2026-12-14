import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Bounded self-adjoint perturbation of a p-summable spectral triple

Source: https://mathoverflow.net/questions/270154 (question body: perturbing a Dirac operator
`D` by a bounded self-adjoint operator `S` preserves the basic algebraic and bounded-commutator
conditions of a spectral triple along the linear path `D + t • S`).
Credit: @yhay81

For a complex inner product space `H` and bounded linear operators `D, S, a : H →L[ℂ] H` (with
operator product `D * a = D.comp a`), we state that:
1. `‖(D + S) * a - a * (D + S)‖ ≤ ‖D * a - a * D‖ + 2 * ‖S‖ * ‖a‖` (so if `‖D * a - a * D‖ ≤ C`,
   then `‖(D + S) * a - a * (D + S)‖ ≤ C + 2 * ‖S‖ * ‖a‖`).
2. If `D` and `S` are symmetric (`∀ x y, inner ℂ (D x) y = inner ℂ x (D y)` and similarly for `S`),
   then `D + (t : ℂ) • S` is symmetric for every real parameter `t : ℝ`.

Not stated here: the homotopy of bounded transforms of unbounded Fredholm operators or the
invariance of the Dixmier trace `Tr_ω(a |D + S|^{-p}) = Tr_ω(a |D|^{-p})` asked in the question.
-/

namespace OMA.S_mo_270154

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (D S a : H →L[ℂ] H),
      ‖(D + S) * a - a * (D + S)‖ ≤ ‖D * a - a * D‖ + 2 * ‖S‖ * ‖a‖ ∧
      ((∀ x y : H, inner ℂ (D x) y = inner ℂ x (D y)) →
        (∀ x y : H, inner ℂ (S x) y = inner ℂ x (S y)) →
        ∀ (t : ℝ) (x y : H),
          inner ℂ ((D + (t : ℂ) • S) x) y = inner ℂ x ((D + (t : ℂ) • S) y)) := by
  sorry

end OMA.S_mo_270154
