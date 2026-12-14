import Mathlib

namespace OMA.S_mo_347531

/--
Via the Harish-Chandra isomorphism for `sl_n`, the center of the universal enveloping algebra
corresponds to symmetric polynomials in `n` variables over `ℂ`, and dominant integral weights
shifted by `ρ` correspond to strictly decreasing rational tuples. For every `n : ℕ`, there
exists a symmetric polynomial `P ∈ ℂ[X_1, ..., X_n]^{S_n}` whose evaluation map is injective
on all strictly decreasing rational tuples `λ : Fin n → ℚ`.
-/
theorem main :
    ∀ (n : ℕ),
    ∃ P : MvPolynomial (Fin n) ℂ,
      P.IsSymmetric ∧
      ∀ (a b : Fin n → ℚ), StrictAnti a → StrictAnti b →
        MvPolynomial.eval (fun i => (a i : ℂ)) P = MvPolynomial.eval (fun i => (b i : ℂ)) P →
        a = b := by
  sorry

end OMA.S_mo_347531
