import Mathlib

/-!
MathOverflow 271336: "The adjoint operators as elliptic operators"
URL: https://mathoverflow.net/questions/271336
Asked on MathOverflow; answered by showing that for any skew-symmetric
first-order differential Lie bracket on vector fields in dimension n > 1,
the principal symbol of ad_X at a non-singular point x (X(x) ≠ 0) and
covector ξ ≠ 0 always has X(x) in its kernel, hence is never invertible.

This formalizes the existence question for a first-order skew-symmetric
symbol tensor A^{kp}_{ij} = -A^{kp}_{ji} on ℝ^n (n > 1) whose adjoint
principal symbol σ_X(ξ)(Y)^k = ∑_{p,i,j} A^{kp}_{ij} X^i ξ_p Y^j is
bijective for every nonzero X and nonzero ξ.
-/

namespace OMA.S_mo_271336

theorem main :
    ∃ n : ℕ, 1 < n ∧
      ∃ A : Fin n → Fin n → Fin n → Fin n → ℝ,
        (∀ k p i j, A k p i j = -A k p j i) ∧
        ∀ X : Fin n → ℝ, X ≠ 0 →
          ∀ ξ : Fin n → ℝ, ξ ≠ 0 →
            Function.Bijective
              (fun Y : Fin n → ℝ => fun k : Fin n =>
                ∑ p : Fin n, ∑ i : Fin n, ∑ j : Fin n,
                  A k p i j * X i * ξ p * Y j) := by
  sorry

end OMA.S_mo_271336
