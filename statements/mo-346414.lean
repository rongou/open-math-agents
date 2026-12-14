import Mathlib

/-!
# Manifold varieties admitting a polynomial parametrization

Source: https://mathoverflow.net/questions/346414

The displayed equality in the question uses all K equations and n parameters.
We give a ring-theoretic criterion for arbitrary affine zero sets, hence also
for manifolds of dimension n < N. The reduced coordinate ring must embed into
a polynomial ring in n variables with every proper ideal remaining proper
after extension. We express this on the ambient polynomial ring by specifying
the kernel and testing ideals containing the equations. This characterization
does not assert an effective degree bound or a decision algorithm.
-/

namespace OMA.S_mo_346414

open MvPolynomial

/-- Exact polynomial images are characterized by the kernel and ideal extension. -/
theorem main :
    ∀ (N K n : ℕ) (p : Fin K → MvPolynomial (Fin N) ℂ),
      (∃ Z : Fin N → MvPolynomial (Fin n) ℂ,
        {z : Fin N → ℂ | ∀ k, eval z (p k) = 0} =
          Set.range (fun x : Fin n → ℂ => fun i => eval x (Z i))) ↔
      ∃ φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ,
        RingHom.ker φ = (Ideal.span (Set.range p)).radical ∧
        ∀ J : Ideal (MvPolynomial (Fin N) ℂ), Ideal.span (Set.range p) ≤ J →
          J ≠ ⊤ → Ideal.map φ J ≠ ⊤ := by
  sorry

end OMA.S_mo_346414
