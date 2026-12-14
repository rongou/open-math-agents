import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Weyl-group invariance of symmetrized polynomials and skew-invariance of the Vandermonde Weyl denominator

Source: https://mathoverflow.net/questions/487134 (question body).
The question defines the Weyl-group symmetrized monomials `M_λ = ∑_{w ∈ W} e^{w(λ)}` (which
span the `W`-invariant subspace) and the Weyl denominator `Δ`. For the type `A_{n-1}` Weyl
group `W = Equiv.Perm (Fin n)` acting on `MvPolynomial (Fin n) ℤ` by `MvPolynomial.rename`,
we formalize:
(1) for every `p : MvPolynomial (Fin n) ℤ`, the symmetrization
`∑ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ p` is `S_n`-invariant;
(2) the Vandermonde Weyl denominator
`Δ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)` satisfies
`MvPolynomial.rename σ Δ = (Equiv.Perm.sign σ : ℤ) • Δ` for every `σ : Equiv.Perm (Fin n)`.
Credit: @yhay81

Not stated here: the open question of finding a Weyl-character-type formula for Heckman-Opdam
/ Jacobi polynomials `S_k(λ)` at general multiplicity `k ≥ 0`.
-/

namespace OMA.S_mo_487134

theorem main :
    ∀ (n : ℕ),
      (∀ (p : MvPolynomial (Fin n) ℤ) (τ : Equiv.Perm (Fin n)),
        MvPolynomial.rename τ (∑ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ p) =
          ∑ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ p) ∧
      (∀ (σ : Equiv.Perm (Fin n)),
        let Δ : MvPolynomial (Fin n) ℤ :=
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)
        MvPolynomial.rename σ Δ = ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℤ) * Δ) := by
  sorry

end OMA.S_mo_487134
