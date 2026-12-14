import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Basic

/-!
# Factorization of `X^p - 1` and `p`-th roots of unity in characteristic `p`

Source: https://mathoverflow.net/questions/311351 (comment on the question).
Credit: @yhay81

A comment on the question points out that in characteristic `p`, the polynomial `X^p - 1`
factors as `(X - 1)^p`, so there are no nontrivial `p`-th roots of unity in characteristic `p`.

We formalize this over any commutative ring `R` of prime characteristic `p` (`CharP R p`,
`Fact p.Prime`):
1. `(Polynomial.X : Polynomial R) ^ p - 1 = (Polynomial.X - 1) ^ p`;
2. more generally, `(Polynomial.X : Polynomial R) ^ (p ^ n) - 1 = (Polynomial.X - 1) ^ (p ^ n)`
   for every `n : ℕ`;
3. if `R` is an integral domain, then for every `a : R` and `n : ℕ`, `a ^ (p ^ n) = 1 → a = 1`.

Not stated here: the Iwasawa-theoretic questions about `ℓ`-torsion in `Pic⁰` of curves over
`ℤ_p`-extensions of finite fields.
-/

namespace OMA.S_mo_311351

/-- Over any commutative ring `R` of prime characteristic `p`, `X ^ (p ^ n) - 1 = (X - 1) ^ (p ^ n)`
in `Polynomial R` for all `n : ℕ` (in particular `X ^ p - 1 = (X - 1) ^ p`), and if `R` is an
integral domain then `1` is the only `(p ^ n)`-th root of unity in `R`. -/
theorem main :
    ∀ {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
      ((Polynomial.X : Polynomial R) ^ p - 1 = (Polynomial.X - 1) ^ p) ∧
      (∀ n : ℕ, (Polynomial.X : Polynomial R) ^ (p ^ n) - 1 = (Polynomial.X - 1) ^ (p ^ n)) ∧
      (∀ [IsDomain R] (n : ℕ) (a : R), a ^ (p ^ n) = 1 → a = 1) := by
  sorry

end OMA.S_mo_311351
