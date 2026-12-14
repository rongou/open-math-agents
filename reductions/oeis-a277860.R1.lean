import OMAStatements.S_oeis_a277860

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a277860.R1: Sun's two congruences for A277860

A277860 is `Sum_{k < n} C(4k,2k+1) C(2k,k) 48^(n-1-k)`.  Zhi-Wei Sun's conjecture in the entry has
a congruence modulo `p` for all `n` and its `n = 1` case modulo `p^3`; both are conjuncts of
`main`:

* `H1`: for every prime `p > 3` and positive `n`, the normalized difference of the partial sums is
  congruent to `(5/3) B_{p-2}(1/3)` modulo `p`.
* `H2`: for every prime `p > 3`, `a(p)` is congruent to `(5/12) p^2 B_{p-2}(1/3)` modulo `p^3`.

`H2` is the special case `n = 1` of the same family, at the higher modulus the entry records.
Congruences between rationals are read with `p`-adic valuation, as the statement does.
-/

namespace OMA.R_oeis_a277860_R1

open OMA.S_oeis_a277860

/-- Step H1: the congruence modulo p for all n -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 3 < p → ∀ n : ℕ, 0 < n → QCong ((S (p * n) - (legendreSym 3 (p : ℤ) : ℚ) * S n) * 48 ^ n / (((p * n : ℕ) : ℚ) ^ 2 * (Nat.choose (4 * n) (2 * n) : ℚ) * (Nat.choose (2 * n) n : ℚ))) (5 / 3 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1)

/-- Step H2: the n = 1 congruence modulo p^3 -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → 3 < p → QCong (a p : ℚ) (5 / 12 * (p : ℚ) ^ 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a277860.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a277860_R1
