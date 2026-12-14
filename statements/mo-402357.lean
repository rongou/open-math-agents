import Mathlib

/-!
# Recovering basic information about perfect numbers from a Dirichlet series

Source: https://mathoverflow.net/questions/402357
Credit: @bry789123-star

The post lists three statements about perfect numbers that it calls very easy to prove:
no perfect number is a power of a prime, no perfect number is congruent to 3 (mod 4),
and no perfect number is congruent to 2 (mod 3). All three are stated here, with
Mathlib's `Nat.Perfect` (the proper divisors of n sum to n, and n is positive).
The post's wider question, whether these facts can be recovered analytically from the
Dirichlet series zeta(s) zeta(s-1) - 2 zeta(s-1), is not what is stated.
-/

namespace OMA.S_mo_402357

theorem main :
    (∀ p k : ℕ, p.Prime → ¬ Nat.Perfect (p ^ k)) ∧
    (∀ n : ℕ, Nat.Perfect n → ¬ n ≡ 3 [MOD 4]) ∧
    (∀ n : ℕ, Nat.Perfect n → ¬ n ≡ 2 [MOD 3]) := by
  sorry

end OMA.S_mo_402357
