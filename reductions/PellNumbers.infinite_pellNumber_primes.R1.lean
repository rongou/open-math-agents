import FormalConjectures.Wikipedia.Pell

-- Reduction PellNumbers.infinite_pellNumber_primes.R1 of Infinitude of Pell number primes
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Negative Pell Equation Reduction (`PellNumbers.infinite_pellNumber_primes`)

Resolves the TODO in `FormalConjectures/Wikipedia/Pell.lean` by reducing the infinitude of
prime Pell numbers to the classical negative Pell equation `x^2 - 2 y^2 = -1`:
- `H1` (provable via descent on `x^2 + 1 = 2 y^2`): every nonnegative solution `(x, y)` of
  `x^2 + 1 = 2 y^2` has `y = pellNumber n` for some `n : ℕ`.
- `H2` (equivalent open problem): infinitely many primes `p` satisfy `x^2 + 1 = 2 p^2` for
  some `x : ℕ`.
-/

namespace OMA.R_PellNumbers_infinite_pellNumber_primes_R1

def H1 : Prop :=
  ∀ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 2 → ∃ n : ℕ, PellNumbers.pellNumber n = y

def H2 : Prop :=
  Set.Infinite {p : ℕ | Nat.Prime p ∧ ∃ x : ℕ, x ^ 2 + 1 = 2 * p ^ 2}

theorem main : H1 → H2 → type_of% @PellNumbers.infinite_pellNumber_primes := by
  intro hpell hinf
  rw [Set.infinite_coe_iff]
  intro hfin
  apply hinf
  refine (hfin.image PellNumbers.pellNumber).subset ?_
  rintro p ⟨hp, x, hx⟩
  obtain ⟨n, rfl⟩ := hpell x p hx
  exact ⟨n, Nat.prime_iff.mp hp, rfl⟩

end OMA.R_PellNumbers_infinite_pellNumber_primes_R1
