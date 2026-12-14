import FormalConjectures.Wikipedia.PierpontPrime
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Set.Finite.Basic

/-!
# Prime-power split for Pierpont primes

To show there are infinitely many Pierpont primes (primes of the form `2^a * 3^b + 1`),
we split the problem into:
- `H1`: infinitely many numbers of the form `2^a * 3^b + 1` are prime powers (`IsPrimePow`),
- `H2`: only finitely many proper prime powers `p^k` (`k ≥ 2`) have the form `2^a * 3^b + 1`.
-/

namespace OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R3

def H1 : Prop :=
  Set.Infinite {n : ℕ | IsPrimePow n ∧ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b + 1}

def H2 : Prop :=
  Set.Finite {n : ℕ | (∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p ^ k) ∧ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b + 1}

theorem main : H1 → H2 → type_of% @PierpontPrime.infinitely_many_pierpont_primes := by
  intro h1 h2
  refine (h1.sdiff h2).mono ?_
  rintro n ⟨⟨hn_pp, a, b, hab⟩, hn_not_proper⟩
  rw [isPrimePow_nat_iff] at hn_pp
  rcases hn_pp with ⟨p, k, hp, hk_pos, rfl⟩
  have hk1 : k = 1 := by
    by_contra hk_ne
    exact hn_not_proper ⟨⟨p, k, hp, by omega, rfl⟩, a, b, hab⟩
  subst hk1
  rw [pow_one] at hab ⊢
  exact ⟨hp, a, b, hab⟩

end OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R3
