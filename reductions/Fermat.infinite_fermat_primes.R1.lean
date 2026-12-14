import FormalConjectures.Wikipedia.Fermat

-- Reduction Fermat.infinite_fermat_primes.R1 of Open questions about Fermat numbers — infinite fermat primes
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Generalized Pepin Witness Reduction for Infinitude of Fermat Primes (`Fermat.infinite_fermat_primes`)

Reduces the infinitude of Fermat primes to:
- `H1` (provable via Lucas primality): for every `n : ℕ`, if some base `a : ℕ` satisfies the
  Pepin congruence `a ^ (2 ^ (2 ^ n - 1)) ≡ F_n - 1 [MOD F_n]`, then `F_n = n.fermatNumber` is prime.
- `H2` (equivalent open problem): infinitely many `n : ℕ` admit such a Pepin congruence witness `a`.
-/

namespace OMA.R_Fermat_infinite_fermat_primes_R1

def H1 : Prop :=
  ∀ n : ℕ, (∃ a : ℕ, a ^ (2 ^ (2 ^ n - 1)) ≡ n.fermatNumber - 1 [MOD n.fermatNumber]) →
    Nat.Prime n.fermatNumber

def H2 : Prop :=
  Set.Infinite {n : ℕ | ∃ a : ℕ, a ^ (2 ^ (2 ^ n - 1)) ≡ n.fermatNumber - 1 [MOD n.fermatNumber]}

theorem main : H1 → H2 → type_of% @Fermat.infinite_fermat_primes := by
  intro h1 h2
  exact Set.infinite_coe_iff.mpr (h2.mono fun n hn => Nat.prime_iff.mp (h1 n hn))

end OMA.R_Fermat_infinite_fermat_primes_R1
