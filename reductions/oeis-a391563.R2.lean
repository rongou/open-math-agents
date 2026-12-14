import OMAStatements.S_oeis_a391563

-- Reduction oeis-a391563.R2 of A391563: a(n) is the number of ways to write n = p + q where p is prime and q is the reverse of a prime.
-- Credit: @survexman
-- Parity split (independent of the finite/tail split R1). Odd n with n - 2 prime is closed here
-- by p = n - 2, r = 2. Numerically: no exception for 12 <= n <= 3000000.
-- H1: the even case. H2: odd n with n - 2 not prime (then p is odd, so the reversal of r is even:
-- r = 2 or r has an even leading digit).

namespace OMA.R_oeis_a391563_R2

/-- Even case: every even `n ≥ 12` is a prime plus the reversal of a prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
    p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

/-- Odd case where the trivial witness `p = n - 2, r = 2` fails. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 ≤ n → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
    p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391563.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · by_cases hp : (n - 2).Prime
    · refine ⟨n - 2, 2, hp, Nat.prime_two, ?_⟩
      norm_num
      omega
    · exact h2 n hn ho hp

end OMA.R_oeis_a391563_R2
