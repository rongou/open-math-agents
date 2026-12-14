import OMAStatements.S_oeis_a322743

/-!
# Reduction of OEIS A322743: "ends in 5" splits into "odd" and "divisible by 5"

The target says that for `n > 7` the least composite `m` with exactly `n` primes among its
single-bit complements satisfies `m % 10 = 5`, i.e. `m` is odd and `5 ∣ m`.

Oddness comes from a parity lemma (`H1`): for even `x > 2`, complementing bit `0` gives the single
odd candidate `x + 1`, and complementing any other bit gives an even number, which is prime only if
it equals `2`; since `i ↦ x ^^^ 2 ^ i` is injective this happens for at most one bit. So an even
`x > 2` has at most `2` prime single-bit complements, and a composite with `n > 7` of them is odd
(`x = 2` is prime). What is left is the divisibility by `5` of the least such number (`H2`).
-/

namespace OMA.R_oeis_a322743_R1

open OMA.S_oeis_a322743

/-- Parity lemma: an even `x > 2` has at most two primes among its single-bit complements. -/
def H1 : Prop := ∀ x : ℕ, 2 < x → Even x → flipPrimes x ≤ 2

/-- The core: for `n > 7`, the least composite with exactly `n` prime single-bit complements is
divisible by `5`. -/
def H2 : Prop := ∀ n : ℕ, 7 < n → ∀ m : ℕ, IsLeast {x : ℕ | Good n x} m → 5 ∣ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322743.main := by
  intro h1 h2 n hn m hm
  have h5 := h2 n hn m hm
  obtain ⟨⟨hm1, hmp, hmf⟩, _⟩ := hm
  have hodd : ¬ Even m := by
    intro he
    by_cases hm2 : m = 2
    · subst hm2; exact hmp Nat.prime_two
    · have := h1 m (by omega) he
      omega
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨r, hr⟩ := hodd
  obtain ⟨s, hs⟩ := h5
  omega

end OMA.R_oeis_a322743_R1
