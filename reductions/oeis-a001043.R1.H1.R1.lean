import OMAReductions.R_oeis_a001043_R1
import Mathlib

/-!
# Reduction `oeis-a001043.R1.H1.R1`

`R1` (merged) splits Zhi-Wei Sun's conjecture for sums of consecutive primes into its two
conjuncts: `R1.H1` is the even-`m` half (every positive rational is a finite sum of distinct unit
fractions with denominators that are sums of `m` consecutive primes, `m` even) and `R1.H2` is the
odd-`m > 1` half.

This reduction splits `R1.H1` at its base case. It separates the case `m = 2`, where the
denominators are `p + q` for consecutive primes `p, q` and where every concrete verification so
far lives (for instance the explicit 415-term representation of `1` recorded in the problem notes,
and the check that every `c/d` with `d ≤ 1000` is representable), from the cases `m > 2` even,
where the blocks are longer and nothing explicit is known.

The division is exactly a case split on `m`: `0 < m` and `Even m` give `m = 2` or `m > 2`.
-/

namespace OMA.R_oeis_a001043_R1_H1_R1

open OMA.S_oeis_a001043

/-- The `m = 2` case: pair sums of consecutive primes represent every positive rational. -/
def H1 : Prop :=
  ∀ q : ℚ, 0 < q → HasPrimeBlockExpansion 2 q

/-- The even cases `m > 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 < m → Even m → ∀ q : ℚ, 0 < q → HasPrimeBlockExpansion m q

theorem main : H1 → H2 → OMA.R_oeis_a001043_R1.H1 := by
  intro htwo hbig m hm hmEven q hq
  have hnot1 : m ≠ 1 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hmEven
    omega
  rcases eq_or_lt_of_le (show 1 ≤ m from hm) with h1 | h1
  · exact absurd h1.symm hnot1
  · have h2le : 2 ≤ m := h1
    rcases eq_or_lt_of_le h2le with h2' | h2'
    · subst h2'
      exact htwo q hq
    · exact hbig m h2' hmEven q hq

end OMA.R_oeis_a001043_R1_H1_R1
