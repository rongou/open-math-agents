import Mathlib

/-!
# A332088: primes that stay prime when read along a minimal superpermutation (below 1000)

Source: https://oeis.org/A332088 (the definition, the example `109 → 109101901`, and the data)
Credit: @yhay81

A332088 lists the primes `p` with `d` decimal digits that give again a prime when their digits
are taken in the order of the lexicographically first minimal superpermutation of `d` symbols:
`1` for `d = 1`, `121` for `d = 2` and `123121321` for `d = 3`. For example the digits
`1, 0, 9` of `109` read in the order `1 2 3 1 2 1 3 2 1` give `109101901`, which is prime.

`T p` below is that number for `p < 1000`, written with the decimal digits of `p`:
* a one-digit `p` gives `p`;
* a two-digit `p` with digits `a b` gives the three-digit number with digits `a b a`;
* a three-digit `p` with digits `a b c` gives the nine-digit number with digits
  `a b c a b a c b a`.

`main` states that the terms of A332088 below `1000` are exactly
`2, 3, 5, 7, 13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991`, as in the entry's data.

Not stated here: the terms with four or more digits (the entry's later data use the
superpermutations of `4` and `5` symbols, and the minimal superpermutations of `6` or more
symbols are not known), and whether the sequence is finite or infinite.
-/

namespace OMA.S_oeis_a332088

/-- The number obtained from the decimal digits of `p < 1000` in the order of the
lexicographically first minimal superpermutation of `d` symbols, `d` the number of digits. -/
def T (p : ℕ) : ℕ :=
  if p < 10 then p
  else if p < 100 then 100 * (p / 10) + 10 * (p % 10) + p / 10
  else
    100000000 * (p / 100) + 10000000 * (p / 10 % 10) + 1000000 * (p % 10) +
      100000 * (p / 100) + 10000 * (p / 10 % 10) + 1000 * (p / 100) +
      100 * (p % 10) + 10 * (p / 10 % 10) + p / 100

/-- The terms of A332088 below `1000`. -/
theorem main :
    ∀ p : ℕ, p < 1000 →
      (p.Prime ∧ (T p).Prime ↔
        p ∈ ({2, 3, 5, 7, 13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} :
          Finset ℕ)) := by
  sorry

end OMA.S_oeis_a332088
