import OMAReductions.R_oeis_a341659_R1

/-!
`H2` of `oeis-a341659.R1`: if `q ≥ 5`, `2 * q + 1` and `r = (2 * q + 1) ^ 2 + (2 * q + 1) + 1` are
prime, then `(2 * q + 1) ^ 3 - 1` has eight divisors.

`c n` says that a prime `p > 2 * n > 0` is coprime to `n * 2`, hence the number of divisors of
`p * (n * 2)` is the product of those of `p` and `n * 2`. Since `(2 * q + 1) ^ 3 - 1 = r * (q * 2)`
with `q * 2 < r` and `2 < q`, `grind` uses `c q` at `p = r` and `c 1` at `p = q`; a prime `p` has
the two divisors `{1, p}`, which gives `2 * (2 * 2) = 8`.
-/

open Nat

theorem OMA.solution : OMA.R_oeis_a341659_R1.H2 := λ q ↦ by
  let c n p h z l := (@coprime_of_lt_prime (n * 2) p z l h).card_divisors_mul
  grind [→ c q, c 1, → Prime.divisors, prime_two]
