import Mathlib

/-!
# A162175: primes classified by weight

Source: https://oeis.org/A162175 , https://oeis.org/A117078 , https://oeis.org/A117563 ,
https://arxiv.org/abs/0711.0865 ,
https://math.stackexchange.com/questions/3185826/are-prime-numbers-classified-by-level-rarefying-among-primes
Credit: @markbentzjr

The OEIS comment states: "Conjecture: primes classified by level are rarefying among prime
numbers." The word "rarefying" is informal there; the author's clarified meaning is that the
natural density of the level-classified primes among all primes is zero. A162175 lists the
primes in the weight class; the conjecture concerns the density of the opposing level class.

Conventions:
- `nthPrime` is indexed from zero, so `nthPrime 0 = 2` and `nthPrime 1 = 3`. This is only a
  notational shift from the OEIS's one-based `prime(n)`; classification uses consecutive primes
  and therefore does not depend on the index label.
- `primeGap n` is the gap `nthPrime (n + 1) - nthPrime n` (A001223).
- `ell n` is A118534: `nthPrime n - primeGap n` when that difference is strictly larger than
  `primeGap n`, and `0` otherwise.
- `weight n` is A117078: the least divisor of `ell n` strictly larger than `primeGap n`, or `0`
  when `ell n = 0`. `level n` is A117563: `ell n / weight n`, or `0` when `weight n = 0`.
- The entry's formula is encoded literally: a prime is classified by level when
  `level n < weight n`, and by weight when `weight n ≠ 0 ∧ weight n ≤ level n`. The three
  nondecomposable primes `2`, `3`, and `7` have weight and level `0` and are in neither class.
- Density among the primes is counted in prime-index order: `levelCount N` is the number of
  level-classified members among the first `N` primes. Division by zero at `N = 0` is irrelevant
  to the `atTop` limit.
- A finite Python check of the definitions reproduces the first 81 entries of A117078 and
  A117563, and the primes classified by weight up to `557` are exactly the 54 displayed terms of
  A162175.
-/

namespace OMA.S_oeis_a162175

/-- The `n`-th prime, indexed from zero. -/
noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

/-- The gap from the `n`-th prime to the next prime. -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  nthPrime (n + 1) - nthPrime n

/-- Eismann's auxiliary value `l_n` (A118534). -/
noncomputable def ell (n : ℕ) : ℕ :=
  if primeGap n < (nthPrime n - primeGap n) then nthPrime n - primeGap n else 0

/-- The weight of the `n`-th prime (A117078). -/
noncomputable def weight (n : ℕ) : ℕ :=
  let candidates := (Finset.Icc 1 (ell n)).filter (fun d => d ∣ ell n ∧ primeGap n < d)
  if h : candidates.Nonempty then candidates.min' h else 0

/-- The level of the `n`-th prime (A117563). -/
noncomputable def level (n : ℕ) : ℕ :=
  if weight n = 0 then 0 else ell n / weight n

/-- The `n`-th prime is classified by weight. -/
noncomputable def IsWeightClassified (n : ℕ) : Prop :=
  weight n ≠ 0 ∧ weight n ≤ level n

/-- The `n`-th prime is classified by level. -/
noncomputable def IsLevelClassified (n : ℕ) : Prop :=
  level n < weight n

/-- The number of level-classified primes among the first `N` primes. -/
noncomputable def levelCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun n => IsLevelClassified n)).card

/-- The level-classified primes have density zero among the primes. -/
theorem main : Filter.Tendsto (fun N : ℕ => (levelCount N : ℝ) / N) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a162175
