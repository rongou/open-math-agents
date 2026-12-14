import OMAStatements.S_oeis_a351338

-- Reduction oeis-a351338.R4 of oeis-a351338: every n outside the classes 4 and 5 (mod 9), by polynomial identities
-- Credit: @darbybailey
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A351338 for every `n` not congruent to `4` or `5` modulo `9`

The statement asks, for every natural number `n`, for natural numbers `m x y z` with `z ≤ m` and
`n = x^3 + y^3 - (z^3 + m^3)`: two cubes added and two cubes subtracted.

This file proves the statement for every `n` that is not congruent to `4` or `5` modulo `9`. The
two remaining classes are the hypotheses:

* `H1`: `n ≡ 4 (mod 9)`;
* `H2`: `n ≡ 5 (mod 9)`.

So `7` of every `9` consecutive natural numbers are settled here.

For sums of four integer cubes with free signs, the classes `9k ± 4` are the classical open case;
all other classes were settled by Dem'yanenko (1966). Here the signs are fixed (two added, two
subtracted) and all four bases are natural numbers.

This is a stronger form of the reduction `oeis-a351338.R1` by the same author.

Write `x, y` for the bases added and `z, m` for the bases subtracted. In every identity below
except the last group (the classes `38` and `70` modulo `108`), each added cube is paired with a
subtracted cube: `x - z` and `m - y` are constants in the identities of degree one, and multiples
of `n` in the identities of degree two.

Residues `0, 3, 1, 10, 8, 17` modulo `6` or `18`:

* `6k        = (k+1)^3 + (k-1)^3 - (k^3 + k^3)`                       for `k ≥ 1`;
* `6k + 3    = k^3 + (2k-5)^3 - ((k-4)^3 + (2k-4)^3)`                 for `k ≥ 4`;
* `18k + 1   = (2k+14)^3 + (3k+30)^3 - ((2k+23)^3 + (3k+26)^3)`       for `k ≥ 0`;
* `18k + 10  = (k+6)^3 + (3k+33)^3 - ((k+15)^3 + (3k+32)^3)`          for `k ≥ 0`;
* `18k + 8   = (k-5)^3 + (3k-30)^3 - ((k-14)^3 + (3k-29)^3)`          for `k ≥ 14`;
* `18k + 17  = (2k-12)^3 + (3k-27)^3 - ((2k-21)^3 + (3k-23)^3)`       for `k ≥ 11`.

These six identities are classical: with free signs they are the identities for `6k`, `6k+3`,
`18k+1`, `18k+8` and the ones obtained from them by replacing `k` with `-k`, listed in the Wikipedia
article "Sum of four cubes problem" (attributed there to Sierpiński and Schinzel, 1959). Each of
them happens to have two cubes of each sign.

Residues `7` and `11` modulo `18`, split by the residue modulo `324` (each for `j ≥ 0`). These
identities, and the ones of degree one in the list for residues `2` and `16`, were found for this
file by a computer search. For some of those classes the literature has identities of its own
(Dem'yanenko's for `54t + 20` and `216t + 92`); the ones below have not been compared with them:

* `54j + 7 = (j+198)^3 + (6j+1298)^3 - ((j+234)^3 + (6j+1297)^3)`
* `54j + 151 = (2j+7)^3 + (3j+20)^3 - ((2j+16)^3 + (3j+16)^3)`
* `108j + 1159 = (3j+17)^3 + (4j+7)^3 - ((3j+1)^3 + (4j+16)^3)`
* `162j + 43 = (2j+1600)^3 + (9j+7385)^3 - ((2j+1681)^3 + (9j+7381)^3)`
* `162j + 61 = (j+54)^3 + (6j+437)^3 - ((j+90)^3 + (6j+436)^3)`
* `324j + 241 = (4j+1590)^3 + (9j+3677)^3 - ((4j+1671)^3 + (9j+3661)^3)`
* `324j + 1753 = (3j+17)^3 + (4j+6)^3 - ((3j+1)^3 + (4j+15)^3)`
* `54j + 281 = (2j+9)^3 + (3j+4)^3 - ((2j)^3 + (3j+8)^3)`
* `54j + 12629 = (j+36)^3 + (6j+106)^3 - ((j)^3 + (6j+107)^3)`
* `108j + 461 = (3j+28)^3 + (4j+53)^3 - ((3j+44)^3 + (4j+44)^3)`
* `162j + 551 = (2j+10)^3 + (3j+4)^3 - ((2j+1)^3 + (3j+8)^3)`
* `324j + 2783 = (3j+25)^3 + (4j+50)^3 - ((3j+41)^3 + (4j+41)^3)`
* `324j + 135191 = (4j+82)^3 + (9j+85)^3 - ((4j+1)^3 + (9j+101)^3)`

Three identities of degree two. Each holds for every `n` as an identity between rational numbers,
`n = x^3 + y^3 - z^3 - m^3`:

* `36 x = 46655 n^2 + 18 n + 31`, `36 z = 46655 n^2 - 18 n + 31`,
  `216 y = 46655 n^2 - 3888 n - 23`, `216 m = 46655 n^2 + 3888 n - 23`.
  The four values are integers exactly when `n` is odd and `n ≡ ±2 (mod 27)`. Used here for
  `n ≡ 25` and `299 (mod 324)`. Found for this file by the same kind of search.
* `18 x = 182 n^2 + 9 n + 28`, `18 z = 182 n^2 - 9 n + 28`,
  `54 y = 182 n^2 - 243 n - 26`, `54 m = 182 n^2 + 243 n - 26`.
  The four values are integers exactly when `n ≡ ±2 (mod 54)`. This is Dem'yanenko's identity
  `54t + 2 = (29484t^2 + 2211t + 43)^3 - (29484t^2 + 2157t + 41)^3 + (9828t^2 + 485t + 4)^3 - (9828t^2 + 971t + 22)^3`
  (listed in the Wikipedia article "Sum of four cubes problem") written in terms of `n = 54t + 2`.
  Used here for `n ≡ 164` and `268 (mod 432)`.
* With `s = n / 166`: `18 x = 182 s^2 + 9 s + 193`, `18 z = 182 s^2 - 9 s + 193`,
  `54 y = 182 s^2 - 243 s + 139`, `54 m = 182 s^2 + 243 s + 139`.
  The four values are integers exactly when `s ≡ 23` or `31 (mod 54)`, that is, when `83 ∣ n` and
  `n ≡ 38` or `70 (mod 108)`. Found for this file by the same kind of search.

Residues `2` and `16` modulo `18`, split by the residue modulo `432` (each for `j ≥ 0`):

* `54j + 398 = (j+9)^3 + (3j+10)^3 - ((j)^3 + (3j+11)^3)`
* `108j + 2 = (j+4)^3 + (3j+43)^3 - ((j+22)^3 + (3j+41)^3)`
* `108j + 560 = (j+9)^3 + (3j+7)^3 - ((j)^3 + (3j+8)^3)`
* `216j + 56 = (j+396)^3 + (6j+2596)^3 - ((j+468)^3 + (6j+2594)^3)`
* `216j + 722 = (j+9)^3 + (3j+1)^3 - ((j)^3 + (3j+2)^3)`
* `216j + 15428 = (j+36)^3 + (3j+49)^3 - ((j)^3 + (3j+53)^3)`
* `432j + 344 = (j+180)^3 + (3j+655)^3 - ((j+252)^3 + (3j+647)^3)`
* `432j + 9272 = (3j+34)^3 + (4j+14)^3 - ((3j+2)^3 + (4j+32)^3)`
* `432j + 14636 = (2j+37)^3 + (3j+19)^3 - ((2j+1)^3 + (3j+35)^3)`
* `432j + 18992 = (j+36)^3 + (3j+46)^3 - ((j)^3 + (3j+50)^3)`
* `54j + 88 = (j)^3 + (3j+17)^3 - ((j+9)^3 + (3j+16)^3)`
* `108j + 412 = (j)^3 + (3j+20)^3 - ((j+9)^3 + (3j+19)^3)`
* `108j + 2374 = (j+18)^3 + (3j+23)^3 - ((j)^3 + (3j+25)^3)`
* `216j + 124 = (j+36)^3 + (3j+167)^3 - ((j+72)^3 + (3j+163)^3)`
* `216j + 3184 = (j+18)^3 + (3j+20)^3 - ((j)^3 + (3j+22)^3)`
* `432j + 16 = (j+8)^3 + (3j+86)^3 - ((j+44)^3 + (3j+82)^3)`
* `432j + 52 = (2j+31)^3 + (3j+83)^3 - ((2j+67)^3 + (3j+67)^3)`
* `432j + 3688 = (3j+56)^3 + (4j+106)^3 - ((3j+88)^3 + (4j+88)^3)`

The classes `n ≡ 38` and `70 (mod 108)`. Write `n = 108 (83 j + i) + 38` (or `+ 70`) with
`0 ≤ i < 83`. For the one value of `i` with `83 ∣ n` the third identity of degree two applies.
For each of the other `82` values of `i` the lemma `c38_i…` (or `c70_i…`) gives an identity of
degree one,

`n = (6 a j + A)^3 + (6 b j + B)^3 - ((6 c j + C)^3 + (6 d j + D)^3)`,

where `(a, b | c, d)` is one of `(1, 12 | 9, 10)`, `(2, 16 | 9, 15)`, `(10, 27 | 19, 24)`. These
are pairs with `a^3 + b^3 = c^3 + d^3` (the sums are `1729`, `4104`, `20683`), and each identity
advances `n` by `8964 = 108 · 83` when `j` grows by one. For a fixed pair the admissible constants
`(A, B, C, D)` are the integer points of a conic, so they come in sequences that grow
geometrically; the `82` residues are reached along these sequences, which is why many of the
constants have hundreds of digits. All of them were computed for this file.

That these classes can be split by the residue modulo `83`, with a Pell equation behind the
identities, is how secondary sources describe Dem'yanenko's treatment of `108k ± 38` for free
signs. His paper was not consulted; the identities here were computed independently and may
differ from his.

The finitely many `n` below the range of the identities of degree one are settled by explicit
witnesses (among them `n = 1982` and `n = 6982` in the classes `38` and `70` modulo `108`).
-/

namespace OMA.R_oeis_a351338_R4

/-- The statement for `n ≡ 4 (mod 9)`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 9 = 4 →
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3)

/-- The statement for `n ≡ 5 (mod 9)`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 9 = 5 →
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3)

theorem small_47_0 (k : ℕ) (hhi : k < 39) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 2 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨8, 6, 7, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 2, 10, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 9, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 10, 0, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 10, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 12, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 10, 1, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 11, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 1, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 0, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 15, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 14, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 7, 18, 8, by norm_num, by norm_num⟩
  · exact ⟨26, 2, 28, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 12, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 16, 4, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 15, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 14, 16, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 10, 19, 1, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨12, 16, 19, 12, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 20, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 14, 19, 5, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨12, 0, 22, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 24, 11, by norm_num, by norm_num⟩
  · exact ⟨10, 16, 19, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 22, 6, by norm_num, by norm_num⟩
  · exact ⟨21, 10, 27, 11, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 22, 4, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 15, 22, 6, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 22, 9, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 23, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 23, 2, by norm_num, by norm_num⟩
  · exact ⟨17, 15, 25, 12, by norm_num, by norm_num⟩

theorem small_83_0 (k : ℕ) (hhi : k < 60) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨2, 3, 4, 0, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 7, 0, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 9, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 10, 1, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 11, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 4, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 13, 1, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 13, 4, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 14, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 13, 4, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 12, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 15, 6, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨18, 13, 21, 11, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 17, 5, by norm_num, by norm_num⟩
  · exact ⟨18, 7, 22, 6, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 17, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 10, 18, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 6, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 13, 16, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 6, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 7, 20, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 16, 19, 10, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 20, 11, by norm_num, by norm_num⟩
  · exact ⟨0, 10, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 16, 1, by norm_num, by norm_num⟩
  · exact ⟨13, 4, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨17, 16, 22, 10, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 21, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 16, 18, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 6, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨14, 3, 24, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 13, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨16, 7, 25, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 22, 23, 14, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 24, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 22, 1, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 27, 12, by norm_num, by norm_num⟩
  · exact ⟨7, 19, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 19, 20, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 24, 3, by norm_num, by norm_num⟩
  · exact ⟨9, 6, 25, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 17, 22, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 25, 3, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 25, 1, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 30, 14, by norm_num, by norm_num⟩
  · exact ⟨20, 7, 29, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 19, 22, 4, by norm_num, by norm_num⟩
  · exact ⟨14, 7, 27, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 16, 24, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 26, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 0, 27, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 21, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 15, 25, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 17, 25, 2, by norm_num, by norm_num⟩

theorem small_83_1 (k : ℕ) (hlo : 60 ≤ k) (hhi : k < 120) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨5, 18, 24, 2, by norm_num, by norm_num⟩
  · exact ⟨23, 25, 29, 20, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 27, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 1, 28, 9, by norm_num, by norm_num⟩
  · exact ⟨14, 16, 27, 6, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 27, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 3, 28, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 22, 23, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 21, 25, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 28, 1, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 28, 4, by norm_num, by norm_num⟩
  · exact ⟨12, 15, 28, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 19, 26, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 22, 24, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 14, 28, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 7, 30, 6, by norm_num, by norm_num⟩
  · exact ⟨15, 19, 28, 9, by norm_num, by norm_num⟩
  · exact ⟨15, 7, 31, 12, by norm_num, by norm_num⟩
  · exact ⟨12, 19, 28, 12, by norm_num, by norm_num⟩
  · exact ⟨18, 12, 31, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 19, 27, 3, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 30, 2, by norm_num, by norm_num⟩
  · exact ⟨26, 16, 35, 14, by norm_num, by norm_num⟩
  · exact ⟨41, 29, 43, 20, by norm_num, by norm_num⟩
  · exact ⟨10, 19, 28, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 15, 30, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 6, 31, 9, by norm_num, by norm_num⟩
  · exact ⟨11, 22, 27, 9, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 30, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 25, 25, 10, by norm_num, by norm_num⟩
  · exact ⟨12, 16, 30, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 0, 31, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 31, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 31, 4, by norm_num, by norm_num⟩
  · exact ⟨11, 25, 26, 11, by norm_num, by norm_num⟩
  · exact ⟨10, 13, 31, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 2, 34, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 31, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 15, 31, 0, by norm_num, by norm_num⟩
  · exact ⟨12, 16, 31, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 24, 27, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 7, 33, 9, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 31, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 16, 31, 6, by norm_num, by norm_num⟩
  · exact ⟨26, 9, 37, 3, by norm_num, by norm_num⟩
  · exact ⟨2, 23, 28, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 7, 33, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 13, 33, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 13, 33, 11, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 31, 2, by norm_num, by norm_num⟩
  · exact ⟨23, 16, 37, 19, by norm_num, by norm_num⟩
  · exact ⟨14, 6, 34, 9, by norm_num, by norm_num⟩
  · exact ⟨14, 19, 32, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 22, 31, 10, by norm_num, by norm_num⟩
  · exact ⟨26, 28, 32, 5, by norm_num, by norm_num⟩
  · exact ⟨18, 28, 28, 9, by norm_num, by norm_num⟩
  · exact ⟨12, 6, 34, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 28, 28, 10, by norm_num, by norm_num⟩
  · exact ⟨9, 21, 31, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 34, 0, by norm_num, by norm_num⟩

theorem small_83_2 (k : ℕ) (hlo : 120 ≤ k) (hhi : k < 180) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨6, 0, 34, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 15, 36, 14, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 32, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 15, 34, 0, by norm_num, by norm_num⟩
  · exact ⟨20, 12, 36, 5, by norm_num, by norm_num⟩
  · exact ⟨22, 28, 31, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 34, 0, by norm_num, by norm_num⟩
  · exact ⟨17, 0, 36, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 19, 33, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 7, 35, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 13, 35, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 15, 34, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 35, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 28, 28, 0, by norm_num, by norm_num⟩
  · exact ⟨15, 7, 36, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 28, 30, 6, by norm_num, by norm_num⟩
  · exact ⟨15, 13, 36, 11, by norm_num, by norm_num⟩
  · exact ⟨9, 25, 31, 6, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 34, 5, by norm_num, by norm_num⟩
  · exact ⟨25, 28, 34, 8, by norm_num, by norm_num⟩
  · exact ⟨15, 25, 33, 14, by norm_num, by norm_num⟩
  · exact ⟨17, 3, 37, 0, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 34, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 10, 36, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 6, 36, 2, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 37, 6, by norm_num, by norm_num⟩
  · exact ⟨17, 15, 37, 12, by norm_num, by norm_num⟩
  · exact ⟨9, 28, 30, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 22, 35, 14, by norm_num, by norm_num⟩
  · exact ⟨17, 14, 37, 5, by norm_num, by norm_num⟩
  · exact ⟨23, 16, 41, 23, by norm_num, by norm_num⟩
  · exact ⟨8, 15, 36, 8, by norm_num, by norm_num⟩
  · exact ⟨13, 10, 37, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 24, 34, 9, by norm_num, by norm_num⟩
  · exact ⟨11, 10, 37, 7, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 37, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 37, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 23, 34, 2, by norm_num, by norm_num⟩
  · exact ⟨7, 28, 31, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 37, 3, by norm_num, by norm_num⟩
  · exact ⟨20, 9, 39, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 28, 33, 9, by norm_num, by norm_num⟩
  · exact ⟨14, 19, 37, 13, by norm_num, by norm_num⟩
  · exact ⟨21, 25, 36, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 19, 38, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 29, 31, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 30, 30, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 38, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 27, 34, 12, by norm_num, by norm_num⟩
  · exact ⟨18, 16, 39, 14, by norm_num, by norm_num⟩
  · exact ⟨17, 23, 37, 14, by norm_num, by norm_num⟩
  · exact ⟨5, 27, 33, 2, by norm_num, by norm_num⟩
  · exact ⟨19, 1, 40, 11, by norm_num, by norm_num⟩
  · exact ⟨20, 22, 39, 18, by norm_num, by norm_num⟩
  · exact ⟨21, 31, 34, 15, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 31, 0, by norm_num, by norm_num⟩
  · exact ⟨21, 16, 40, 12, by norm_num, by norm_num⟩
  · exact ⟨18, 31, 34, 18, by norm_num, by norm_num⟩
  · exact ⟨23, 31, 35, 14, by norm_num, by norm_num⟩
  · exact ⟨9, 1, 39, 8, by norm_num, by norm_num⟩

theorem small_83_3 (k : ℕ) (hlo : 180 ≤ k) (hhi : k < 240) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨5, 20, 37, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 31, 31, 7, by norm_num, by norm_num⟩
  · exact ⟨13, 28, 34, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 39, 0, by norm_num, by norm_num⟩
  · exact ⟨22, 19, 40, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 12, 39, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 24, 36, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 16, 39, 0, by norm_num, by norm_num⟩
  · exact ⟨24, 25, 39, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 4, 40, 1, by norm_num, by norm_num⟩
  · exact ⟨14, 8, 40, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 40, 9, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 40, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 7, 40, 0, by norm_num, by norm_num⟩
  · exact ⟨10, 4, 40, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 16, 39, 3, by norm_num, by norm_num⟩
  · exact ⟨9, 7, 40, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 40, 6, by norm_num, by norm_num⟩
  · exact ⟨24, 16, 42, 5, by norm_num, by norm_num⟩
  · exact ⟨36, 15, 52, 32, by norm_num, by norm_num⟩
  · exact ⟨8, 22, 38, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 27, 37, 6, by norm_num, by norm_num⟩
  · exact ⟨20, 30, 36, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 28, 37, 15, by norm_num, by norm_num⟩
  · exact ⟨5, 30, 34, 0, by norm_num, by norm_num⟩
  · exact ⟨35, 23, 46, 5, by norm_num, by norm_num⟩
  · exact ⟨23, 27, 39, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 15, 40, 2, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 43, 16, by norm_num, by norm_num⟩
  · exact ⟨14, 33, 33, 11, by norm_num, by norm_num⟩
  · exact ⟨17, 19, 41, 14, by norm_num, by norm_num⟩
  · exact ⟨5, 21, 39, 2, by norm_num, by norm_num⟩
  · exact ⟨20, 2, 43, 14, by norm_num, by norm_num⟩
  · exact ⟨0, 31, 34, 0, by norm_num, by norm_num⟩
  · exact ⟨25, 34, 37, 17, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 39, 2, by norm_num, by norm_num⟩
  · exact ⟨32, 7, 47, 11, by norm_num, by norm_num⟩
  · exact ⟨7, 19, 40, 5, by norm_num, by norm_num⟩
  · exact ⟨21, 13, 43, 12, by norm_num, by norm_num⟩
  · exact ⟨26, 35, 37, 17, by norm_num, by norm_num⟩
  · exact ⟨8, 20, 40, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 24, 39, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 30, 37, 9, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 44, 17, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 42, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 28, 39, 15, by norm_num, by norm_num⟩
  · exact ⟨44, 19, 54, 18, by norm_num, by norm_num⟩
  · exact ⟨17, 34, 34, 4, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 42, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 42, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 25, 39, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 42, 3, by norm_num, by norm_num⟩
  · exact ⟨14, 6, 43, 12, by norm_num, by norm_num⟩
  · exact ⟨20, 30, 39, 14, by norm_num, by norm_num⟩
  · exact ⟨13, 34, 34, 8, by norm_num, by norm_num⟩
  · exact ⟨6, 31, 36, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 0, 43, 6, by norm_num, by norm_num⟩
  · exact ⟨26, 37, 37, 19, by norm_num, by norm_num⟩
  · exact ⟨23, 34, 39, 21, by norm_num, by norm_num⟩
  · exact ⟨11, 7, 43, 10, by norm_num, by norm_num⟩

theorem small_83_4 (k : ℕ) (hlo : 240 ≤ k) (hhi : k < 300) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨6, 16, 42, 5, by norm_num, by norm_num⟩
  · exact ⟨9, 25, 40, 9, by norm_num, by norm_num⟩
  · exact ⟨8, 2, 43, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 43, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 43, 6, by norm_num, by norm_num⟩
  · exact ⟨21, 7, 45, 14, by norm_num, by norm_num⟩
  · exact ⟨5, 18, 42, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 43, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 31, 37, 1, by norm_num, by norm_num⟩
  · exact ⟨8, 28, 39, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 43, 3, by norm_num, by norm_num⟩
  · exact ⟨14, 31, 38, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 14, 43, 2, by norm_num, by norm_num⟩
  · exact ⟨24, 34, 39, 14, by norm_num, by norm_num⟩
  · exact ⟨14, 18, 43, 6, by norm_num, by norm_num⟩
  · exact ⟨11, 25, 41, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 16, 43, 4, by norm_num, by norm_num⟩
  · exact ⟨17, 29, 40, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 40, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 22, 42, 2, by norm_num, by norm_num⟩
  · exact ⟨18, 22, 43, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 31, 38, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 19, 43, 4, by norm_num, by norm_num⟩
  · exact ⟨8, 30, 39, 8, by norm_num, by norm_num⟩
  · exact ⟨6, 34, 36, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 28, 40, 1, by norm_num, by norm_num⟩
  · exact ⟨21, 28, 42, 8, by norm_num, by norm_num⟩
  · exact ⟨18, 0, 46, 17, by norm_num, by norm_num⟩
  · exact ⟨12, 21, 43, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 45, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 31, 39, 6, by norm_num, by norm_num⟩
  · exact ⟨17, 36, 36, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 28, 41, 11, by norm_num, by norm_num⟩
  · exact ⟨17, 31, 40, 7, by norm_num, by norm_num⟩
  · exact ⟨9, 25, 42, 5, by norm_num, by norm_num⟩
  · exact ⟨16, 31, 40, 8, by norm_num, by norm_num⟩
  · exact ⟨23, 7, 48, 21, by norm_num, by norm_num⟩
  · exact ⟨5, 34, 37, 1, by norm_num, by norm_num⟩
  · exact ⟨0, 22, 43, 0, by norm_num, by norm_num⟩
  · exact ⟨33, 36, 46, 26, by norm_num, by norm_num⟩
  · exact ⟨22, 28, 43, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 45, 5, by norm_num, by norm_num⟩
  · exact ⟨23, 24, 45, 11, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 45, 6, by norm_num, by norm_num⟩
  · exact ⟨18, 37, 37, 15, by norm_num, by norm_num⟩
  · exact ⟨13, 25, 43, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 27, 42, 8, by norm_num, by norm_num⟩
  · exact ⟨15, 27, 43, 14, by norm_num, by norm_num⟩
  · exact ⟨5, 35, 37, 2, by norm_num, by norm_num⟩
  · exact ⟨4, 31, 40, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 34, 38, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 15, 45, 2, by norm_num, by norm_num⟩
  · exact ⟨13, 4, 46, 8, by norm_num, by norm_num⟩
  · exact ⟨13, 1, 46, 5, by norm_num, by norm_num⟩
  · exact ⟨29, 21, 48, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 46, 7, by norm_num, by norm_num⟩
  · exact ⟨45, 46, 51, 35, by norm_num, by norm_num⟩
  · exact ⟨9, 6, 46, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 32, 40, 2, by norm_num, by norm_num⟩
  · exact ⟨26, 37, 43, 25, by norm_num, by norm_num⟩

theorem small_83_5 (k : ℕ) (hlo : 300 ≤ k) (hhi : k < 360) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨3, 1, 46, 3, by norm_num, by norm_num⟩
  · exact ⟨4, 7, 46, 2, by norm_num, by norm_num⟩
  · exact ⟨13, 28, 43, 11, by norm_num, by norm_num⟩
  · exact ⟨17, 18, 46, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 31, 41, 2, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 47, 2, by norm_num, by norm_num⟩
  · exact ⟨13, 16, 46, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 37, 37, 3, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 48, 14, by norm_num, by norm_num⟩
  · exact ⟨8, 15, 46, 0, by norm_num, by norm_num⟩
  · exact ⟨32, 27, 52, 30, by norm_num, by norm_num⟩
  · exact ⟨12, 34, 40, 9, by norm_num, by norm_num⟩
  · exact ⟨26, 38, 40, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 9, 48, 17, by norm_num, by norm_num⟩
  · exact ⟨11, 31, 42, 9, by norm_num, by norm_num⟩
  · exact ⟨12, 31, 42, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 19, 46, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 34, 40, 1, by norm_num, by norm_num⟩
  · exact ⟨5, 34, 40, 4, by norm_num, by norm_num⟩
  · exact ⟨9, 19, 46, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 29, 43, 2, by norm_num, by norm_num⟩
  · exact ⟨32, 7, 52, 16, by norm_num, by norm_num⟩
  · exact ⟨30, 4, 52, 21, by norm_num, by norm_num⟩
  · exact ⟨23, 36, 43, 21, by norm_num, by norm_num⟩
  · exact ⟨17, 37, 39, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 47, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 31, 43, 6, by norm_num, by norm_num⟩
  · exact ⟨17, 32, 43, 11, by norm_num, by norm_num⟩
  · exact ⟨5, 30, 43, 3, by norm_num, by norm_num⟩
  · exact ⟨17, 10, 48, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 28, 44, 2, by norm_num, by norm_num⟩
  · exact ⟨26, 23, 49, 17, by norm_num, by norm_num⟩
  · exact ⟨22, 34, 43, 8, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 46, 1, by norm_num, by norm_num⟩
  · exact ⟨17, 30, 45, 17, by norm_num, by norm_num⟩
  · exact ⟨27, 37, 46, 27, by norm_num, by norm_num⟩
  · exact ⟨7, 31, 43, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 31, 43, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 3, 48, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 24, 46, 8, by norm_num, by norm_num⟩
  · exact ⟨19, 13, 49, 14, by norm_num, by norm_num⟩
  · exact ⟨17, 14, 49, 17, by norm_num, by norm_num⟩
  · exact ⟨23, 26, 49, 23, by norm_num, by norm_num⟩
  · exact ⟨14, 22, 47, 8, by norm_num, by norm_num⟩
  · exact ⟨12, 34, 42, 5, by norm_num, by norm_num⟩
  · exact ⟨25, 40, 40, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 48, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 15, 48, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 25, 46, 1, by norm_num, by norm_num⟩
  · exact ⟨15, 6, 49, 11, by norm_num, by norm_num⟩
  · exact ⟨23, 28, 47, 5, by norm_num, by norm_num⟩
  · exact ⟨24, 28, 48, 17, by norm_num, by norm_num⟩
  · exact ⟨32, 17, 55, 29, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 47, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 26, 46, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 33, 43, 5, by norm_num, by norm_num⟩
  · exact ⟨47, 15, 60, 5, by norm_num, by norm_num⟩
  · exact ⟨32, 16, 55, 28, by norm_num, by norm_num⟩
  · exact ⟨24, 25, 49, 15, by norm_num, by norm_num⟩
  · exact ⟨23, 5, 52, 23, by norm_num, by norm_num⟩

theorem small_83_6 (k : ℕ) (hlo : 360 ≤ k) (hhi : k < 417) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 4 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨8, 19, 48, 6, by norm_num, by norm_num⟩
  · exact ⟨9, 7, 49, 6, by norm_num, by norm_num⟩
  · exact ⟨17, 13, 50, 17, by norm_num, by norm_num⟩
  · exact ⟨17, 30, 46, 12, by norm_num, by norm_num⟩
  · exact ⟨11, 12, 49, 3, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 49, 2, by norm_num, by norm_num⟩
  · exact ⟨50, 48, 54, 29, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 49, 7, by norm_num, by norm_num⟩
  · exact ⟨5, 25, 47, 2, by norm_num, by norm_num⟩
  · exact ⟨17, 4, 50, 8, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 50, 5, by norm_num, by norm_num⟩
  · exact ⟨9, 15, 49, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 36, 42, 2, by norm_num, by norm_num⟩
  · exact ⟨23, 31, 47, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 39, 40, 9, by norm_num, by norm_num⟩
  · exact ⟨12, 39, 40, 2, by norm_num, by norm_num⟩
  · exact ⟨18, 1, 51, 17, by norm_num, by norm_num⟩
  · exact ⟨29, 13, 55, 28, by norm_num, by norm_num⟩
  · exact ⟨23, 15, 52, 21, by norm_num, by norm_num⟩
  · exact ⟨21, 1, 51, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 36, 43, 6, by norm_num, by norm_num⟩
  · exact ⟨15, 21, 49, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 34, 44, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 16, 50, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 49, 1, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 50, 2, by norm_num, by norm_num⟩
  · exact ⟨35, 15, 55, 12, by norm_num, by norm_num⟩
  · exact ⟨25, 10, 52, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 31, 46, 1, by norm_num, by norm_num⟩
  · exact ⟨10, 31, 46, 2, by norm_num, by norm_num⟩
  · exact ⟨20, 34, 46, 13, by norm_num, by norm_num⟩
  · exact ⟨15, 24, 49, 11, by norm_num, by norm_num⟩
  · exact ⟨23, 28, 49, 7, by norm_num, by norm_num⟩
  · exact ⟨14, 37, 43, 1, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 51, 0, by norm_num, by norm_num⟩
  · exact ⟨21, 27, 49, 2, by norm_num, by norm_num⟩
  · exact ⟨24, 12, 52, 5, by norm_num, by norm_num⟩
  · exact ⟨17, 10, 51, 3, by norm_num, by norm_num⟩
  · exact ⟨10, 37, 43, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 40, 42, 9, by norm_num, by norm_num⟩
  · exact ⟨5, 23, 49, 2, by norm_num, by norm_num⟩
  · exact ⟨27, 28, 51, 17, by norm_num, by norm_num⟩
  · exact ⟨21, 12, 52, 14, by norm_num, by norm_num⟩
  · exact ⟨11, 4, 51, 9, by norm_num, by norm_num⟩
  · exact ⟨12, 4, 51, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 28, 48, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 51, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 39, 42, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 31, 47, 2, by norm_num, by norm_num⟩
  · exact ⟨17, 10, 52, 16, by norm_num, by norm_num⟩
  · exact ⟨7, 25, 49, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 25, 49, 0, by norm_num, by norm_num⟩
  · exact ⟨20, 22, 51, 12, by norm_num, by norm_num⟩
  · exact ⟨14, 34, 46, 1, by norm_num, by norm_num⟩
  · exact ⟨21, 40, 43, 3, by norm_num, by norm_num⟩
  · exact ⟨18, 31, 48, 2, by norm_num, by norm_num⟩
  · exact ⟨18, 6, 52, 5, by norm_num, by norm_num⟩

theorem small_101_0 (k : ℕ) (hhi : k < 39) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 5 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨3, 4, 4, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 6, 9, 2, by norm_num, by norm_num⟩
  · exact ⟨10, 4, 13, 8, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 13, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 10, 12, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 12, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 13, 3, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 13, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 10, 15, 3, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 16, 6, by norm_num, by norm_num⟩
  · exact ⟨11, 0, 18, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 16, 1, by norm_num, by norm_num⟩
  · exact ⟨21, 15, 22, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 17, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 12, 16, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨35, 26, 40, 32, by norm_num, by norm_num⟩
  · exact ⟨9, 7, 19, 6, by norm_num, by norm_num⟩
  · exact ⟨14, 4, 21, 0, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 22, 10, by norm_num, by norm_num⟩
  · exact ⟨11, 12, 19, 3, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 18, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 19, 7, by norm_num, by norm_num⟩
  · exact ⟨9, 1, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨16, 4, 25, 14, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 21, 3, by norm_num, by norm_num⟩
  · exact ⟨9, 15, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 3, 22, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 2, 25, 14, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 22, 7, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 10, 24, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 24, 9, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 22, 6, by norm_num, by norm_num⟩

theorem small_155_0 (k : ℕ) (hhi : k < 39) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 8 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨5, 4, 6, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 9, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 10, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 10, 0, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 12, 5, by norm_num, by norm_num⟩
  · exact ⟨13, 1, 16, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 13, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 16, 7, by norm_num, by norm_num⟩
  · exact ⟨18, 12, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 14, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 11, 13, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 13, 15, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 16, 3, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 15, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 14, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 6, 19, 9, by norm_num, by norm_num⟩
  · exact ⟨8, 3, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 17, 5, by norm_num, by norm_num⟩
  · exact ⟨13, 16, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 0, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 19, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 19, 4, by norm_num, by norm_num⟩
  · exact ⟨17, 3, 24, 11, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 20, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 4, 22, 9, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 15, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 15, 22, 12, by norm_num, by norm_num⟩
  · exact ⟨15, 10, 25, 15, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨32, 24, 31, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 22, 7, by norm_num, by norm_num⟩
  · exact ⟨14, 13, 23, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 28, 13, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 23, 8, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 19, 2, by norm_num, by norm_num⟩

theorem small_209_0 (k : ℕ) (hhi : k < 39) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 11 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨2, 1, 6, 0, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 10, 5, by norm_num, by norm_num⟩
  · exact ⟨24, 9, 28, 20, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 10, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 12, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 13, 6, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 16, 6, by norm_num, by norm_num⟩
  · exact ⟨9, 7, 15, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 13, 0, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 13, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 13, 6, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 13, 3, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 14, 2, by norm_num, by norm_num⟩
  · exact ⟨7, 10, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 17, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 16, 4, by norm_num, by norm_num⟩
  · exact ⟨8, 9, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 4, 21, 6, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 19, 1, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 19, 4, by norm_num, by norm_num⟩
  · exact ⟨8, 16, 16, 7, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 19, 4, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 20, 2, by norm_num, by norm_num⟩
  · exact ⟨17, 9, 24, 11, by norm_num, by norm_num⟩
  · exact ⟨13, 16, 19, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 15, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 16, 19, 7, by norm_num, by norm_num⟩
  · exact ⟨12, 13, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 17, 19, 8, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 21, 0, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 16, 19, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨11, 14, 22, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 23, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 19, 20, 11, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 23, 8, by norm_num, by norm_num⟩

theorem small_263_0 (k : ℕ) (hhi : k < 39) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 14 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨5, 1, 8, 5, by norm_num, by norm_num⟩
  · exact ⟨9, 7, 10, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 10, 6, by norm_num, by norm_num⟩
  · exact ⟨8, 3, 12, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 12, 0, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 13, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 13, 3, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 13, 1, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 15, 3, by norm_num, by norm_num⟩
  · exact ⟨15, 3, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 19, 11, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 16, 1, by norm_num, by norm_num⟩
  · exact ⟨5, 8, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 0, 19, 9, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 17, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 15, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 18, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 10, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 3, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 15, 16, 6, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨7, 10, 19, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 21, 6, by norm_num, by norm_num⟩
  · exact ⟨26, 7, 30, 12, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 15, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨41, 22, 44, 26, by norm_num, by norm_num⟩
  · exact ⟨11, 7, 22, 1, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨6, 0, 22, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 18, 19, 9, by norm_num, by norm_num⟩
  · exact ⟨0, 16, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨14, 15, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨14, 19, 20, 8, by norm_num, by norm_num⟩
  · exact ⟨12, 7, 24, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨29, 19, 33, 18, by norm_num, by norm_num⟩

theorem small_317_0 (k : ℕ) (hhi : k < 38) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((324 * k + (18 * 17 + 11) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨3, 1, 7, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 9, 3, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 10, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 10, 3, by norm_num, by norm_num⟩
  · exact ⟨11, 12, 12, 8, by norm_num, by norm_num⟩
  · exact ⟨8, 9, 12, 2, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 13, 0, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 13, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 5, 19, 11, by norm_num, by norm_num⟩
  · exact ⟨17, 6, 21, 11, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 16, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 19, 10, by norm_num, by norm_num⟩
  · exact ⟨5, 12, 15, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 11, 16, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 14, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 18, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 3, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 17, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 8, 19, 5, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 21, 8, by norm_num, by norm_num⟩
  · exact ⟨15, 4, 24, 14, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 20, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 9, 22, 6, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 21, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 16, 18, 3, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 25, 10, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨13, 19, 19, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 21, 0, by norm_num, by norm_num⟩
  · exact ⟨14, 16, 22, 7, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 23, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 17, 22, 8, by norm_num, by norm_num⟩

/-- The classes `n ≡ 7 (mod 18)`, split by the residue modulo `324`. -/
theorem class_7 (n : ℕ) (h : n % 18 = 7) :
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  obtain ⟨k, i, hi, rfl⟩ : ∃ k i : ℕ, i < 18 ∧ n = 324 * k + (18 * i + 7) :=
    ⟨n / 324, n % 324 / 18, by omega, by omega⟩
  interval_cases i
  · -- n = 324k + 7
    refine ⟨36 * k + 1297, 6 * k + 198, 36 * k + 1298, 6 * k + 234, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 25: identity of degree two with x - z = n and m - y = 36 n
    refine ⟨136045980 * k ^ 2 + 20994588 * k + 809971, 136045980 * k ^ 2 + 20994912 * k + 809996,
      22674330 * k ^ 2 + 3493293 * k + 134547, 22674330 * k ^ 2 + 3504957 * k + 135447, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 43
    refine ⟨18 * k + 7381, 4 * k + 1600, 18 * k + 7385, 4 * k + 1681, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 61
    refine ⟨12 * k + 436, 2 * k + 54, 12 * k + 437, 2 * k + 90, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 79
    by_cases hk : 4 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      refine ⟨12 * j + 24, 9 * j + 23, 12 * j + 15, 9 * j + 7, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 4 := by omega
      interval_cases k
      · exact ⟨3, 2, 5, 3, by norm_num, by norm_num⟩
      · exact ⟨4, 5, 7, 1, by norm_num, by norm_num⟩
      · exact ⟨1, 6, 8, 0, by norm_num, by norm_num⟩
      · exact ⟨6, 0, 11, 4, by norm_num, by norm_num⟩
  · -- n = 324k + 97
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨18 * j + 31, 12 * j + 17, 18 * j + 35, 12 * j + 26, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨3, 0, 5, 1, by norm_num, by norm_num⟩
  · -- n = 324k + 115
    refine ⟨36 * k + 1309, 6 * k + 200, 36 * k + 1310, 6 * k + 236, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 133
    by_cases hk : 5 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
      refine ⟨4 * j + 15, 3 * j + 17, 4 * j + 6, 3 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 5 := by omega
      interval_cases k
      · exact ⟨0, 2, 5, 0, by norm_num, by norm_num⟩
      · exact ⟨6, 2, 9, 4, by norm_num, by norm_num⟩
      · exact ⟨6, 8, 8, 3, by norm_num, by norm_num⟩
      · exact ⟨7, 8, 10, 4, by norm_num, by norm_num⟩
      · exact ⟨3, 5, 11, 0, by norm_num, by norm_num⟩
  · -- n = 324k + 151
    refine ⟨18 * k + 16, 12 * k + 7, 18 * k + 20, 12 * k + 16, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 169
    refine ⟨36 * k + 1315, 6 * k + 201, 36 * k + 1316, 6 * k + 237, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 187
    by_cases hk : 3 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      refine ⟨12 * j + 16, 9 * j + 17, 12 * j + 7, 9 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 3 := by omega
      interval_cases k
      · exact ⟨1, 4, 5, 1, by norm_num, by norm_num⟩
      · exact ⟨1, 0, 8, 0, by norm_num, by norm_num⟩
      · exact ⟨5, 8, 8, 4, by norm_num, by norm_num⟩
  · -- n = 324k + 205
    refine ⟨18 * k + 19, 12 * k + 9, 18 * k + 23, 12 * k + 18, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 223
    refine ⟨12 * k + 442, 2 * k + 55, 12 * k + 443, 2 * k + 91, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 241
    refine ⟨9 * k + 3661, 4 * k + 1590, 9 * k + 3677, 4 * k + 1671, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 259
    refine ⟨18 * k + 22, 12 * k + 11, 18 * k + 26, 12 * k + 20, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 277
    refine ⟨36 * k + 1327, 6 * k + 203, 36 * k + 1328, 6 * k + 239, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 295
    by_cases hk : 3 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      refine ⟨12 * j + 20, 9 * j + 20, 12 * j + 11, 9 * j + 4, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 3 := by omega
      interval_cases k
      · exact ⟨6, 0, 8, 1, by norm_num, by norm_num⟩
      · exact ⟨12, 11, 14, 12, by norm_num, by norm_num⟩
      · exact ⟨1, 6, 9, 1, by norm_num, by norm_num⟩
  · -- n = 324k + 313
    refine ⟨18 * k + 25, 12 * k + 13, 18 * k + 29, 12 * k + 22, by omega, ?_⟩
    push_cast
    ring

/-- The classes `n ≡ 11 (mod 18)`, split by the residue modulo `324`. -/
theorem class_11 (n : ℕ) (h : n % 18 = 11) :
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  obtain ⟨k, i, hi, rfl⟩ : ∃ k i : ℕ, i < 18 ∧ n = 324 * k + (18 * i + 11) :=
    ⟨n / 324, n % 324 / 18, by omega, by omega⟩
  interval_cases i
  · -- n = 324k + 11
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨18 * j + 11, 12 * j + 11, 18 * j + 7, 12 * j + 2, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨2, 0, 3, 2, by norm_num, by norm_num⟩
  · -- n = 324k + 29
    by_cases hk : 2 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      refine ⟨12 * j + 52, 9 * j + 34, 12 * j + 61, 9 * j + 50, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 2 := by omega
      interval_cases k
      · exact ⟨3, 0, 4, 2, by norm_num, by norm_num⟩
      · exact ⟨3, 4, 7, 3, by norm_num, by norm_num⟩
  · -- n = 324k + 47
    by_cases hk : 39 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 39 := ⟨k - 39, by omega⟩
      refine ⟨36 * j + 113, 6 * j + 37, 36 * j + 112, 6 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 39 := by omega
      have hlt : k < 39 := hk'
      exact small_47_0 k hlt
  · -- n = 324k + 65
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨18 * j + 14, 12 * j + 13, 18 * j + 10, 12 * j + 4, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨0, 1, 4, 0, by norm_num, by norm_num⟩
  · -- n = 324k + 83
    by_cases hk : 417 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 417 := ⟨k - 417, by omega⟩
      refine ⟨9 * j + 101, 4 * j + 82, 9 * j + 85, 4 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 417 := by omega
      by_cases hlt : k < 60
      · exact small_83_0 k hlt
      by_cases hlt : k < 120
      · exact small_83_1 k (by omega) hlt
      by_cases hlt : k < 180
      · exact small_83_2 k (by omega) hlt
      by_cases hlt : k < 240
      · exact small_83_3 k (by omega) hlt
      by_cases hlt : k < 300
      · exact small_83_4 k (by omega) hlt
      by_cases hlt : k < 360
      · exact small_83_5 k (by omega) hlt
      have hlt : k < 417 := hk'
      exact small_83_6 k (by omega) hlt
  · -- n = 324k + 101
    by_cases hk : 39 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 39 := ⟨k - 39, by omega⟩
      refine ⟨36 * j + 119, 6 * j + 38, 36 * j + 118, 6 * j + 2, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 39 := by omega
      have hlt : k < 39 := hk'
      exact small_101_0 k hlt
  · -- n = 324k + 119
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨18 * j + 17, 12 * j + 15, 18 * j + 13, 12 * j + 6, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨2, 4, 4, 1, by norm_num, by norm_num⟩
  · -- n = 324k + 137
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨12 * j + 44, 9 * j + 28, 12 * j + 53, 9 * j + 44, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨11, 0, 13, 9, by norm_num, by norm_num⟩
  · -- n = 324k + 155
    by_cases hk : 39 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 39 := ⟨k - 39, by omega⟩
      refine ⟨36 * j + 125, 6 * j + 39, 36 * j + 124, 6 * j + 3, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 39 := by omega
      have hlt : k < 39 := hk'
      exact small_155_0 k hlt
  · -- n = 324k + 173
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨18 * j + 20, 12 * j + 17, 18 * j + 16, 12 * j + 8, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨2, 4, 5, 2, by norm_num, by norm_num⟩
  · -- n = 324k + 191
    by_cases hk : 8 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
      refine ⟨4 * j + 41, 3 * j + 25, 4 * j + 50, 3 * j + 41, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 8 := by omega
      interval_cases k
      · exact ⟨5, 0, 7, 3, by norm_num, by norm_num⟩
      · exact ⟨8, 3, 10, 0, by norm_num, by norm_num⟩
      · exact ⟨2, 7, 8, 2, by norm_num, by norm_num⟩
      · exact ⟨14, 3, 16, 6, by norm_num, by norm_num⟩
      · exact ⟨8, 10, 10, 1, by norm_num, by norm_num⟩
      · exact ⟨5, 10, 10, 4, by norm_num, by norm_num⟩
      · exact ⟨5, 4, 13, 1, by norm_num, by norm_num⟩
      · exact ⟨5, 8, 13, 5, by norm_num, by norm_num⟩
  · -- n = 324k + 209
    by_cases hk : 39 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 39 := ⟨k - 39, by omega⟩
      refine ⟨36 * j + 131, 6 * j + 40, 36 * j + 130, 6 * j + 4, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 39 := by omega
      have hlt : k < 39 := hk'
      exact small_209_0 k hlt
  · -- n = 324k + 227
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨6 * j + 8, 4 * j + 10, 6 * j + 4, 4 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨2, 3, 6, 2, by norm_num, by norm_num⟩
  · -- n = 324k + 245
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨12 * j + 48, 9 * j + 31, 12 * j + 57, 9 * j + 47, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨3, 4, 6, 2, by norm_num, by norm_num⟩
  · -- n = 324k + 263
    by_cases hk : 39 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 39 := ⟨k - 39, by omega⟩
      refine ⟨36 * j + 137, 6 * j + 41, 36 * j + 136, 6 * j + 5, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 39 := by omega
      have hlt : k < 39 := hk'
      exact small_263_0 k hlt
  · -- n = 324k + 281
    refine ⟨18 * k + 8, 12 * k + 9, 18 * k + 4, 12 * k, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 299: identity of degree two with x - z = n and m - y = 36 n
    refine ⟨136045980 * k ^ 2 + 251097048 * k + 115861064, 136045980 * k ^ 2 + 251097372 * k + 115861363,
      22674330 * k ^ 2 + 41843703 * k + 19304820, 22674330 * k ^ 2 + 41855367 * k + 19315584, by omega, ?_⟩
    push_cast
    ring
  · -- n = 324k + 317
    by_cases hk : 38 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 38 := ⟨k - 38, by omega⟩
      refine ⟨36 * j + 107, 6 * j + 36, 36 * j + 106, 6 * j, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 38 := by omega
      have hlt : k < 38 := hk'
      exact small_317_0 k hlt

/-- The two subtracted cubes can be listed in either order. -/
theorem order_sub {n : ℕ} (h : ∃ x y z m : ℕ, (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3)) :
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  obtain ⟨x, y, z, m, h⟩ := h
  rcases le_total z m with hz | hz
  · exact ⟨m, x, y, z, hz, h⟩
  · exact ⟨z, x, y, m, hz, by rw [h]; ring⟩

/-- `n ≡ 38 (mod 108)` and `83 ∣ n`: the identity of degree two with `x - z = n / 166` and `m - y = 9 n / 166`. -/
theorem c38_i35 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 35) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨29484 * j ^ 2 + 25143 * j + 5371, 9828 * j ^ 2 + 8129 * j + 1682,
    29484 * j ^ 2 + 25089 * j + 5348, 9828 * j ^ 2 + 8615 * j + 1889, ?_⟩
  push_cast
  ring

theorem c38_i45 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 45) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 7559493506236456646490055233187680469420900308530507709980715101617456889950092226267049334816119875385168547878431557420992751890041888549815910786488086169545610315303165857593206804315370939557060615321208691288329816102339242857721353971113798302757589318476872935024689413143967944320771968326920688769510821528967113202212872061760123113588,
    72 * j + 90713922074837479757880662798252165633050803702366092519768581219409482679401106715204592017793438504622022574541178689051913022680502662597790929437857034034547323783637990291118481651784451274684727383854504295459957793228070916993444547157498230152436694744705509763867485281824088517502421818673006065702473509002659841659445692145290041855787,
    54 * j + 68035441556128109818410497098689124224788102776774569389826435914557112009550830036403444013345078878466516930905884016788934767010376996948343197078392775525910492837728492718338861238838338456013545537890878221594968344921053187686873788503699011412918338026849389136996317990845501535331043894481210566871549829851066229714871725679111990567936,
    60 * j + 75594935062364566464900552331876804694209003085305077099807151016174568899500922262670493348161198753851685478784315574209927518900418885498159107864880861695456103153031658575932068043153709395570606153212086912883298161023392430872769592758512390158072562523812697588352408127373270901028549584042617382333301598999756197052577827609754549143441, ?_⟩
  push_cast
  ring

theorem c38_i55 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 55) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 18592265873197070583597226439386489843641355360396717002172588232188033161001649621605515709744453,
    96 * j + 148738126985576564668777811515091918749130842883173736017380705876314472065786318254556191296609737,
    54 * j + 83665196429386817626187518977239204296386099121785226509776647056410434371047002477361423662786289,
    90 * j + 139441994048978029376979198295398673827310165202975377516294411758648941321913319426606807635935027, ?_⟩
  push_cast
  ring

theorem c38_i65 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 65) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 20927254603537612108826995519351442484563127045422270375564376383555115610042305283819377659488157576991635153186608424034408910901501986265987192069579989544109615373731830236611291238455311265849235733513067030494953193608185213239894226947075537407732676419501728746651095904012133583969108312048253361338661311108054476820977286675513221010978333724869326798294700828779542917105511337827906678762836339902858304110,
    72 * j + 251127055242451345305923946232217309814757524545067244506772516602661387320507663405832531913857890923899621838239301088412906930818023835191846304834959874529315384484781962839335494861463735190190828802156804365939438323298222558878730723364906448892792117034020744959813150851937853910309546260959772052314540706100319145353271963009975138133009351284487607906159422723947643962566832251837570043212581114536775950151,
    54 * j + 188345291431838508979442959674162982361068143408800433380079387451996040490380747554374398935393418192924716378679475816309680198113517876393884728626219905896986538363586472129501621146097801392643121601617603274454578742473666919159048042523679836669594087775515558719859863138871656706656491594759260484046031526672349691498246936837410243024976397740741223920540817753985375707993768388080414047044336811486101864234,
    60 * j + 209272546035376121088269955193514424845631270454222703755643763835551156100423052838193776594881575769916351531866084240344089109015019862659871920695799895441096153737318302366112912384553112658492357335130670304949531936081852132398942269470755374077326764195017287466510959043344589034293679507147553296869039693290936863963341380762817034271412367016910457277214453350044248411792341161679244550907832351028243441229, ?_⟩
  push_cast
  ring

theorem c38_i75 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 75) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 36597009080747583124562130310906599150225215495801029809371579690,
    72 * j + 439164108968970997494745563730879189802703040514795047926772689511,
    54 * j + 329373081726728248121059172798159392352027289788901225625909994054,
    60 * j + 365970090807475831245621303109065991502252525767252886555659293509, ?_⟩
  push_cast
  ring

theorem c38_i2 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 2) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 5247752457391177996643518305556124993109791378952853391756636786728867759273310849339164475212772949514923243791398891577692389322693633733217761679008733219014788809812099646706504255796951848920190836850140080902451526664011667035262962099732895476153150326608403490217334648417350347857,
    96 * j + 41982019659129423973148146444448999944878331031622827134053094293830942074186486794713315801702183596119385950331191132621539114581549069865742093432069865752118310478496797173652034046375614921061913219591824069997216349977263871223761341035422388057925659542026687793700163548644057095689,
    54 * j + 23614886058260300984895832375002562468994061205287840262904865540279904916729898822026240138457478272817154597061295012099615751952121351799479927555539299485566549644154448410179269151086283386031151062709402642038745632277458742942429625885659401506234384999166883938840444314001609055527,
    90 * j + 39358143430433834974826387291670937448323435342146400438174775900466508194549831370043733564095797121361924328435491686832692919920202252999133212592565499142610916073590747350298781918477138990751143606593092925501150202161606397880387357585460672901015983373923324844897934300499634152845, ?_⟩
  push_cast
  ring

theorem c38_i12 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 12) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 51469728926160185719594767584191217794269184787201119237006395551769111089377302972049105232240339379561967276226178490083227032185558275557344593243853552309386395468423,
    96 * j + 411757831409281485756758140673529742354153478297608953896051164414152888715018423776392841857922715036495738209835839847748627236279856855080740830347777265974954680825647,
    54 * j + 231613780167720835738176454128860480074211331542405036566528779982960999902197863374220973545081527208028852743034040935223198879578508029326702790750745501055032864800954,
    90 * j + 386022966946201392896960756881434133457018885904008394277547966638268333170329772290368289241802545346714754571720543996581788317202339722788604910627537816503859030330498, ?_⟩
  push_cast
  ring

theorem c38_i22 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 22) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 668673859944490791253155139639859156047562125799648081992958105765228213017407177613386640313425000230959839381670380218515190517437568720758078579596256499993339,
    72 * j + 8024086319333889495037861675678309872570745509595776983915497269182738556208886131360639683761100002771518192916650828247595317504004025226344685587100929938713599,
    54 * j + 6018064739500417121278396256758732404428059132196832737936622951887053917156664598520479762820825002078638642093894114407642352014967450751730519007516543914753095,
    60 * j + 6686738599444907912531551396398591560475621257996480819929581057652282130174071776133866403134250002309598496097739663808532103978816536904242207635132901105797509, ?_⟩
  push_cast
  ring

theorem c38_i32 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 32) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨60 * j + 228667284709043951302442885193837081940196718197258125054802501323290519351753543367338771551199299877262205347627343225631987713007917266409963464789182992147886921441465405069022697824273448754299318402459175973822143278928065947536025341125387159310977604910755,
    162 * j + 617401668714418668516595790023360121238531139132596937647966753572884402249734567091814683188238109668607954438593826709206366825121376619306901354930794078799294687891956593784399034506670053987807091608701809906118859822073555111454750223658339205834070177314972,
    114 * j + 434467840947183507474641481868290455686373764574790437604124752514251986768331732397943665947278669766798190160491952128700776654715042806178930583099447685080985150738784269675788262797481766882667346316906452153666457167163244608739791929997383451664917178907752,
    144 * j + 548801483301705483125862924465208996656472123673419500131526003175897246444208504081613051722878319705429292834305623741516770511219001439383912315494039181154928611459516972261752783103991139562323593060045673249078597397289057234807379445191688491203298295430541, ?_⟩
  push_cast
  ring

theorem c38_i42 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 42) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 10103375755521041938828556190351429393702443193461519593061439267858007530182152419714544404034086561753884820341832366321394892990587212592917008107367128772500605193970481713634489908669472620840868017579885539458292568091183959765692389876735617113028459053934564038534171088775352556371117925568597471708810693425786308448293636102835126775806012971635,
    72 * j + 121240509066252503265942674284217152724429318321538235116737271214296090362185829036574532848409038741046617844101988395856738715887046551115004097288405545270007262327645780563613878904033671450090416210958626473499510817094207517188311653485496855899938862385961829553707610380028296034004783211715592251912271876174567278005998248742544977129005433533631,
    54 * j + 90930381799689377449457005713162864543321988741153676337552953410722067771639371777430899636306779055784963383076491296892554036915284913336253072966304158952505446745734335422710409178025253587567812158218969855124633112820655637891233675995225022095323169695671695827715646259956282176696014548821326004481058532892044778812630591068413700749677061412479,
    60 * j + 101033757555210419388285561903514293937024431934615195930614392678580075301821524197145444040340865617538848203418323663213948929905872125929170081073671287725006051939704817136344899086694726208408680175798855394582925680911839597656926427361750560769830478972830306577274627187563911251406827219580864753841102196983078472574889635784878020726287464674037, ?_⟩
  push_cast
  ring

theorem c38_i52 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 52) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 5124523220405531060186443724146747432530421717996037265606603286631954325302003170960608797390850001310552382759887053103281955180314753259992852743602161935900239934209040896493129197464982514680844674564012972940856988541648971775105026322867843933306978032901965268555166997176712786729605120792339130803,
    72 * j + 61494278644866372722237324689760969190365060615952447187279239439583451903624038051527305568690200015726628593118644637239383462163777039119914232923225943230802879210508490757917550369579790176170136095005408176245794812126933834266671373769359163617652602472081762560726559764278890691766485476791314980407,
    54 * j + 46120708983649779541677993517320726892773795461964335390459429579687588927718028538645479176517650011794971444838983477929537596622832779339935674692419457423102159407881368068438162777184842632127602071248942670174182283277956282039008301390528006292811577198697918831604187193087618083841694600354469106431,
    60 * j + 51245232204055310601864437241467474325304217179960372656066032866319543253020031709606087973908500013105523827598870531032819551803147532599928527436021619359002399342090408964931291974649825146808446745841784340682265449893056622610161104364778188951575439809181443486532406104132399076099262511500296986885, ?_⟩
  push_cast
  ring

theorem c38_i62 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 62) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 10614492101470539001740883282142481015293640937592126543346366761275848086560878216283718336924877646762591447363738272652571582818822984518754589542683355130673703021222310422664866928803836196597280683150828306414105714700369930476103854383710068981745984526040888245380667910728093819917177612059815470278166623812506633819180426849003010451566496432452216311106173900,
    72 * j + 127373905217646468020890599385709772183523691251105518520156401135310177038730538595404620043098531761151097368364859271830858993825875814225055074512200261568084436254667725071978403145646034359167368197809939676969268576404439165713246252604521130211773985338474463810147223541327079847125398542585898895334570642172559758812944118999586402901311601454678715523004808311,
    54 * j + 95530428913234851015667949539282329137642768438329138890117300851482632779047903946553465032323898820863323026273644453873144245369406860668791305884150196176063327191000793803983802359234525769375526148357454757726951432303329374284934689453390841140591424522325541068350096391647159949794276690922805620846344291941333616728021772393243175216950710368027656772343047864,
    60 * j + 106144921014705390017408832821424810152936409375921265433463667612758480865608782162837183369248776467625914473637382726525715828188229845187545895426833551306737030212223104226648669288038361965972806831508283064141057147003699304761038543837100946870892944869579948503702230501384076358726381557796820011099024514494130889479133699989367478356674295660959470530640116937, ?_⟩
  push_cast
  ring

theorem c38_i72 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 72) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 65279750,
    72 * j + 783412411,
    54 * j + 587558114,
    60 * j + 652844597, ?_⟩
  push_cast
  ring

theorem c38_i82 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 82) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 553856835919477100300810170570314925839142224933132327981368353368293814855177185773004298232982185463714830361293668463463150961158042928882240413565054102937209511990741124718048450743013187802037798557314050704445267153799911328800395732352387257945541130233892712755064961803254725289296917367393523196834582142398686674770860952101101,
    96 * j + 4430854687355816802406481364562519406713137799465058623850946826946350518841417486184034385863857483709718642890349347707705207689264343431057923308520432823497676095925928997744387605944105502416302388458512405635562137230405121705519416032982349173992434673392369945139595019605699294133743171940784534650312403052779546352678626502669021,
    54 * j + 2492355761637646951353645767566417166276140012199095475916157590157322166848297335978519342048419834586716736625821508085584179325211193179970081861042743463217442803958335061231218028343559345109170093507913228170003702192103185853290404409852650007582386393436947644223210515396857136891563353945357826432756676962152990869439328323162805,
    90 * j + 4153926269396078252256076279277361943793566686998492459860262650262203611413828893297532236747366390977861227709702513475973632208685321966616803101737905772029071339930558435385363380572598908515283489179855380283339503653504678879162885911888116830931876191293286744998562369418340489383016924518828582320951211893985628233601005485846607, ?_⟩
  push_cast
  ring

theorem c38_i9 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 9) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨60 * j + 3262834173761837769540299623817585045403217783638166343443147021564273328361555308266712372108184455518120363664185971831530707242921123626136635830805919268407330337044991468821927876036373197151915320447850626284755728563891069607279690125520797842187544965846386782481404384661085411361983231145988292430224264237522924672210201237280145601095359,
    162 * j + 8809652269156961977758808984307479622588688015823049127296496958223537986576199332320123404692098029898924981893302123945132909555887033790568916743175982024699791910021476965819205265298207632310171365209196690968840467122505887941776119058978254399160841803243681820205885020135286799675892381053764492337688715374589696224299924797256975181106078,
    114 * j + 6199384930147491762126569285253411586266113788912516052541979340972119323886955085706753507005550465484428690961953346479908343761550134889659608078531246609973927640385483790761662964469109074588639108850916189941035884271393032255706280154327031195465966183932139717649894706185835796792846925901736552250431462157736861388209315701751214359060154,
    144 * j + 7830802017028410646896719097162204108967722680731599224263552851754255988067732739840109693059642693243488872794046332395673697383010696702727925993934206244177592808907979525172626902487295673164596769074841503083413748553338567058980542831311057256326031907551701887337879564603551901836295362243517793046513441133481204954152955438535001881102693, ?_⟩
  push_cast
  ring

theorem c38_i19 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 19) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 1895630906945577604084008991102335458885577555300709501817659130157967319976177153937245892671464775690972451105029082321984832068839437394056610032032735982395388162993555953523316087535122592501301500357244590778243,
    96 * j + 15165047255564620832672071928818683671084620442405676014541273041263738559809417231497967141371718205527779608840232658575878656550715499152452972627071561802852858660771973276039820242912034843052837639497577261240047,
    54 * j + 8530339081255099218378040459960509564985098998853192758179466085710852939892797192717606517021591490609376029972630870448931744309777468273254792070296201636205760744426637799486690590636617111222046937536103355606184,
    90 * j + 14217231802091832030630067433267515941641831664755321263632443476184754899821328654529344195035985817682293383287718117414886240516295780455424663444286481924121096664493518758763845816418024107477981510099486157495396, ?_⟩
  push_cast
  ring

theorem c38_i29 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 29) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 7195483560098643939901482115381433328880987921381935273228261061887352846494085624832191253292150183384016940529688818167954540777969953178560249023123557949641646573986722325310967922550283941187098212940360407247289688156536172333677881513044400888964706729532005269848753607308156821369689676491385511683085682415050792358239751,
    72 * j + 86345802721183727278817785384577199946571855056583223278739132742648234157929027497986295039505802200608203286356265818015454489335639438142722988277482695395699758887840667903731615070603407294245178555284324886967476284445665916306027455682315812299269729615428302307241808492977777723237504673928933743532817580761304546770977243,
    54 * j + 64759352040887795459113339038432899959928891292437417459054349556986175618446770623489721279629351650456152464767199363511590867001729578607042241208112021546774819165880500927798711302952555470683883916463243665225607212761650496335824411780723950002614756454330525813361200271449002131199939914605952710866699466968050630623808403,
    60 * j + 71954835600986439399014821153814333288809879213819352732282610618873528464940856248321912532921501833840169405296888181679545407779699531785602490231235579496416465739867223253109679225502839411870982129403604072472896904146387379171998541455278814217720104985504349466304119546087389763403752296391756750002061604876308044468504821, ?_⟩
  push_cast
  ring

theorem c38_i39 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 39) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 339157406898504860897035382681167673052244317649301653507822492115158321323325541560419526087959305940665140724009,
    72 * j + 4069888882782058330764424592174012076626931811791619842093869905381899855889503305398469955941536454442331190786719,
    54 * j + 3052416662086543748073318444130509057470198858843714881570402429036424891916920640738841556340854190558423246270245,
    60 * j + 3391574068985048608970353826811676730522443176493016535078224921151583213241412296190939271180600193104040736661217, ?_⟩
  push_cast
  ring

theorem c38_i49 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 49) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 142485752613480324350830400145808493726305695598291222889911409202802595997920596512642808618789307265732381621791699578039197879184591789588788978452504082098461397976999843989281286811959809270353052479264684785501242407576756176453711020657,
    96 * j + 1139886020907842594806643201166467949810445564786329783119291273622420767983364772101142468950314458125859052974333596624313583033476734316710311827620032656787728269526989022561391967250373304315390922469873538009331712627966402236788809957109,
    54 * j + 641185886760661459578736800656138221768375630192310503004601341412611681990642684306892638784551882695795717298062648101176390456330663053149550403036268369443099090738192713878958408613120476851937679877961886257862903509380183017248155070247,
    90 * j + 1068643144601102432631228001093563702947292716987184171674335569021019469984404473844821064640919804492992862163437746835293984093884438421915917338393780615738494472182327019233234834069691762296953494631510096367306792080577382990785109477389, ?_⟩
  push_cast
  ring

theorem c38_i59 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 59) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 40217258268588078303302419387279294674666378741308819380874874973271150504706466115136065138004737706595623570776651474565374828909324140507318904926460394294483924954396592388330357150522511354955042104720076820111718469464023113731068275107333048359029924091590595503056793508876514187184878589549066693230283534716005422594482707754155128549911586705554165402219240480829944449270366837507397630325101265424771921152953451576081681,
    96 * j + 321738066148704626426419355098234357397331029930470555046998999786169204037651728921088521104037901652764988566213211796522998631274593124058551239411683154355871399635172739106642857204180090839640336837760614560893747755712184909848546200858664386872239392732724764024454348071012113497734742601242991598297922173113811084439734812327285777055825958351621440876446954454518960064917657532962360061799597700987017273281392309313174461,
    54 * j + 180977662208646352364860887242756826035998704335889687213936937379720177271179097518112293121021319679680306068494931635544186730091958632282935072169071774325177662294784665747486607177351301097297689471240345690502733112588104011789807237982998717615634658412157679763755570789944313842461861227409276137632321379680745927839268203495655448050181510664851546098321108197483138461617241748789611272148096484584872436389659917206614615,
    90 * j + 301629437014410587274768145404594710059997840559816145356561562299533628785298495863520488535035532799467176780824886059240311216819931053804891786948452957208629437157974442912477678628918835162162815785400576150837888520980173352983012063304997862692724430686929466272925951316573856404130768270472225550173205238674929951786530303571794169548561730315485912408956833503484619284555578729495267792435562672280003743542603518652183133, ?_⟩
  push_cast
  ring

theorem c38_i69 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 69) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 280921177745835989201117624086405235109276916563146743987145815137833677094443057640064091607086898831054193353233158631964146587049686878068560672610629505275968145419276938100628285805304903556745500585974910072508294037203499844047170504314806256790535154201732706402445548584015949391981,
    96 * j + 2247369421966687913608940992691241880874215332505173951897166521102669416755544461120512732856695190648433546825865269055713172696397495024548485380885036042207745163354215504805026286442439228918990419554538625215821713961968295537072693991255727041340060855736389373785268431784427798177561,
    54 * j + 1264145299856261951405029308388823557991746124534160347942156168120251546924993759380288412231891044739743870089549213843838659641723590951308523026747832773741856654386746221452827286123872066291247306914731880886853618588074021438805301220615209117807820156320705953784735539495747546248165,
    90 * j + 2106908833093769919008382180648039263319576874223600579903593613533752578208322932300480687053151741232906450149248689739731099402872651585514205044579721289569761090644577035754712143539786777101766655769833357083134439310127564090326973088483970706967930164548201903369221875697751239488543, ?_⟩
  push_cast
  ring

theorem c38_i79 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 79) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 241543183652286523248974638365422752162693928968954286948657327765763999831478802022937831,
    72 * j + 2898518203827438278987695660385073025952327147627451443383973635244898153959087928848902003,
    54 * j + 2173888652870578709240771745288804769464245360720588582537978379312128408776996369701894323,
    60 * j + 2415431836522865232489746383654227521626939289689542869486646120787486970590034346104113861, ?_⟩
  push_cast
  ring

theorem c38_i6 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 6) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 26105910283100604802728068378860825891823056692317534142929018713244602300427498360099429332832349268862126271190145015715,
    96 * j + 208847282264804838421824547030886607134584453538540273143432149705956818403419988987138350193430753247828052499874860219723,
    54 * j + 117476596273952721612276307704873716513203755115428903643180584209600710351923743915401303550830267447218335497274824382408,
    90 * j + 195794327123254536020460512841456194188672925192381506071967640349334517253206239631112487907699335845754421198993173428164, ?_⟩
  push_cast
  ring

theorem c38_i16 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 16) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 27382417440270744678567163331950597739726051917681430701,
    72 * j + 328589009283248936142805959983407173289384524422836451683,
    54 * j + 246441756962436702107104469987555379975574624293040049513,
    60 * j + 273824174402707446785671633319505977733895530010698864625, ?_⟩
  push_cast
  ring

theorem c38_i26 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 26) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 2661707331645651313887990539465189110847612400832606051515608389962552566379694551499664347117478414215238633305687797876922336866642740445197348658911678487121035496796091659421955842310753943034607989530648427046287054678633392180690929725,
    96 * j + 21293658653165210511103924315721512886780899206660848412124867119700420531037556411997314776939827313721909066445502383015378694933141923561578789271293427896978627539586126725629296043179270516857651687531810347766620734546698873954716862253,
    54 * j + 11977682992405430912495957427593350998814255803746727231820237754831486548708625481748489562028652863968573849875595090446150515899892332003388068965102553192049914465763464519384462065571699803246856165194647711234886512824845223508497922653,
    90 * j + 19962804987342384854159929045988918331357093006244545386367062924719144247847709136247482603381088106614289749792658484076917526499820553338980114941837588653417643201752854143682871924941460373443119620379998125006285549883808809764186438759, ?_⟩
  push_cast
  ring

theorem c38_i36 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 36) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 500311561636040599717344448794670206469240135353980793870267063000834366710946131481032799427312976368063205978111835888719559546660004093651731280356434,
    72 * j + 6003738739632487196608133385536042477630881624247769526443204756010012400531353577772393593127755716526004709698300020332398072396366312539616578308336819,
    54 * j + 4502804054724365397456100039152031858223161218185827144832403567007509300398515183329295194845816787392148967051791155557966312630402698543067199130987470,
    60 * j + 5003115616360405997173444487946702064692401353539807938702670630008343667109461314810327994273129763773486750713382311635587706615607904278099958780708733, ?_⟩
  push_cast
  ring

theorem c38_i46 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 46) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 702501181445426935441409050429576773067494418442718811390059107056666957068844887109529004776156211711243717363536470945502649060422151396907747637585612749631415827151102953532,
    72 * j + 8430014177345123225296908605154921276809933021312625736680709284680003484826138645314348057313874540534924608362437663579285898901026419850053209693670035455094678205110610643415,
    54 * j + 6322510633008842418972681453866190957607449765984469302510531963510002613619603983985761042985405905401193456271828247420803219757969859151739510520523207603069050426103053649832,
    60 * j + 7025011814454269354414090504295767730674944184427188113900591070566669570688448871095290047761562117112437173635364719852776112904126680185136695913636909024346719928487316899689, ?_⟩
  push_cast
  ring

theorem c38_i56 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 56) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 3649614097112253391795479161886798122570072795393216615318292510407559874297794562896843633548500838431225781987960445407046248552789100770566229694362212286771981995622438835141538433719743220396103741748787982715945168531553914045925594512089913853454498869298937843947571371869737,
    72 * j + 43795369165347040701545749942641577470840873544718599383819510124890718491573534754762123602582010061174709383855525344884554982633469209246794756332346547441263783947469266021698461204639037373175199126972674675502541280933340883795397590618762185669705396325872093217628928491951275,
    54 * j + 32846526874010280526159312456981183103130655158538949537864632593668038868680151066071592701936507545881032037891644008663416236975101906935096067249259910580947837960601949516273845903479232365295138360520062358145231084542064677346555883756686565383160265428904858521262848375574277,
    60 * j + 36496140971122533917954791618867981225700727953932166153182925104075598742977945628968436335485008384312257819879604454070462485527891007705662296943622122867719819956224388351415384337199233033687185708236888902453181717750254023155121520593222328542550500700535868209602225557913369, ?_⟩
  push_cast
  ring

theorem c38_i66 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 66) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 2730694644541239468802659624424893909092817526176726929175196279831224173329925851518108750988598296814528240718396308018571980536937821843691601456212276297671556616909776014847359039975920284201089778707353038882820656510364371512405394020294002468746957466744997878483484,
    72 * j + 32768335734494873625631915493098726909113810314120723150102355357974690079959110218217305011863179561774338888620755696222863766443253862124299217474547315572058679402917312178168310403174871603602326422922853793494836897504999496556845700832905700018543750576886597554555719,
    54 * j + 24576251800871155219223936619824045181835357735590542362576766518481017559969332663662978758897384671330754166465566772167147824832440396593224413105910486679044009552187984133626232760925071369413738994724410812461899536949742579499651335527324048550038604473911895778266120,
    60 * j + 27306946445412394688026596244248939090928175261767269291751962798312241733299258515181087509885982968145282407183963080185719805369378218436916014562122762976715566169097760148473592034622266502804232361069210234927254714043011429362264281362454668725859200781515514876949513, ?_⟩
  push_cast
  ring

theorem c38_i76 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 76) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 13886553,
    72 * j + 166671547,
    54 * j + 125004341,
    60 * j + 138892377, ?_⟩
  push_cast
  ring

theorem c38_i3 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 3) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 1851117155169747485584293863591084495766963677776111900962093306120001277469151010072077745856665288138372252803526870273320276045643847144544511440296873401734978988516484468848842638540733602228643173960031087694362033598817085351147,
    72 * j + 22213405862036969827011526363093013949203564133313342811545119673440015329629812120864932950279983457660467033642322443279843312547726165734534137283562480989787676159310571452946566881773515604992120774737120510515929725503754821726075,
    54 * j + 16660054396527727370258644772319760461902673099985007108658839755080011497222359090648699712709987593245350275231741832459882484410794624300900602962671860738699020662317451605076246612315461413297533722347798524932778341627692617995287,
    60 * j + 18511171551697474855842938635910844957669636777761119009620933061200012774691510100720777458566652881383722528035268702733202760456438471445445114402968734160965396722815251936819784980163746062439938032259337040824331968342964093562877, ?_⟩
  push_cast
  ring

theorem c38_i13 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 13) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 14186426916921616865629966909948250380733821802633588835809509503386893394994224348087210428260591402606286354235049749295378875421378651202200363071643961540466565127108706939370099618914071020123651342489250602765567937693362220117004217672464230596742793736544957187240606489916703420756797669722314353241245405071740331974379243538459829536609085327626394524265380155915042203,
    72 * j + 170237123003059402387559602919379004568805861631603066029714114040642720739930692177046525139127096831275436250820596991544546505056543814426404356859727538485598781525304483272441195426968852241483816109871007233186815252320346641404050612069570767161246657580219710534557000277516330430981578859588700373109150359207256488120200760124777438360975526414017634571807215235137200147,
    54 * j + 127677842252294551790669702189534253426604396223702299522285585530482040554948019132784893854345322623456577188115447743658409878792407860819803267644795653864199086143978362454330896570226639181112862082403255424890111439240259981053037959052178075370927813232953265537555802574069063709041015625770431544243870689515618967664947013773230044974829267031656742067794405276763046791,
    60 * j + 141864269169216168656299669099482503807338218026335888358095095033868933949942243480872104282605914026062863542350497492953788754213786512022003630716439615404665651271087069393700996189140710201236513424892506027655679376933622201170042176724642305967711086134189687656214286379526741250497818877630902129972053712801515382404225805858747773105559142593819696653731575465978650733, ?_⟩
  push_cast
  ring

theorem c38_i23 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 23) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨60 * j + 104881337040157034501591686616575923454982235203740930085223,
    162 * j + 283179610008423993154297553864754993329208098187214814978410,
    114 * j + 199274540376298365553024204571494254564810548364385643836518,
    144 * j + 251715208896376882803820047879782216292698470727969575872917, ?_⟩
  push_cast
  ring

theorem c38_i33 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 33) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 19919551003453622437210900898660562795240688432133916367821615801039317061391177086526992158943386076642185767335518886912519530839361212536159614120615729191880316804246013593273496915313897220372307117038968481680878451634495444271962001148632679601569033444727378536453096050161680658296832578184271901252835974833609783261323232407373557033636301689864901808375285967260648583109950026555934484615061,
    72 * j + 239034612041443469246530810783926753542888261185606996413859389612471804736694125038323905907320632919706229208026226642950234370072334550433915369447388750302563801650952163119281962983766766644467685404467621780170541419613945331263544013783592155218828401336728542474740931271647813331213193768251655139827980458877859364972360673730837698046313482726235642073201358230779485655376964830119050040724063,
    54 * j + 179275959031082601934898108087945065157166195889205247310394542209353853552520593778742929430490474689779671906019669982212675777554250912825436527085541562726922851238214122339461472237825074983350764053350716335127906064710458998447658010337694116414121301002546406855251696581069072032448273452139454363687755697079064231905063792962610885043593653620974563641182798915228798161784185989473765687207793,
    60 * j + 199195510034536224372109008986605627952406884321339163678216158010393170613911770865269921589433860766421857673355188869125195308393612125361596141206157291918803168042460135932734969153138972203723071170389684816808784516344954442719620011486326796015690334447273785396237597761008519657246865855831268085777738105898411555549710930196765203871716918709688577054135641590659739318528738204163241196850489, ?_⟩
  push_cast
  ring

theorem c38_i43 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 43) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨60 * j + 29650997487062001969866373709877262067639466601703555898770008803079409768101657440538758050599831155162167714870667151757743949621277770539974533584918166378198833294087653588011629933180386918579646883142203768156082582681589367871735164848098155920071455359385075280412753892230530206773689525559014769373103543753139046566606679,
    162 * j + 80057693215067405318639209016668607582626559824599600926679023768314406373874475089454646736619544118937852830150801309745908663977449980457931240679279049221136849894036664687631400819587044680165046584483950174021422978202462696407069835922222421187017067487995644705915909162201528524951195420967410554065949417809568909565068594,
    114 * j + 56336895225417803742746110048766797928514986543236756207663016725850878559393149137023640296139679194808118658254267588339713504280427764025951613811344516118577783258766541817222096873042735145301329077970187159496556909354729154887309905665480374239155022473954549085605761567116522625494905152550690265117017440575981166072061806,
    144 * j + 71162393968948804727679296903705428962334719844088534157048021127390583443443977857293019321439594772389202515689601164218585479091066649295938880603803599307677199905810368611227911839632928604591152519541289043574598203299821211030570400914707544335082681634704410240885925768643928207574877872170737126986361430400278539544412085, ?_⟩
  push_cast
  ring

theorem c38_i53 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 53) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 9430164777855299492731011150503317577591371438737,
    96 * j + 75441318222842395941848089204028040728832201908709,
    54 * j + 42435741500348847717289550177265851347280940210167,
    90 * j + 70726235833914746195482583628776256612274013410493, ?_⟩
  push_cast
  ring

theorem c38_i63 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 63) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 180726142675367014097983877709523384616361494614708359219883365707578033751292230,
    72 * j + 2168713712104404169175806532514280615396337935376500388442250205349465318395592031,
    54 * j + 1626535284078303126881854899385710461547253451532375289654799081759707972613158274,
    60 * j + 1807261426753670140979838777095233846163614946147083658328651873134942381010507245, ?_⟩
  push_cast
  ring

theorem c38_i73 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 73) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 986401170339594582439241710464838565332390271415342949423662794898575286043199104597927712037898749713105631987296140523876317925236782531242312007939703235147803164886668891255187746368417584940267800,
    72 * j + 11836814044075134989270900525578062783988683256984115393083953538782903432518389255175132544454784996557267583847553686286515815102842760239068902846430648633270745219881347805833276603104348182283616371,
    54 * j + 8877610533056351241953175394183547087991512442738086544812965154087177574388791941381349408341088747417950687885665264714886861327132040654856965448832246088676917646959356861254533149610258010028790404,
    60 * j + 9864011703395945824392417104648385653323902714153429494236627948985752860431991045979277120378987497131056319872961405238763179252368989639137501205385411732433047854240928471696298334749636570214490025, ?_⟩
  push_cast
  ring

theorem c38_i0 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 0) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 14904099392271676603825689928784838417765047024541421365467018836677898056228041358080543077490397362772117173913294195639640811043224730172477142943351610914522107635224802718859699753404236863877269824571391618107091388954715111010522104956872054417209306865879019401545080754242576664688646891337402634244648208679940361958015919180093641493852654889315397707832304199235300922006133124831062,
    72 * j + 178849192707260119245908279145418061013180564294497056385604226040134776674736496296966516929884768353265406086959530347675689732518696762069725715320219330974265291622697632626316397040850842366527237894856699417285096667456581332126265259482464653006511682390582098635501089803305393221701200254745645855985959863408159641012081035226890141103561972270791340080587828293152101681624347873168955,
    54 * j + 134136894530445089434431209359063545759885423220872792289203169530101082506052372222724887697413576264949054565219647760756767299389022571552294286490164498230698968717023224469737297780638131774895428421142524562963822500592435999094698944611848489754883761792935844072545686235180896008846224361130650727775289500093147962937038327956491809762605056713548062279081142874082841175537535950681522,
    60 * j + 149040993922716766038256899287848384177650470245414213654670188366778980562280413580805430774903973627721171739132941956396408110432247301724771429433516109145221076352248027188596997534042368638772698245713916181070913889547151110105221049568720544172093068658818978530375014273805666238731173103231276969464244190319099436697975804273764373696357670680858753247069070056124278078573718148559573, ?_⟩
  push_cast
  ring

theorem c38_i10 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 10) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 1533264498426318569376649953584580319462849603741232071520228928652387866246131197330845743664966343493536214297806319807032104388345485312569375480563328622247803935120079376552314399964080114920256489904462722398399262215768812105929039644197296688744713208651429249181627001953870040945848454545626319183790523661597025177579338949189732732800459299682475341068365723448825630561795221797942630085561337841115,
    96 * j + 12266115987410548555013199628676642555702796829929856572161831429219102929969049578646765949319730747948289714382450558456256835106763882500555003844506628977982431480960635012418515199712640919362051919235701779187194097726150496847432317153578373509957705669211433993453024203203409917931279399333874507425303317710855803867706291212860571619244976487797348698110064520038138961731163746483045386701704315618083,
    54 * j + 6899690242918433562194924791130611437582823216835544321841030178935745398107590387988805846492348545720912964340128439131644469747554683906562189662534978800115117708040357194485414799838360517141154204570082250792796679970959654476680678398887835099351209438931431621317326542411852951212620925771641727095660687915970547237837721560437791886539868707106353070139603671546686379501863433258782707415422416994468,
    90 * j + 11499483738197389270324874651884352395971372028059240536401716964892908996845983979981343077487247576201521607233547398552740782912591139844270316104224964666858529513400595324142357999730600861901923674283470417987994466618266090794467797331479725165585349064885719368862210018189014800470971666934006219034952425366363820287014544266193796100658606456885495863996187033903454577714551830635066623179241486102408, ?_⟩
  push_cast
  ring

theorem c38_i20 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 20) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 356314929167331015577954129381217898284854669685071367047521114081259297706275983175516277466507110199685360145239268745181382476,
    72 * j + 4275779150007972186935449552574614779418256036220856404570253368975111572475311798107170927783256233691140838393809585277532985823,
    54 * j + 3206834362505979140201587164430961084563692027165642303427690026731333679356483848580357168938939673517361291845127488816339811448,
    60 * j + 3563149291673310155779541293812178982848546696850713670475211140812592977062759831755991991942012912068177014493984929545864066137, ?_⟩
  push_cast
  ring

theorem c38_i30 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 30) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 128710642855189113251374784518460137551435725689592861710,
    72 * j + 1544527714262269359016497414221521651312036154075920453651,
    54 * j + 1158395785696702019262373060666141238469052051167007481834,
    60 * j + 1287106428551891132513747845184601376104914257680945321589, ?_⟩
  push_cast
  ring

theorem c38_i40 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 40) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 79291292998029554156496972345293366758287291803143169400313777698376846529829580554292167968691366627739224004571660035641806394655369583173450383700355676621797108520328673109281481217659626911330997854917585890696020161178069303219506949887441269833784304395000146445465961890145163181357154841428197315837727961463190540081977523487016315445270404583445126612156510167706212063769207803115433567929991289491279641686429184066025421562734006973124099993131758217837111297479074041,
    96 * j + 634330343984236433251975778762346934066298334425145355202510221587014772238636644434337343749530933021913792036573280285134451157242956665387603069602845412974376868162629384874251849741277015290647982839340687125568161289424554425756055599099530158670274435160001171563727695121161305450857238731425578526701823691705527527112105597968597139653165177909721107558003923757030475176794511850968133055622957017722106654909439546421215979982553652101399534510072612762495327865692257081,
    54 * j + 356810818491132993704236375553820150412292813114144262301411999642695809384233112494314755859111149824826508020572470160388128775949163124280526726651600544798086988341479028991766665479468321100989490347129136508132090725301311864487781274493485714252029369777500659004596828505653234316107196786426887921269775826584359059310396593381404127899732311924249297895816936254199167629304463432487914581867101873025457146435273094803591183173184321773421560086331107871147710720391126875,
    90 * j + 594684697485221656173727292589700250687154688523573770502353332737826348973721854157191259765185249708044180034287450267313547959915271873800877877752667574663478313902465048319611109132447201834982483911881894180220151208835519774146302124155809523753382282962501098340994714176088723860178661310711479868782959710973932112430599196044511994013835777321591959607717594159468861846848045897905700957244274266576721748276911644182242252110029959565349470522481316277809723602024234809, ?_⟩
  push_cast
  ring

theorem c38_i50 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 50) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 28642171458953423642296397171535250133406172752646287698548125972757935507283155508442192899469363133807929059798224113781532791829116774219705141311638181707111131292853734640269383522666540593744865034299126746610255837792713003269616882485281508995234787847959379974961646220157739381300573381157827230612624918399467931314143001395669428066371670568744981908315598880472293520269411377266459383133794156879,
    96 * j + 229137371671627389138371177372282001067249382021170301588385007782063484058265244067537543195754905070463432478385792910252262334632934193757641130493105453656889050342829877122155068181332324749958920274393013972882046702341704026156935059882252071961878302783675039799695453354790071748539155473347885071353184591757318962816626182160549794574562213565707459848115348280519512114823781480939035752653591863615,
    54 * j + 128889771565290406390333787271908625600327777386908294643466566877410709782774199787989868047612134102135680769092008512016897563231025483988673135902371817682000090817841805881212225851999432671851892654346070359746151270067208514713275971183766790478556545315817209887328568100167394306397301147657549526797493023876590741225058929782010147707815953216772817635187773813761434734401774604097472689026690464126,
    90 * j + 214816285942150677317222978786514376000546295644847157739110944795684516304623666313316446746020223503559467948486680853361495938718375806647788559837286362803333484696403009802020376419999054453086487757243450599576918783445347524522126618639611317464260908859695349812214527233748135050369087563295237224525639201019856338520369339228180458484534760642388850756891475006312035831064097607544727566225301182750, ?_⟩
  push_cast
  ring

theorem c38_i60 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 60) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 26063880386256073208573351305712616710034,
    72 * j + 312766564635072878502880219727940314516179,
    54 * j + 234574923476304658877160164879924804138510,
    60 * j + 260638803862560732085733516368552087718205, ?_⟩
  push_cast
  ring

theorem c38_i70 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 70) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 684753437694298738449098594761626690974865815438908278489290071886584912977402902765069026498361701400050205779005098458877161106382846632966693,
    96 * j + 5478027501554389907592788758093013527798926523511266227914320575092679303819223222120552211986959396405121826982159836446142418620915789875517557,
    54 * j + 3081390469624344323020943676427320109386896169475087253201805323489632108398313062442810619242661076450188197233060649954059694953787171539250769,
    90 * j + 5135650782707240538368239460712200182311493615791812088669675539149386847330521770738017698737775578190427309131871226123418366756103167555489107, ?_⟩
  push_cast
  ring

theorem c38_i80 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 80) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨60 * j + 11541278192539007966106532755253362946119111040219863731410774731734425906795,
    162 * j + 31161451119855321508487638439184079954521599808593955235035757704750857059144,
    114 * j + 21928428565824115135602412234981389597626310976418026754797417647045095294836,
    144 * j + 27699067662093619118655678612608071070685866496527902918403258800961003446805, ?_⟩
  push_cast
  ring

theorem c38_i7 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 7) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 56470155028581638237443812660261453266367096358431961925950136820567841071603138194739892120683401105335656999642027581188314625127414250742376672526157946720241745626489868973896889117454425331984657951263692194913287328251897981094983614151787797341471091212458393379778850309669972332633136581899833025301445099835816843250723986501168700325611034305858191308978081128793582462899185969714618058989606866547885579352551801645965475590195827606531808905495,
    96 * j + 451761240228653105899550501282091626130936770867455695407601094564542728572825105557919136965467208842685255997136220649506517001019314005939013380209263573761933965011918951791175112939635402655877263610109537559306298626015183848759868913214302378731768729699667147038230802477359778661065092655198664231046074821895986291005348614931179481575610387261468510597075005916674806538276051164892198379101345620519030384677370137089413190693864173854545890520763,
    54 * j + 254115697628617372068497156971176539698651933612943828666775615692555284822214121876329514543075304974010456498389124115347415813073364128340695026367710760241087855319204410382536001028544913993930960780686614877109792977133540914927426263683045088036619910456062770209004826393514875496849114618549248628403387113001586768562845743957270684277836775722734123554382697048050311646559572877180044889437795486253199806823107067201010251823671213783677230576018,
    90 * j + 423526162714362286780828594951960899497753222688239714444626026154258808037023536460549190905125508290017427497315206858912359688455606880567825043946184600401813092198674017304226668380908189989884934634477691461849654961889234858212377106138408480061033184093437950348341377322524792494748524364248747717103673682895943242741251716034878651814017441967190699867476068347963775823461957506843011649961962097478018384187312399369741370321211748892053420143466, ?_⟩
  push_cast
  ring

theorem c38_i17 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 17) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 2599204352280489897879078159253495026391325225747333227370012018705842424259001612661272039434917138710719816435841338661194632750092396719838638891204777246101076451494258218720303340437062031833409427275501138058448733053277670861682239632804805915086077241,
    72 * j + 31190452227365878774548937911041940316695902708967998728440144224470109091108019351935264473219005664528637797230096063934335593001108760638063666694457326953212917417931117545456309783566146789247606941300260299116749879738350912353234927323989692670051453303,
    54 * j + 23392839170524409080911703433281455237521927031725999046330108168352581818331014513951448354914254248396478347922572047950751694750831570478547750020842995214909688063448337751295238003476787353925363916733275007887431759228041917944992451083286884756814674933,
    60 * j + 25992043522804898978790781592534950263913252257473332273700120187058424242590016126612720394349171387107198164358413386611946327500923967198386388912047772461010764514942598269095146338923424240155343317191177085719884589179044136961831232365410828851005066833, ?_⟩
  push_cast
  ring

theorem c38_i27 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 27) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 91665928011056088564769772658306,
    72 * j + 1099991136132673062783442088612983,
    54 * j + 824993352099504797087447835121118,
    60 * j + 916659280110560885652971558881173, ?_⟩
  push_cast
  ring

theorem c38_i37 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 37) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 347313113619417318825904601508098033961535471253155737285575643180050127579754744299245668527885,
    96 * j + 2778504908955338550607236812064784271692283770025245898284605150686750500349945646851817656611833,
    54 * j + 1562909011287377934716570706786441152826909620639200817785090396975472070068631693147110855761973,
    90 * j + 2604848352145629891194284511310735254711516034398668029641817328860067070774870833005983659777871, ?_⟩
  push_cast
  ring

theorem c38_i47 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 47) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 122512879190939841445562967247190781873779,
    72 * j + 1470154550291278097346755613801001494465979,
    54 * j + 1102615912718458573010066710203443755935455,
    60 * j + 1225128791909398414455629678281124617542029, ?_⟩
  push_cast
  ring

theorem c38_i57 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 57) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 247351564440187368799860469232483113717889206904693424213133192324574783,
    96 * j + 1978812515521498950398883753859864909743113655284398700685617684127001627,
    54 * j + 1113082039980843159599372111546174011730501431094921774507455378635599174,
    90 * j + 1855136733301405265998953519243623352884169051829938565943407885494787478, ?_⟩
  push_cast
  ring

theorem c38_i67 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 67) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 13241152924800170850381104996830518734368212879854771745301970438794148267,
    96 * j + 105929223398401366803048839974644149874945703039006154150453390183586875719,
    54 * j + 59585188161600768826714972485737334304656957959449745019677472942432317372,
    90 * j + 99308646936001281377858287476228890507761596599064734235126224268517329200, ?_⟩
  push_cast
  ring

theorem c38_i77 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 77) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 394449128087617586680503580761261364318416844955693832092553680809893784489213237023302094794764230394405009368116145011374463304885823952225217250338253395457442947973692083572300225982138965394696668306476559512048487791914195593933779775578448218492204980970801450517239675766518523419998261071459737226675351407,
    96 * j + 3155593024700940693444028646090090914547334759645550656740429446479150275913705896186416758358113843155240074944929160090995706439086591617801738002706027163659543583789536668578401807857111723157573346451812528169451535354581531370389990164077140669673247936077728077474486697483666309960972356959668214018276305339,
    54 * j + 1775021076394279140062266113425676139432875802300622244416491563644522030201459566604859426576439036774822542156522652551185084871986207785013477626522140279558493265881614376075351016919625344276135007379144549818101052412303328511834735438730864305246746250145396370553695425965705817508370467852063777369677641502,
    90 * j + 2958368460657131900103776855709460232388126337167703740694152606074203383669099277674765710960731727958037570260871087585308474786643679641689129377536900465930822109802690626792251694866042240460225012298574244062940452251306485349942040135861607980379261534657797722758614327802944347668937371244194381202851318270, ?_⟩
  push_cast
  ring

theorem c38_i4 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 4) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 3737376244171782857492254916945872353341295325182249379008720282165313649125419022256672526769354310229905746660206916155316985499242761681199348437656630254678280445210225376719923076838605156938029287889636704917261765703758437367176407594231635161985189994668859,
    96 * j + 29899009953374262859938039335566978826730362601457995032069762257322509193003352178053380214154834481839245973281655329242535883993942093449594787501253042037426243561681803014917643828676211893707649604910906076170926981886545761048850495431496176599014905584825835,
    54 * j + 16818193098773022858715147126256425590035828963320122205539241269743911421064385600155026370462094396034575859970931122698926434746592427565397067969454836146052262003446014195828071815902760556126838835224191704708206232134555030472632263633158311195423126428793716,
    90 * j + 28030321831288371431191911877094042650059714938866870342565402116239852368440642666925043950770157326724293099951551871164877391244320712608995113282424726910087103339076690326505434201601515823869495423802626552169162887212763516043072084918018331302962148217607992, ?_⟩
  push_cast
  ring

theorem c38_i14 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 14) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 6716032073834290527809803,
    96 * j + 53728256590674337618845827,
    54 * j + 30222144332254315611067004,
    90 * j + 50370240553757191235730416, ?_⟩
  push_cast
  ring

theorem c38_i24 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 24) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 14527567446359309894094151812789910504015597587443444741077291426428902372188082029788419690213500988835563352472372468657825155098494166569487861329328060517147636451280057774235956547537124217884016001920420507847583359022768544896883365145799921868487165527392526635690948560020553710063598593109558046630047416738522171873490417702555847452042052617218161107,
    96 * j + 116220539570874479152753214502319284032124780699547557928618331411431218977504656238307357521708007910684506819778979749262601240787953332555902890634624484137181091610240462193887652380296993743072128015363364062780666872182148359175066921348515243846959031400080754731793239671343333988845677986609442489692312050947119013317031521653197308748087090758816631459,
    54 * j + 65374053508616894523423683157554597268070189143495501334847811418930060674846369134047888605960754449760035086125676108960213197943223749562695375981976272327164364030760259984061804463917058980478072008641892285314125115602458452035975143248618014429919907106571385818495139183433632521546859228597286855738407753193021879144439517241589794987081355521909414272,
    90 * j + 108956755847694824205706138595924328780116981905825835558079685698216767791410615223413147676601257416266725143542793514933688663238706249271158959969960453878607273384600433306769674106528431634130120014403153808856875192670764086726625238767400190859875325443990938073705452783314895474397566050791445663257515763114585706159797468077599826823843882877561189964, ?_⟩
  push_cast
  ring

theorem c38_i34 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 34) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 20398555774371221355601573661250558997832030381189258083535481586932758760197324084492501234254338281168153707739871974005208509180133480183179786540607630398500264626569916686674882686244347552512234716256047213567785035147337639226769197398586583143139833495503783461572640614844504902563295093343094107048867103104334881322948172302780406109042218727838340574059774476576893709774169,
    96 * j + 163188446194969770844812589290004471982656243049514064668283852695462070081578592675940009874034706249345229661918975792041668073441067841465438292324861043188002117012559333493399061489954780420097877730048377708542280281178701113814153579188692665145118688357132522929056467835180682189137786329421145976536518242305254677078816515522847054096142942909970841360418280367178463156243265,
    54 * j + 91793500984670496100207081475627515490244136715351661375909667141197414420887958380216255554144522265256691684829423883023438291310600660824309039432734336793251190819564625090036972088099563986305056223152212461055032658163019376520461388293639624144129261089855414218363905486156446305524449322465687778342029483556020539370980434492353687924010854386268707789936994017637556295384811,
    90 * j + 152989168307784160167011802459379192483740227858919435626516111901995690701479930633693759256907537108761152808049039805039063818851001101373848399054557227988751984699274375150061620146832606643841760371920354101758387763605032294200768980489399373573548770689465122008876755483942046707920204824824289050559287778997888325192975135418574750005350591353671659642570766028779342590716457, ?_⟩
  push_cast
  ring

theorem c38_i44 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 44) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 3834243221731561224046245937667040425778247509903450649401827553271992154579306773136084052846769067623562192511342272553409929113874082818814170440399721226953905628604457906958487470863888866795615692615553773138537376248150765279036345154626110477319099851250341125950985142917945931110519425078,
    72 * j + 46010918660778734688554951252004485109338970118841407792821930639263905854951681277633008634161228811482746310136107270640919149366488993825770045284796654723446867543253494883501849650366666401547603698407939578546487410251427273883378962528531188821847832616205354241361061294454987443919651297867,
    54 * j + 34508188995584051016416213439003363832004227589131055844616447979447929391213760958224756475620921608612059732602080452980689362024866745369327533963597491042585150657440121162626387237774999801160698131606835875541285843119627680028186349475896899569722787298167580894117157797974912289514515427346,
    60 * j + 38342432217315612240462459376670404257782475099034506494018275532719921545793067731360840528467690676235621925113422725534099291138740828188141704403997212269539056286044579069584874708638888667956339996032051471649885711597638361222025126417154684356758612254332472994584540299084682424048645567029, ?_⟩
  push_cast
  ring

theorem c38_i54 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 54) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 777685569193591033446549914616430116539655518675153189227754702820118071756198227371850540246599566897426214387668399624446827786486691840566150142088710269876511469157388224866277390316714643864915380082938122090890235288564139216902394909191969951059180326935162037267429689340428488136616009964741982190392152463576710687150550113787342808996118199856170203167,
    96 * j + 6221484553548728267572399316931440932317244149401225513822037622560944574049585818974804321972796535179409715101347196995574622291893534724529201136709682159012091753259105798930219122533717150919323040663504976727121882308513113735219159274188715947877138498486511375940311046854562685673252820149114495981090690667939394441425047708234317962129609718975010519039,
    54 * j + 3499585061371159650509474615773935524428449834038189351524896162690531322902892023173327431109698051038417964744507798310010725039190113282547675639399196214444301611208247011898248256425215897392119210373221549409006058798538626476060777091765294353949809703823597900503496071830478483778209924937933999112833969046205923880063434544437682948218943953746757711142,
    90 * j + 5832641768951932750849124359623225874047416390063648919208160271150885538171486705288879051849496751730696607907512997183351208398650188804246126065665327024073836018680411686497080427375359828986865350622035915681676764664231044126767961819538179199070442626269227246440027399706048907994951920346931666541249928569351608824303449847394144225490800447126844440374, ?_⟩
  push_cast
  ring

theorem c38_i64 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 64) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 938903300728439703338990914188295218633385556710635287802089166713876357120427029460058348920478317962438029704670134663560199552435026043802469584601446101436829809783846326947321080337,
    72 * j + 11266839608741276440067890970259542623600626680527623453625070000566516285445124353520700187045739815549256356456041615962735869768599754450836963401113664713183063879823824586655472104315,
    54 * j + 8450129706555957330050918227694656967700470010395717590218802500424887214083843265140525140284304861661942267342031211972051611899107549972311075288680446110141336088106693521170762328237,
    60 * j + 9389033007284397033389909141882952186333855567106352878020891667138763571204270294600583489204783179624380297046701346635613448824030881192071281009618530298783498053677724115905035555145, ?_⟩
  push_cast
  ring

theorem c38_i74 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 74) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 101476369412305067733632875300099024893470526286336397336280125760709631749899187495890527390310342559818158020046678337095968954181882052292981390832116924515722179525672459167104706886849275019945592961961549084716779,
    96 * j + 811810955298440541869063002400792199147764210290691178690241006085677053999193499967124219122482740478545264160373426696767751633455056418343851457842274252472522483417072133905281880234354772799048237814696540065749395,
    54 * j + 456643662355372804801347938850445612020617368288513788013260565923193342874546343731507373256396541519181711090210052516931860293818469235318416462353223296692149107262744918822260492923101944825825551593132200190880556,
    90 * j + 761072770592288008002246564750742686701028947147522980022100943205322238124243906219178955427327569198636185150350087528219767156364115392197360734757064841328731407931514745296966578847870939581085606992739787723152832, ?_⟩
  push_cast
  ring

theorem c38_i1 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 1) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 87251967007028149,
    72 * j + 1047023604145373599,
    54 * j + 785267703107714705,
    60 * j + 872519670122159353, ?_⟩
  push_cast
  ring

theorem c38_i11 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 11) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 253762532155671785006438259756616150116082729436280031069740447558912450523425905795730811522104547806180,
    72 * j + 3045150385868061420077259117079393801392992753235360372836885370706958118634384296900197451170102665164691,
    54 * j + 2283862789401046065057944337809545351044744564926520279627664028030218401199948965447755626928316289404464,
    60 * j + 2537625321556717850064382597566161501160827294362800310697404475589131910366788984581559579988232688897601, ?_⟩
  push_cast
  ring

theorem c38_i21 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 21) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 172023692781510692940474267139776106131395701901200674821843141361,
    72 * j + 2064284313378128315285691205677313273576749188156735635374004794103,
    54 * j + 1548213235033596236464268404257984955182561874622261262269869625453,
    60 * j + 1720236927815106929404742671397761061313957669520679699248190938305, ?_⟩
  push_cast
  ring

theorem c38_i31 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 31) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 72270057603839190729436947544726815507653981145950434801503761615998366305556837979355919336257771077598178730272655660789742627824869499294638801465636638998889516834712260724624114931125134813,
    96 * j + 578160460830713525835495580357814524061231849167603478412030092927986930444454703834847354690062168620785429842181245286317941025556529834647471748936449884499622166884336259044977303865948648337,
    54 * j + 325215259217276358282466263951270669784442915156776956606766927271992648375005770907101637013159969849191804286226950473553841827030192983462004598658741590312350292962712485063824306098423464829,
    90 * j + 542025432028793930470777106585451116307404858594628261011278212119987747291676284845169395021933283081986340477044917455923069711397002151140039779743269547433770929154440978081079633135266906055, ?_⟩
  push_cast
  ring

theorem c38_i41 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 41) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 125458942263402178841547,
    96 * j + 1003671538107221167109439,
    54 * j + 564565240185311702938412,
    90 * j + 940942066975519909143872, ?_⟩
  push_cast
  ring

theorem c38_i51 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 51) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 5383766036522286268439182086587456681309333478977610250095321365030306035943653360833026689631525683986078938715955429034853284723926886570211504132252450210931616372168896062011971711163364443750195514627809160413814517043755226732579367949645453781906684310223921758193130125328116614025632952676567887523907024934025946,
    72 * j + 64605192438267435221270185039049480175712001747731323001143856380363672431323840329996320275578308207832947264591465148418239416687122638842538049587029402531179396466026752744143660533960373325002346175533709924989892967904985317745634278234150290487638996435506264518109458897281859724221190739193180115208088980073259623,
    54 * j + 48453894328700576415952638779287110131784001310798492250857892285272754323492880247497240206683731155874710448443598861313679562515341979131903537190272051898384547349520064558107745400470279993751759631650282443741899898404145301074220398453907845015863419792485248046264236018073984959451508532872235164667340525340537718,
    60 * j + 53837660365222862684391820865874566813093334789776102500953213650303060359436533608330266896315256839860789387159554290348532847239268865702115041322524502109316163721688960620119717111633644437501955146278091604158645101246258715950920631589007518377169851678318209206185520938699231351863049082338434561394341376028998565, ?_⟩
  push_cast
  ring

theorem c38_i61 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 61) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 18562332763508170,
    72 * j + 222747993198349471,
    54 * j + 167060994899511974,
    60 * j + 185623327664653621, ?_⟩
  push_cast
  ring

theorem c38_i71 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 71) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 19501376499786085586432448744365,
    72 * j + 234016517997433027040874655616311,
    54 * j + 175512388498074770280732222542729,
    60 * j + 195013764997860855867330728315321, ?_⟩
  push_cast
  ring

theorem c38_i81 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 81) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨60 * j + 89004119,
    162 * j + 240317506,
    114 * j + 169113470,
    144 * j + 213614429, ?_⟩
  push_cast
  ring

theorem c38_i8 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 8) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 961481076723552677121360133401303050574614456667359262305846968581903235692414050448824182178971381362811589959927993590602780740683595143419486611123589180809612629891,
    96 * j + 7691848613788421416970881067210424404596915653338874098446775748655225885539312403590593457431771050902492719686790491875896453345321680938029009869191304068588307100211,
    54 * j + 4326664845255987047046120600305863727585765055003116680376311358618564560615863227019708819805371216132652154823418316839535993311668905966248488365489577807965057550680,
    90 * j + 7211108075426645078410201000509772879309608425005194467293852264364274267693105378366181366342285360221086924706494196580397723204977348077524341846012499537051890695860, ?_⟩
  push_cast
  ring

theorem c38_i18 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 18) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  rcases j with _ | j
  · exact ⟨0, 27, 5, 26, by norm_num⟩
  · refine ⟨12 * j + 5,
      96 * j + 193,
      54 * j + 113,
      90 * j + 179, ?_⟩
    push_cast
    ring

theorem c38_i28 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 28) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 176160340717948643978138309528568904322797962421,
    96 * j + 1409282725743589151825106476228969629310808552701,
    54 * j + 792721533230768897901622392878772622026180267065,
    90 * j + 1321202555384614829836037321464666303718833687595, ?_⟩
  push_cast
  ring

theorem c38_i38 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 38) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 1385032928834878234925592860235921764563409373628905687123551567813475301655460187098550822279731550538828277313142481364173015113052885275048024136200082149632844545489932542627411345844317991541138303523698269677205692140904,
    72 * j + 16620395146018538819107114322831061174760912483546868245482618813761703619865522245182609867356778606465939327757709776370076181356634623300576289634554381433674293527010376012659951118193487236210679547204495755737958712328479,
    54 * j + 12465296359513904114330335742123295881070684362660151184111964110321277714899141683886957400517583954849454495818282332277557136017475967475432217225912479965669145889813030924924125017695143888085833463288507256961529512219380,
    60 * j + 13850329288348782349255928602359217645634093736289056871235515678134753016554601870985508222797315505388282773131424813641730151130528852750480241362131201313795302953601285734468062459323998250709264825746019992820593697776721, ?_⟩
  push_cast
  ring

theorem c38_i48 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 48) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 36656024411300331875048413561553282483164445427371489368953364492817233242280649114234747634995529955652129652328577570263025117640353923298836469,
    96 * j + 293248195290402655000387308492426259865315563418971914951626915942537865938245192913877981079964475510804812108405463465938670100750263818507841805,
    54 * j + 164952109850851493437717861026989771174240004423171702160290140217677549590262921014056364357480029807714168902046421207079914175030412823402677401,
    90 * j + 274920183084752489062863101711649618623733340705286170267150233696129249317104868356760607262466690827394634387979345954612793769267402286824826571, ?_⟩
  push_cast
  ring

theorem c38_i58 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 58) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 476220214186239173619508489297086174293739393730774142395383761492160412705687539624194126366838650651719871146522108200540927351599456913,
    72 * j + 5714642570234870083434101871565034091524872724769289708744605137905924952468250475490329517476701954393033007681656446201695772253397590067,
    54 * j + 4285981927676152562575576403673775568643654543576967281558453853429443714351187856617747138084364976179113180851043363287063517424058556781,
    60 * j + 4762202141862391736195084892970861742937393937307741423953837614921604127056875396241941264581783570127403053283705379349925872204921093273, ?_⟩
  push_cast
  ring

theorem c38_i68 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 68) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 1944762710790874261095532171968190716392809517830256530543533484819338698783019447690669025882204212663262673388125347239219939800542212309233663467300495728559452502737012461561320148651182992379607805803138267741757832729174247898320507896729102602,
    72 * j + 23337152529490491133146386063618288596713714213963078366522401817832064385396233372288028310586450551959152080657504166870639277606506547710803961607605948742713430050021197051326576677842301511384750146242935687242139273155479908315795008139985316035,
    54 * j + 17502864397117868349859789547713716447535285660472308774891801363374048289047175029216021232939837913969364060493128125152979458204879910783102971205704461557035072537145683862198399055101402786868159701464839025024199797117109741346654581359686973382,
    60 * j + 19447627107908742610955321719681907163928095178302565305435334848193386987830194476906690258822042126632626733881253472392199398005422123092336634673004957285594525041969889950145180382947289748954626930461339162036496296006323919962937805899199697677, ?_⟩
  push_cast
  ring

theorem c38_i78 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 78) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 1091969630613872621906784813983298001243953611473912249062226668905407765525134977301546256082799156755720008792489727285394703935819790334903503929192445094772570371415133650127351927089956765140416738320306576849388676933961543188337087334148448893633230604609051983707315681351723332881547098718877261148427882311156772448011012376217702847862872672783420970992417515542973703372154569,
    96 * j + 8735757044910980975254278511866384009951628891791297992497813351243262124201079818412370048662393254045760070339917818283157631486558322679228031433539560758180562971321069201018815416719654121123333906562452614795109415471692345506696698673187591149065844909989632277882626675324174160150602150310999122691084608711267992480588851007329124267698659479409713744740492914313920425667163905,
    54 * j + 4913863337762426798580531662924841005597791251632605120780020010074334944863107397856958152372596205400740039566203772784276167711189056507065767681366002926476566671368101425573083671904805443131875322441379595822249046202826944347516893003668020021349537765692304616755242558736774632063171925093378833155319979569333584412116394149465987809503614247386814622154654635544097105417751651,
    90 * j + 8189772229604044664300886104874735009329652086054341867966700016790558241438512329761596920620993675667900065943672954640460279518648427511776279468943338210794277785613502375955139453174675738553125537402299326370415077004711573912528155006113366702249229601576468431624920197114296591702059613075233773190802013396503168121961608805663918272677846948363059636191150358433171814424198641, ?_⟩
  push_cast
  ring

theorem c38_i5 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 5) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 487671865609660299210071497674780069436616899030263841035693776356395997575768845685786012101199411326564731329366098371,
    96 * j + 3901374924877282393680571981398240555492935192242110728285550210851167980606151352965798000313900022704877656611838497271,
    54 * j + 2194523395243471346445321739536510312464776045636187284660621993603781989090960104036933487004700806615204689474218685160,
    90 * j + 3657538992072452244075536232560850520774626742726978807767703322672969981818266903622203643028366391652992707424606249764, ?_⟩
  push_cast
  ring

theorem c38_i15 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 15) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 1318339867797342767494267135556726276867322332409313537648859831762063711625423059124995246557521906660010706861804595257230460013171503356197237678836135615501839398267815759329717904611439121007141670737316193,
    72 * j + 15820078413568113209931205626680715322407867988911762451786317981144764539505076709499942958690262879920128482341655143086765520158058040275875781032515407123621684200580161910055116988614988843849663947194314447,
    54 * j + 11865058810176084907448404220010536491805900991683821838839738485858573404628807532124957219017697159940096361756241357315074140118543530206874314091765767106938210416319433883100393848021113000058450984775501981,
    60 * j + 13183398677973427674942671355567262768673223324093135376488598317620637116254230591249952465575219066600107068618045952572304600131715033563254902649280276257550293205599369862761346625754596796306242202999029361, ?_⟩
  push_cast
  ring

theorem c38_i25 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 25) + 38 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 1350041942119013814222852959214083213911175854582693467500418218130128909395448640505794445952938700881334285357766355002157428900930005577517396379972627431050971260614450344108874492390919525,
    96 * j + 10800335536952110513782823673712665711289406836661547740003345745041031275163589124046355567623509607050674282862130840017259432032336132235281779292623685395740810235725876576321335265443848113,
    54 * j + 6075188739535562164002838316463374462600291345622120603751881981585580092279518882276075006788224153966004284109948597509708430473248111831640167885127881042339001821480488993610371789525561313,
    90 * j + 10125314565892603606671397194105624104333818909370201006253136635975966820465864803793458344647040256610007140183247662516180717544660768071908228825494202696019520701548278206365587604318303683, ?_⟩
  push_cast
  ring

/-- The class `n ≡ 38 (mod 108)`, split by the residue of `n` modulo `83`. -/
theorem class_38 (n : ℕ) (h : n % 108 = 38) :
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  apply order_sub
  obtain ⟨t, rfl⟩ : ∃ t, n = 108 * t + 38 := ⟨n / 108, by omega⟩
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i : ℕ, i < 83 ∧ t = 83 * j + i :=
    ⟨t / 83, t % 83, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases i
  · exact c38_i0 j
  · exact c38_i1 j
  · exact c38_i2 j
  · exact c38_i3 j
  · exact c38_i4 j
  · exact c38_i5 j
  · exact c38_i6 j
  · exact c38_i7 j
  · exact c38_i8 j
  · exact c38_i9 j
  · exact c38_i10 j
  · exact c38_i11 j
  · exact c38_i12 j
  · exact c38_i13 j
  · exact c38_i14 j
  · exact c38_i15 j
  · exact c38_i16 j
  · exact c38_i17 j
  · exact c38_i18 j
  · exact c38_i19 j
  · exact c38_i20 j
  · exact c38_i21 j
  · exact c38_i22 j
  · exact c38_i23 j
  · exact c38_i24 j
  · exact c38_i25 j
  · exact c38_i26 j
  · exact c38_i27 j
  · exact c38_i28 j
  · exact c38_i29 j
  · exact c38_i30 j
  · exact c38_i31 j
  · exact c38_i32 j
  · exact c38_i33 j
  · exact c38_i34 j
  · exact c38_i35 j
  · exact c38_i36 j
  · exact c38_i37 j
  · exact c38_i38 j
  · exact c38_i39 j
  · exact c38_i40 j
  · exact c38_i41 j
  · exact c38_i42 j
  · exact c38_i43 j
  · exact c38_i44 j
  · exact c38_i45 j
  · exact c38_i46 j
  · exact c38_i47 j
  · exact c38_i48 j
  · exact c38_i49 j
  · exact c38_i50 j
  · exact c38_i51 j
  · exact c38_i52 j
  · exact c38_i53 j
  · exact c38_i54 j
  · exact c38_i55 j
  · exact c38_i56 j
  · exact c38_i57 j
  · exact c38_i58 j
  · exact c38_i59 j
  · exact c38_i60 j
  · exact c38_i61 j
  · exact c38_i62 j
  · exact c38_i63 j
  · exact c38_i64 j
  · exact c38_i65 j
  · exact c38_i66 j
  · exact c38_i67 j
  · exact c38_i68 j
  · exact c38_i69 j
  · exact c38_i70 j
  · exact c38_i71 j
  · exact c38_i72 j
  · exact c38_i73 j
  · exact c38_i74 j
  · exact c38_i75 j
  · exact c38_i76 j
  · exact c38_i77 j
  · exact c38_i78 j
  · exact c38_i79 j
  · exact c38_i80 j
  · exact c38_i81 j
  · exact c38_i82 j

/-- `n ≡ 70 (mod 108)` and `83 ∣ n`: the identity of degree two with `x - z = n / 166` and `m - y = 9 n / 166`. -/
theorem c70_i47 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 47) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨29484 * j ^ 2 + 33879 * j + 9743, 9828 * j ^ 2 + 11041 * j + 3102,
    29484 * j ^ 2 + 33825 * j + 9712, 9828 * j ^ 2 + 11527 * j + 3381, ?_⟩
  push_cast
  ring

theorem c70_i57 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 57) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 9173093781725568422889902281496863645999346872541692548586407610442257530186624637751911357959435775627123228006816039001123911387864070287514372816379218672866762612899571208118565592211167023196001023649342164221453579542930787655462951321603267349289483036423510522157258281290353043802810620136001726940488041960522368173439365814272477,
    96 * j + 73384750253804547383119218251974909167994774980333540388691260883538060241492997102015290863675486205016985824054528312008991291102912562300114982531033749382934100903196569664948524737689336185568008189194737313771628636343461925119145628794860875715250892836766762235836900648714167395875294008379747111537388267141476642061852301560151129,
    54 * j + 41278922017765057903004560266735886406997060926437616468638834246990158885839810869883601110817460990322054526030672175505057601245388316293814677673706484027900431758048070436533545164950251604382004606422039738996541107943196481678972245916091159667744312933004649926746306707849546927372793333866360053029351995274246288155592327385205597,
    90 * j + 68798203362941763171674267111226477344995101544062694114398057078316931476399684783139335184695768317203424210051120292508429335408980527156357796122844140046500719596746784060889241941583752673970007677370066231660901846571995826511672803811410725864062654003487149023984110026045222064009289993700373791848692608617094046666333191753129447, ?_⟩
  push_cast
  ring

theorem c70_i67 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 67) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 422218520017706674547388812046801316245857989709631054470415739529941440618993324883784913461557727744924363705267371072849367308350208188111,
    72 * j + 5066622240212480094568665744561615794950295876515572653644988874359297287427919898605418961549016512842376826269925014275908804823067376191603,
    54 * j + 3799966680159360070926499308421211846212721907386679490233741655769472965570939923954064221161539877993816190086696832653519301019365796138203,
    60 * j + 4222185200177066745473888120468013162458579897096310544704157395299414406189933248837849134624352054595480759495520259818686538792614228925845, ?_⟩
  push_cast
  ring

theorem c70_i77 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 77) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 25394250145717898328675327203638118242377990860788877619201081213527884905283353845955707896563657342967556906785571181171232261737823123629771682619217048738724191177758622146190027997468211430069591356080441408560663132199616962533738434280840678194380082631375536321913777670352560316079070110740351771571600343925907971442812625061937178254590020709083746963974632075713298545088948884704155800261197474417751,
    96 * j + 203154001165743186629402617629104945939023926886311020953608649708223079242266830767645663172509258743740455254284569449369858093902584989038173460953736389909793529422068977169520223979745691440556730848643531268485305057596935700269907474246725425555040661051004290575310243300732372637025090413285439341251855949253352958680125296374678985735258883659452611597598077027945103344635244773008183170163677667641011,
    54 * j + 114274125655730542479038972416371532090700958873549949286404865460875482073775092306800685534536458043354006080535070315270545177820204056333972571786476719324258860299913799657855125988606951435313161102361986338522984094898276331401822954263783051874710371841189913448612010661467932752880135162822911247162615576628929620849410938516618563375347302114498782002656860785532894968957100126681378605231066924660370,
    90 * j + 190456876092884237465064954027285886817834931455916582144008109101459136789625153844667809224227430072256676800891783858784241963033673427223287619644127865540431433833189666096425209981011585725521935170603310564204973491497127219003038257106305086457850619735316522414353353475955533703819771013579458077451509611900527511195915734899197624123740012570585787620559113439238378479650903765189865989952132675183466, ?_⟩
  push_cast
  ring

theorem c70_i4 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 4) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 14934694673404285700311730818725540010291186853987667891807219709286539,
    96 * j + 119477557387234285602493846549804320082329494849386984985094899632289915,
    54 * j + 67206126030319285651402788684264930046310340853694464337081833612399516,
    90 * j + 112010210050532142752337981140441550077183901420932298739768420720440016, ?_⟩
  push_cast
  ring

theorem c70_i14 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 14) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 286218727237612507384162183552160512555635616971192788217339737975988326105615162993317819702070647206,
    72 * j + 3434624726851350088609946202625926150667627403654313458608076855712766812413019614076701075557020708803,
    54 * j + 2575968545138512566457459651969444613000720552740735093956057641784555563069747886501534043050972668098,
    60 * j + 2862187272376125073841621835521605125556356169711927882173397379760654087049308607834140152127842665989, ?_⟩
  push_cast
  ring

theorem c70_i24 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 24) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨60 * j + 1194306653479462525881723932359315543134976632485356839383375025918712614346769827359042437815,
    162 * j + 3224627964394548819880654617370151966464436907710463466335112740077767725213165226495323523466,
    114 * j + 2269182641610978799175275471482699531956455601722177994828412626705661993143165520404581430470,
    144 * j + 2866335968350710062116137437662357303523943917964856414520100228937187419427763333307189576369, ?_⟩
  push_cast
  ring

theorem c70_i34 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 34) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 444899120615511734525449457894058188758983365719548620406502292575486309108359510362077220152849702698381749643224496819751233488888049581111409887825636432136288852747036739221428591030179241732536217829570304898039950218545284539832382559977302090283655648835262739969435366967268891392154328891590058318555839,
    96 * j + 3559192964924093876203595663152465510071866925756388963252018340603890472866876082896617761222797621587053997145795974558009867911104396648891279102605091457090310821976293913771428728241433933860289742636567859650574517825578403636472850645252965732810013670806042836465561426474407735035935163195002323962917615,
    54 * j + 2002046042769802805364522560523261849415425145737968791829260316589688390987617796629347490687823662142717873394510235688880550699996223115001344495215363944613299837361665326496428659635806587796412980233069704477560704802973199596683696093719212139290612304250685641980870331121864244560039781120936935535050166,
    90 * j + 3336743404616338008940870934205436415692375242896614653048767194316147318312696327715579151146372770237863122324183726148134251166660371858335574158692273241022166395602775544160714432726344312994021633721782254344252530111917436896733332941481832234124260114121699911531604310330873119668465763656404726175298086, ?_⟩
  push_cast
  ring

theorem c70_i44 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 44) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 401887562579455121316209230304530565903150498730955662828539541411598388027809194202076950579944412537035279109333045187401400,
    72 * j + 4822650750953461455794510763654366790837805984771467953942474496939180656333710330526476814270729777826679447764083841283376071,
    54 * j + 3616988063215096091845883072740775093128354488578600965456855872704385492250282747892668847726058117255748615622499794108332804,
    60 * j + 4018875625794551213162092303045305659031504987309556628285395414115983880278091942107085615397543249218632378917149228672185985, ?_⟩
  push_cast
  ring

theorem c70_i54 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 54) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 70299939781274769032395452503489030636930573879480220238685366134973189342115225580376922859619583256919395815280722244122341790828639617180131079419604002399280533388322104284562315089244382582369096581174227877630651681890273395654964544470481097404790247834748442801851113761052310529282057994531458121882039670852173028584021712936840138790272553143704905057080352817092365357779631643573342662991968747119535380910796159090805794378641735459050063016512512537904043019902129156141,
    96 * j + 562399518250198152259163620027912245095444591035841761909482929079785514736921804643015382876956666055355166522245777952978734326629116937441048635356832019194244267106576834276498520713955060658952772649393823021045213455122187165239716355763848779238321982677987542414808910088418484234256463956251664975056317366817384259475797291266400871617050682929373923904851566337466663969302026332492743697944454743026941143973194758749233591799961343083938754211132454423285029342467680056461,
    54 * j + 316349729015736460645779536265700637866187582457660991074084147607379352039518515111696152868288124656137281168763250098550538058728878277310589857388218010796762400247449469280530417901599721620660934615284025449337932568506230280447340450117164938321556115256367992608330011924735397381769260975391561548469178518834778644276931272898442441884766229825143713033913788908993465863541752048679567631991299200723474349844885737252390030189559386090142624069335794837790403240501534598805,
    90 * j + 527249548359560767742965893776167729776979304096101651790140246012298920065864191852826921447146874426895468614605416830917563431214797128850983095647030017994604000412415782134217363169332869367768224358806709082229887614177050467412234083528608230535926858760613321013883353207892328969615434958985935914115297531391297743794261156938542870650933335229590681707214691075694954233891357118886181240597569128643438453525979102927659689924223824435657639024443373336229160094536490260335, ?_⟩
  push_cast
  ring

theorem c70_i64 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 64) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  rcases j with _ | j
  · exact ⟨2, 30, 7, 27, by norm_num⟩
  · refine ⟨12 * j + 31,
      96 * j + 95,
      54 * j + 49,
      90 * j + 91, ?_⟩
    push_cast
    ring

theorem c70_i74 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 74) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 12880192490654010152799000087955001060554418152700686971813601311980033374550071529417077263729798701404484294427903696614381667635488015487526138354099522916401964082271558968121259508121134424892692428935493839991426675941622212088308608488905302571838196564592042264927031528192217615332481180499940886789245872032592371415956684365732670486415291948087432523671,
    96 * j + 103041539925232081222392000703640008484435345221605495774508810495840266996400572235336618109838389611235874355423229572915053341083904123900209106832796183331215712658172471744970076064969075399141539431483950719931413407532977696706468867912991962179389957981373022923208342132596398451238665405515487238590756696030278133537251333967468494342725796286277804728951,
    54 * j + 57960866207943045687595500395797504772494881687153091373161205903910150185475321882376847686784094156320179324925566634764717504359696069693867622593447853123808838370222015356545667786545104912017115930209722279961420041737299954397388738200962662376469022587337989914301133846631317444158932623939565294616047373244649043055414244119823459701602024301433080662690,
    90 * j + 96601443679905076145992500659662507954158136145255152288602009839850250309125536470628079477973490260533632208209277724607862507266160116156446037655746421873014730617036692260909446310908508186695193217016203799935700069562166590662314563668460390558743071999624377130411786091023600715562465448866043145611070490840288885260940508708574066657127560216281725364570, ?_⟩
  push_cast
  ring

theorem c70_i1 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 1) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 49,
    96 * j + 725,
    54 * j + 391,
    90 * j + 685, ?_⟩
  push_cast
  ring

theorem c70_i11 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 11) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨60 * j + 286534793796442925239711929671480882471933938303722503317896981629781799134843161020865118676026481829968692727824025647601056586614431319176583752086143655691677002567506910047099154682203026012890492326886403946469299598424485518520410195048424309321962226585537720486856680573520285854704518262534349401485852131,
    162 * j + 773643943250395898147222210112998382674221633420050758958321850400410857664076534756335820425271500940915470365124869248522852783858964561776776130632587870367527906932268657127167717641948170234804329282593300082876988305080865096555591234514309473978661027303364941528047615538405765329160952175462631992056067476,
    114 * j + 544416108213241557955452666375813676696674482777072756304004265096585418356202005939643725484450315476940516182865648730442007514567419506435509128963672945814186304878263129089488393896185749424491935421084175831873352463146559853264596616530675893595059846313715752967306471850540836788836084900423760500919905760,
    144 * j + 687683505111463020575308631211554117932641451928934007962952755911476317923623586450076284822463556391924862546777661554242535807874635166023801005006744773660024806162016584113037971237287262430937181584527376180135371866407102604535673005031597291449346366394887895141379762928480189982046804363042909933203771569, ?_⟩
  push_cast
  ring

theorem c70_i21 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 21) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 11972084270080000838544087379364918904933917068655008135439210848180229139139678448305238193759402085756319821019116723070989430840386852304210707349529965445230993184242614122815589086083196670619856050992834125287556681669947092046710217725899667187639499194622296396949896022194294641254400127665285510176602382071088427993971304872509641118800689092429812533769814,
    72 * j + 143665011240960010062529048552379026859207004823860097625270530178162749669676141379662858325112825029075837852229400676851873170084642227650528488194359585342771918210911369473787069032998360047438272611914009503450680180039365104560522612710827487327524981542906629339081007806773899909802210231499544346435471015097839178283241988941977640974003318136192193109588039,
    54 * j + 107748758430720007546896786414284270144405253617895073218952897633622062252257106034747143743834618771806878389172050507638904877563481670737896366145769689007078938658183527105340301774748770035578704458935507127588010135029523828420391959533119936989475182361963398836190808972272684799675167520484624155927275784117427010865547417554472073137707934419939164372296530,
    60 * j + 119720842700800008385440873793649189049339170686550081354392108481802291391396784483052381937594020857563198210191167230709894308403868523042107073495299654452309931842426141228155890860831966706198560509928341252875566816699470920467102177259023429462037470700541416154931594934435484128790841043043451147667750900426483422206714768906050520172209358126890333061584285, ?_⟩
  push_cast
  ring

theorem c70_i31 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 31) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 103389988362364632067682584518,
    72 * j + 1240679860348375585458071960447,
    54 * j + 930509895261281689079633410306,
    60 * j + 1033899883623646321225797386541, ?_⟩
  push_cast
  ring

theorem c70_i41 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 41) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 4787482358824386714487380843069721547191075697990775278248039434050403654647003761017881729853743645267976365156806958277625280068213412904396875150208753330277493081410342757599895224610300467697144494187735182916719095195817645552429767149947178278271381494700947881239236959445137622930136568048470915087218826938546924554633005013855959275904073370200092472856876530779827376922886010115727268875700690302297288929273293814442534019349354051984845389083133524283222427678037609,
    96 * j + 38299858870595093715899046744557772377528605583926202225984315472403229237176030088143053838829949162143810921254455666221002240545707303235175001201670026642219944651282742060799161796882403741577155953501881463333752761566541164419438137199577426226171051957607583049913895675561100983441092544387767320697750615508376593136789827443044844996546621847622264226918517432860573343599495843771186487399769602222054575484304123789505213502605783980210555255813501027425675516794198205,
    54 * j + 21543670614709740215193213793813746962359840640958488752116177453226816445911516924580467784341846403705893643205631312249313760306960358069785938175939389986248718866346542409199528510746352104637150223844808323125235928381179404985933952174762302252221216726154265465576566317503119303185614556218119117892484721223461896212208650145396105003500307528585057505995990564137625721418485735900660157994410789124728444642343455063002559835566430405150495513947801556093636854957677411,
    90 * j + 35906117691182900358655356323022911603933067734930814586860295755378027409852528207634112973903077339509822738676052187082189600511600596782976563626565649977081198110577570681999214184577253507728583706408013871875393213968632341643223253624603837087035361210257109109294277195838532171976024260363531863154141202039103030880212565260879198448604562562918712684430634369956792897930067268613036342454651320048676250949640573356746210871393765565887339512954741649220094385593133425, ?_⟩
  push_cast
  ring

theorem c70_i51 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 51) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 225656842772212059428586734277162304125096438712110617330883988959814295244093916244693904124425322399574883291026210797556476834299143335867125617073928166228080375999560324186939349050154122622403454605355580211520098233583762977386821566707542882810107652554743,
    96 * j + 1805254742177696475428693874217298433000771509696884938647071911678514361952751329957551232995402579196599066328209686380451814674393146686937004936591425329824643007996482593927795279134310973986297495798285915003543497251069071557148761267548116925446036949334507,
    54 * j + 1015455792474954267428640304247230368562933974204497777988977950319164328598422623101122568559913950798086974809617948589004145754346145011402065276832676748026361691998021459106987828750600837174813499738983904189501997463622642663741328312075308632393829267689794,
    90 * j + 1692426320791590445714400507078717280938223290340829629981629917198607214330704371835204280933189917996811624682696580981673576257243575019003442128054461246710602819996702431798210376559046924532541685617444090321793572865131481399007033677693547134317892084253242, ?_⟩
  push_cast
  ring

theorem c70_i61 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 61) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 3235760719127871853900672350564979981448974620786349146069803292307731185082171231739848325893312570454735667120963191444620566088919426468522487056847119743098956067100781704797294473110985195025253515250342108030285650252334965630263739795661007597620403625743343252266470320325493023,
    72 * j + 38829128629534462246808068206779759777387695449436189752837639507692774220986054780878179910719750845456828005451558297335446793067033117622269844682165436917187472805209380457567533677331842694397090355817584041829568090795196843437483271397965831710300811200057865498535823036612061707,
    54 * j + 29121846472150846685106051155084819833040771587077142314628229630769580665739541085658634933039813134092621004088668723001585094800274838216702383511624077687890604603907035343175650257998881582109558433613243502684332064778132604072287687809133416955384223771227475665002341002040636651,
    60 * j + 32357607191278718539006723505649799814489746207863491460698032923077311850821712317398483258933125704547356671209631914446205660889194264685224870568471197430989560671007817047972944731109869250373320316303097204140571934777319394907725521085629340004948150909646504461762353664271708101, ?_⟩
  push_cast
  ring

theorem c70_i71 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 71) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨60 * j + 1013529217524964091462457943607879634111987,
    162 * j + 2736528887317403046948636449177685911521100,
    114 * j + 1925705513297431773778670094124720654223448,
    144 * j + 2432470122059913819509899065681070897110097, ?_⟩
  push_cast
  ring

theorem c70_i81 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 81) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 6379541080061057897680185304832547014535567938127699112179672203525873362702918466375571386656874272857500836105217131818256792153115429800699740181889924912198233749953292020566596564348402608359337890827904240940875838798687828848417614065189498048865623073144759378996707235053129581226045785725469001645000795238033183556350139387,
    72 * j + 76554492960732694772162223657990564174426815257532389346156066442310480352435021596506856639882491274290010033262605581819081505837385157608396882182679098946378804999439504246799158772180831300312054689934850891290510065839478697988126850774519542415611241095126671901852112789722470679744429143781105204038853008892908895230430497955,
    54 * j + 57415869720549521079121667743492923130820111443149292009617049831732860264326266197380142479911868455717507524946954186364311129378038868206297661637009324209784103749579628185099369079135623475234041017451138168467882549374108208674968490396605361022917090347826090125940199788167291037838779345095785525946787632857582419659822943847,
    60 * j + 63795410800610578976801853048325470145355679381276991121796722035258733627029184663755713866568742728575008361052171318182567921531154298006997401818899249121982337499532920205665965643484026083593378908279042409408758388203808554364662364034709693630406000225974722130445447661135383333994827155374459907815500358143527381042926833933, ?_⟩
  push_cast
  ring

theorem c70_i8 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 8) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 160709661966588899239585469540180802140078406073662177722921963954024460568260276865498013919981987129697057851929410823449113085082719489185137536844675698306478578610926419968646712269781727896596475678707068279017716162769530887328896297,
    96 * j + 1285677295732711193916683756321446417120627248589297421783375711632195684546082214923984111359855897037576462815435286587592904680661755913481100294757405586455689009493765109950763812153353200984618015616816927205551142108750947921620031209,
    54 * j + 723193478849650046578134612930813609630352827331479799753148837793110072557171245894741062639918942083636760333682348705521008882872237701333118915801040642381526918547536630710322451188151681895163659038928241038656763142996942938946299507,
    90 * j + 1205322464749416744296891021551356016050588045552466332921914729655183454261952076491235104399864903472727933889470581175868348138120396168888531526335067737302127201522209363287706685395987822800623740082074551616026513021815859615241748065, ?_⟩
  push_cast
  ring

theorem c70_i18 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 18) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 592848600521351538030976640969673303563908510466949357965938669338986068752886348276529099635611239642883799994566442127023405227852014927904465928453712540928680287,
    72 * j + 7114183206256218456371719691636079642766902125603392295591264032067832825034636179318349195627334875714605601090840985303358406114034225043566548890998614380305032775,
    54 * j + 5335637404692163842278789768727059732075176594202544221693448024050874618775977134488761896720501156785954200793214730021521339298277503210763081592621686179959023627,
    60 * j + 5928486005213515380309766409696733035639085104669493579659386693389860687528863482765290996356112396428838000928252751940674054024883026611296778972298976027281724861, ?_⟩
  push_cast
  ring

theorem c70_i28 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 28) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 20970214276650160419411581036616599756134883404987758477119293635184423735460426989429864669973,
    96 * j + 167761714213201283355292648292932798049079067239902067816954351039495217667745301953119951987197,
    54 * j + 94365964244925721887352114664774698902606975322444913147036822562096557468042462399530283396329,
    90 * j + 157276607074876203145586857774624498171011625537408188578394704058318632279880886904864329832443, ?_⟩
  push_cast
  ring

theorem c70_i38 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 38) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 145172717449666036021785073626592026043443873958586810,
    72 * j + 1742072609395992432261420883519104384846249410601132731,
    54 * j + 1306554457046994324196065662639328287075880536351152054,
    60 * j + 1451727174496660360217850736265920321907570355560783837, ?_⟩
  push_cast
  ring

theorem c70_i48 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 48) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 607104810816067194042904992509353150222965352462983201556273615100476194591242526852265552835544063776435048640789972120999648910161800932178086633,
    96 * j + 4856838486528537552343239940074825201783722819703865612450188920803809556729940214818124422684353142193489021372550200430711922935258139317833829577,
    54 * j + 2731971648672302373193072466292089176003344086083424407003231267952142875660591370835194987759948608052979907619657621378230393461081946331489074899,
    90 * j + 4553286081120503955321787443820148626672240143472374011672052113253571459434318951391991646266581081797100253994416639409375951096529303183304700673, ?_⟩
  push_cast
  ring

theorem c70_i58 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 58) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 852452510721204795054422183707491759644934969561882275602843671894852361698328082982777303453041224306717171581105394131873546068819534350619384338090339162468920488393415,
    96 * j + 6819620085769638360435377469659934077159479756495058204822749375158818893586624663862218427624329794453737372648913921592642000445784642957644929227028593054569162866287623,
    54 * j + 3836036298245421577744899826683712918402207363028470240212796523526835627642476373422497865538685509380227272115010225372422221618401612590247157392741677816692018701657658,
    90 * j + 6393393830409035962908166377806188197337012271714117067021327539211392712737460622370829775897809182300378786858358032218122872654691627176664709647376023446522346048395266, ?_⟩
  push_cast
  ring

theorem c70_i68 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 68) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 2428254190355230645971039423185014056872161540879384209077737818432620664202026073626918147226841517513279053902885017605621213240920083542192345619025731860927896679695167233621258238873567961839081005479753498283565161876441619956420082741766627993144567123157467233043652819234072137704751501588988528756794302369709364554645002607310534460511213703986153097309354133063250023261137941813554758133430829764914794001492023152314505,
    96 * j + 19426033522841845167768315385480112454977292327035073672621902547460965313616208589015345177814732140106232431223080140844969705927360668337538764952205854887423173437561337868970065910988543694712648043838027986268521295011532959651360661934133023945156536985259737864349222553872577101733448441168134864899005354576922222532578629543889122757351506316623696224354470949949503097941806673871294272359339383423008058949209118618329593,
    54 * j + 10927143856598537906869677404332563255924726933957228940849820182946792988909117331321131662520786828809755742562982579225295459584140375939865555285615793374175535058628252551295662074931055828275864524658890742276043228443987289803890372337949825969150552054208602548696437686553324619730054906524821545230062963115071267731796511842125929499759179703371647964976222867005946185063702965482730430882515154211003276598976038942014563,
    90 * j + 18211906427664229844782795673887605426541211556595381568083033638244654981515195552201886104201311381349592904271637632042159099306900626566442592142692988956959225097713754252159436791551759713793107541098151237126738714073312149673150620563249709948584253423681004247827396144255541032873099375630613041624610879861556238845703074286456254552193497403993366047381813011074862898559942755885352834911292791041148697166606414687104241, ?_⟩
  push_cast
  ring

theorem c70_i78 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 78) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 3313570947969941850450114561452970594062361502961771187502560306444444959535029842382928189427220178812820268170338749506169084744218649032638497812646776849905664794029145698491793008047565744680812908482203730656903495734123164377780943798347779841007077521802477343,
    96 * j + 26508567583759534803600916491623764752498892023694169500020482451555559676280238739063425515417761430502562145362709996049352677953749192261107982501174214799245318352233165587945471170964346501623970030055178225840744562315689675811243535441358506734011611639553935807,
    54 * j + 14911069265864738327025515526538367673280626763327970343761521379000002317907634290723176852422490804657691206766524372777760881348983920646873240156910495824575491573131155643218721320487640741316019190413000707847303055571780760622950409196991951433763877101679785894,
    90 * j + 24851782109774563878375859210897279455467711272213283906269202298333337196512723817871961420704151341096152011277540621296268135581639867744788733594850826374292485955218592738699072732620284743768275666242672815121007441930839146909913269792110314565049452642564243638, ?_⟩
  push_cast
  ring

theorem c70_i5 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 5) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 41344325198320019803194852141601934315118592045259272533702700978065518925853812158100605886087541345522191343369093953867400698871726710543589,
    96 * j + 330754601586560158425558817132815474520948736362074180269621607824524151406830497264804847088724882833328673310505303419442181491922048002892225,
    54 * j + 186049463392440089114376834637208704418033664203666726401662154401294835166342154711452726487409030366781448634224631020794815844918339669128801,
    90 * j + 310082438987400148523961391062014507363389440339444544002770257335491391943903591185754544145679060937799696859958395282259057694618425255036227, ?_⟩
  push_cast
  ring

theorem c70_i15 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 15) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 1231632405309929983254825319886416564485541413127271573218695317265992260336049377604157789282898847841838968323276474845562385765747730706625651020465656362254188734741361387067439077065782956482184698061113571065366572434510756989888146231582783755470755946043894769840584085498354659775285128298907642394420577913836529519081589549540106658907941623797706069428184218388391740693449,
    96 * j + 9853059242479439866038602559091332515884331305018172585749562538127938082688395020833262314263190782734711746586211798764499086125981845653005208163725250898033509877930891096539512616526263651857477584488908568522932579476086055919105169852662270043766055179376447303885728507978985480884992142331602872650156021191283781125817700334504703258659280662899395279289569126433158448481205,
    54 * j + 5542345823894684924646713939488874540184936359072722079484128927696965171512222199218710051773044815288275357454744136805030735945864788179815429592095453630143849306336126241803475846796023304169831141275011069794149575955298406454496658042122526899618406436362819064985523507462105872556753605661936959996669000381007253354884744030585693626669076122643021388394398222350502343358771,
    90 * j + 9237243039824474874411189899148124233641560598454536799140214879494941952520370332031183419621741358813792262424573561341717893243107980299692382653492422716906415510560210403005793077993372173616385235458351782990249293258830677424161096736870878166030676570485145531601250801245258338082498163962084765370166376470055140286844415010461881231520944223392672370292871898800228622052897, ?_⟩
  push_cast
  ring

theorem c70_i25 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 25) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 50066638439698459090618238767267286666737157979954560637740636424811986683875442990599603716358263508758995322534040687716787891919891104969140003701158806686521067247753833063121219011505948362573049528404261198529335448933277314361540386732544583634571131434430152670483460509126744127834461154893195482743512362726055720621339780945812524685076236620203182170324727170566889157945213139004059127621760292029925275605076418838157701890966459986484391562097819,
    96 * j + 400533107517587672724945910138138293333897263839636485101925091398495893471003543924796829730866108070071962580272325501734303135359128839753120029609270453492168537982030664504969752092047586900584396227234089588234683591466218514892323093860356669076569051475441221363867684073013953022675689239145563862223183516435246758626229042382695507361325991454626485090483977345096700694865412376329649311159288288210944064131029801538960540881211801757364517829820815,
    54 * j + 225299872978643065907782074452702790000317210909795522869832863911653940077439493457698216723612185789415478951403183094725545513639509972361130016655214630089344802614892248784045485551776767631578722877819175393382009520199747914626931740296450626355570091454935687017175572291070348575255075197019379672485553910200648331181777130072541593800967900440803054343310654439258855435693172764210095591812777340517997386672435460867743476197406246269272970112578836,
    90 * j + 375499788297738443179636790754504650000528684849659204783054773186089900129065822429497027872686976315692464919005305157875909189399183287268550027758691050148908004358153747973409142586294612719297871463031958988970015866999579857711552900494084377259283485758226145028625953818450580958758458661698966120839018501920332792289226873057233026157161594769600646711275707108653580641005241897757283187690799459414060414219985166840174700894063027297867304673616152, ?_⟩
  push_cast
  ring

theorem c70_i35 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 35) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 4543420345172144537378429177555005309514737124056088131140641385331120680685546773554912229522004578117020418166193728887202818138663379320572962191142111289921016423510297285063718356424207592624364268946439674143361617949451186539009672372619869366045913000652363609070469070076276821550683191737141623501469,
    72 * j + 54521044142065734448541150130660063714176845488673057573687696623973448168226561282658946754264054937404245017994324746646433817663960551846875546293705335479052197082123567420764620277090491111492371227359555315159321613300141014774797236371915593577170108950339702508616831029270483950491957978086058135796039,
    54 * j + 40890783106549300836405862597995047785632634116504793180265772467980086126169920961994210065698041203053183763495743559984825363247970413885156659720279001609289147811592675565573465207817868333619278420519617362618854668078128471457074166005770827494159298699731727853114997698323192633520941382065108746910585,
    60 * j + 45434203451721445373784291775550053095147371240560881311406413853311206806855467735549122295220045781170204181661937288872028181386633793205729621911421112899210164235102972850637183564242075926243642689466333986849584458188413511260868042634610283174516384071712995687475793237208473623771963800888557046783737, ?_⟩
  push_cast
  ring

theorem c70_i45 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 45) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 35656762899805107302329205693684689896785813474832061804411799258495318074918626693597528642902390061948689180781127240117615313750230341614744401063406737188738512007997893048820693356485290977874245810278351571317415128617070143163595165425297610376495880592067614143078392176648206349425847522051599897552200709323208553709970879283415612154743583255675650084726734714375490756676346612212641944415644176624666522613195980142384541237,
    96 * j + 285254103198440858418633645549477519174286507798656494435294394067962544599349013548780229143219120495589513446249017920940922510001842732917955208507253897509908096063983144390565546851882327822993966482226812570539321028936561145308761323402380883011967044736540913144627137413185650795409236755749602122458625062938078701333055582458307824163349120688633752721184964668684248597261308971758645721227141981556076962610156817057497362449,
    54 * j + 160455433049122982860481425621581104535536160636744278119853096663228931337133820121188878893060755278769101313515072580529268911876036537266349804785330317349323304035990518719693120104183809400434106146252582070928368078776815644236178244413839246694231462664304263643852764794916928572417561838809481887318282363107569794196987316046562679526893947172760893376526383658580535465263433294387425425069231789418779307024754289634608834057,
    90 * j + 267425721748538304767469042702635174225893601061240463533088494438714885561889700201981464821767925464615168855858454300882114853126727562110583007975550528915538840059984197866155200173639682334056843577087636784880613464628026073726963740689732077823719104440507106073087941324861547620696202180517940044741493100167679237449538400118617281745590842259196937482060536967536205472174499494994144057694236217964147753998434807230602432859, ?_⟩
  push_cast
  ring

theorem c70_i55 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 55) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 6072349017124407551671768631087087474010651550690830253486653576034907641822608206003964383413921271824553794148597314389829808457588028178948410952399824231869167179388569844942260655543142625635249387610099239482799753064069676654070721609301993603530883791151674023020518649154976718570900525710216832914364030659230,
    72 * j + 72868188205492890620061223573045049688127818608289963041839842912418891701871298472047572600967055261894645529783167772677957701491056338147380931428797890782430006152662838139307127866517711507622992651321190876304202979459669027903727947610420579287740302527848928115042857046803641112416871869066264856719176374121071,
    54 * j + 54651141154119667965045917679783787266095863956217472281379882184314168776403473854035679450725291446420984147337375829508468276118292253610535698571598418086822504614497128604480345899888283630717244488490893157174041580086420813628151401412225640310402690758253301971166003442385732390580525975289317929841174473137434,
    60 * j + 60723490171244075516717686310870874740106515506908302534866535760349076418226082060039643834139212718245537941485973143898298084575880281789484109523998242318691671793885698449422606555431426256352493876100992396961906608082563237909106316631195885458955164963828798629247456545556349732695778456728176038833406295799613, ?_⟩
  push_cast
  ring

theorem c70_i65 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 65) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 214153037783796914213383540851754290342793690596751380827047424411315151365546919759543089495,
    72 * j + 2569836453405562970560602490221051484113524287161016569924569916253996825931190193742164160651,
    54 * j + 1927377340054172227920451867665788613085143215370762427443427419445662906339720871176942824419,
    60 * j + 2141530377837969142133835408517542903427936905967513808270474943898881626719395442532988134453, ?_⟩
  push_cast
  ring

theorem c70_i75 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 75) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 219302768658109810139946128131446508973450564909839941550257912059314681027,
    96 * j + 1754422149264878481119569025051572071787604519279169621190546342643987182319,
    54 * j + 986862458961494145629757576591509290380527542094508390742177174455324067912,
    90 * j + 1644770764935823576049595960985848817300879236824229347292731307707629901764, ?_⟩
  push_cast
  ring

theorem c70_i2 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 2) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 1196951943204160353072594150582540489672828649023276964555747362747326430512860218898491595189049320388566429218108694140060146283737388919237311880862937691984078567688945265081291506706771020165,
    96 * j + 9575615545633282824580753204660323917382629192186215716445978901978611444102881751187932761512394563108531433744869553120481170277823681758161072701032056787337169891781755419166838619255107657573,
    54 * j + 5386283744418721588826673677621432203527728920604746340500863132362968937307870985043212178350721941748548931481489123630270658280844084401636129596798684541615050052057229949232615205170604138433,
    90 * j + 8977139574031202648044456129369053672546214867674577234168105220604948228846451641738686963917869902914248219135815206050451097135597516663260699385097621513135256677112220188796417870832514263139, ?_⟩
  push_cast
  ring

theorem c70_i12 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 12) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 18085431430647851070622338563197971687009851373384607900778605070368929265668873428587775578984466177804918177999727827274284419291355187273566940178032031856024962083236119038836891970754537863059824810986223779756501396961565302475291857582083319718897933455074885098681678167295347824018084697085429892901962542890534091016499856058233456456021634304823278074622144233604601538920046909,
    96 * j + 144683451445182808564978708505583773496078810987076863206228840562951434125350987428702204631875729422439345423997822618194275354330841498188535521424256254848199696665888952310695135766036302904478598487889790238052011175692522419802334860656666557751183467836510513767840107399879499219381624341289753200604609308824093452784134587951544755782345730557884034700962491912128879354497156885,
    54 * j + 81384441437915329817800523534390872591544331180230735553503722816660181695509930428644990105430097800122131800998775222734279886811098342731051230801144143352112329374562535674766013868395420383769211649438007008904256286327043861138813359119374938735040700647363760998656576339708120011128133963985680353328558136833334589861709518491021146890385587379190822311681396090520060696248535741,
    90 * j + 135640735729858883029667539223984787652573885300384559255839538027766969492516550714408316842383496333536886334997958704557133144685163904551752051335240238920187215624270892791276689780659033972948686082396678348173760477211739768564688931865624897891734501100135672995869384548986557646917285862558570801363442773986799815546693257520247459591037159921436219504438637436032384908936982023, ?_⟩
  push_cast
  ring

theorem c70_i22 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 22) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 16810331779247769280522302192738728919947125313737137128733141626916112973831129217771371230880522928937086563110814677673711917891042867804018629698286404929046690832267563001241509969856383092322702608433560021215272388970931971060382693649302402987650693930538900620983167199955588214539058866721202229034686488848279376635675787033376975494370281051828338267803903411402438146817320231710,
    72 * j + 201723981350973231366267626312864747039365503764845645544797699522993355685973550613256454770566275147245038757329776132084543014692514413648223556379436859148560289987210756014898119638276597107872431301202720254583268667651183652724592323791628835851808327169992018092777063960596853556491272157664758506201284633025375587011198970011484043307012875894684516621523819311329148626871271280051,
    54 * j + 151292986013229923524700719734648560279524127823634234158598274642245016764480162959942341077924706360433779067997332099063407261019385810236167667284577644361420217490408067011173589728707447830904323475902040190937451500738387739543444242843721626888856245377418035315959027399905305520232097941782178420168082241267052640898391924700586205450656700176848577821441145060303476600174085530234,
    60 * j + 168103317792477692805223021927387289199471253137371371287331416269161129738311292177713712308805229289370865631108146776737119178910428678040186296982864049290466908322675630012415099698563830923227026084335600212152723889709319710603826936493024029876506939308385286453881991581335727532104823162860899750884050121018710999934785815679395965702010316955616639282305011343582182358021794566101, ?_⟩
  push_cast
  ring

theorem c70_i32 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 32) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 432371594523411364022679665763719306435615960427071584386622713383662330941227277625530161788116671605601402445842727612683,
    96 * j + 3458972756187290912181437326109754451484927683416572675092981707069298647529818226648010015225380034343859544046446711037547,
    54 * j + 1945672175355351138102058495936736878960271821921822129739802210226480489235522752182028846439465141252374981460700863865244,
    90 * j + 3242786958925585230170097493227894798267119703203036882899670350377467482059204587580659324370013684608924779499364262057680, ?_⟩
  push_cast
  ring

theorem c70_i42 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 42) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 156184378840037180929622485900842829060837264772681,
    96 * j + 1249475030720297447436979887206746651900212080648401,
    54 * j + 702829704780167314183301186553794772713182007798755,
    90 * j + 1171382841300278856972168644256325056057466218103921, ?_⟩
  push_cast
  ring

theorem c70_i52 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 52) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 4324642434487631640648054157728016295145940938407225996831941638710764502083456755518242672287264797527826821781096333415870772574249675451174399801799221207776476882394429728692117785780852659046894624444966593611566049201351748147751928229963527198051200278071198189263466248345139532594149538,
    72 * j + 51895709213851579687776649892736195541751291260886711961983299664529174025001481066218912067447177570333921861373156000990449270890996105414092797621590654493317722588733156744305413429370231908585155877300498704852813773574819916451364056460553075797112858545820923730391252089936638886060362867,
    54 * j + 38921781910388684765832487419552146656313468445665033971487474748396880518751110799664184050585383177750441396029867000742836953168247079060569598216192990869988291941549867558229060072027673931438383685327875596199785268462664388235199707969926867455690190075117478684307957548439574093094978206,
    60 * j + 43246424344876316406480541577280162951459409384072259968319416387107645020834567555182426722872647975278268217810963334158707725742496754511743998017992212077764768823944297286921177857808526590488002624441588568002341426984996042700929997129855301780713974347917684419366592057756156375845931677, ?_⟩
  push_cast
  ring

theorem c70_i62 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 62) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 1562178461515802021662201068005095644408202691111520591288903532711894600587400340570100818554411968213821381995932667275385553595974859812064276466715052160874929848393908655862545333878187287200422945839953460720899437652,
    72 * j + 18746141538189624259946412816061147732898432293338247095466842392542735207048804086841209822652943618565856583951192007304626643151698317744771317616548111264655427724153495518327876622737567119975183149730072513935413186055,
    54 * j + 14059606153642218194959809612045860799673824220003685321600131794407051405286603065130907366989707713924392437963394005478469982363773738308578488212066939006071691790523748143464541996808032049521272516513883833448432019712,
    60 * j + 15621784615158020216622010680050956444082026911115205912889035327118946005874003405701008185544119682138213819959326672753855535959748598120642764680722210147794494870940736636744488772666372565524037226693458049580974046329, ?_⟩
  push_cast
  ring

theorem c70_i72 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 72) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 10636281634764496127467068078197567132276592825,
    96 * j + 85090253078115969019736544625736688526441118553,
    54 * j + 47863267356440232573601806351985052108746780603,
    90 * j + 79772112260733720956003010586624859157731304409, ?_⟩
  push_cast
  ring

theorem c70_i82 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 82) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 23108328195198988910988879067420445902987674,
    72 * j + 277299938342387866931866548848042884864951499,
    54 * j + 207974953756790900198899911636838838289815830,
    60 * j + 231083281951989889109888790706016499649809213, ?_⟩
  push_cast
  ring

theorem c70_i9 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 9) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 564301345739583275564984140658772009902520921052906092483192240861260618043707525933622251678765854614887485945173189889714847534621910694192318244824,
    72 * j + 6771616148874999306779809687905264118830251052634873109798306890335127416524490311203467020145190266750470596817750136897075914128220019412956645827219,
    54 * j + 5078712111656249480084857265928948089122688289476154832348730167751345562393367733402600265108892699817758066689144793962297534881082860015102012859460,
    60 * j + 5643013457395832755649841406587720099025209210529060924831922408612606180437075259336222516787658555814442500258804645921225461566305930449366862757481, ?_⟩
  push_cast
  ring

theorem c70_i19 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 19) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 3079950136829880486933624970655360679990156055859155107831636617974052934076558320845657285876516650793874704014470557175000804529857850709988431663338308725260790228005701816769222525449630489245140397220074105848545196617597085359847745661916197687946422424074394264154,
    72 * j + 36959401641958565843203499647864328159881872670309861293979639415688635208918699850147887430518199809526496448173646686100009654358294208519861179960059704703129482736068421801230870525433448599977492478256236700275956450272149041690953737817036464765500385042614122310279,
    54 * j + 27719551231468924382402624735898246119911404502732395970484729561766476406689024887610915572888649857144872336130235014575007240768720656389895884970044778527347112052051316350923148578767330942356604725701777517032781907027471376870366536627719221400694593157565997731830,
    60 * j + 30799501368298804869336249706553606799901560558591551078316366179740529340765583208456572858765166507938747040144705571750008045298578507099884316633383087252607902280057018167692395433077124225551190744842741800659309395665818775623574965244699101904637398227976621906661, ?_⟩
  push_cast
  ring

theorem c70_i29 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 29) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 1729368829709593587765177602324935044523593872233872629378562362098012087305871453355395680446293386571596305810335224688005701318169793572679538668103512159348141784830133611640354024941836598961560695478102825116920548593482964517244728157954976798520804547864779509194056271880916793817500294099231375238353122563246115454555006995163093198695778569049842666767667450401332907051359006991941785293399500643,
    96 * j + 13834950637676748702121420818599480356188750977870981035028498896784096698446971626843165443570347092572770446482681797504045610545358348581436309344828097274785134278641068893122832199534692791692485563824822600935364388747863716137957825263639814388166436382918236073553302447932322506079549198352281364792368635459345579946102191044595205565022639185754752201061136089094385451016418728383069036336588730647,
    54 * j + 7782159733693171144943299210462207700356172425052426832203530629441054392876421540099280562008320239572183376146508511096025655931764071077057924006465804717066638031735601252381593112238264695327023129651462713026142468670673340327601276710797395593343620465391507791373777190413617754903462665437496238250318125009948633859659605685552125217437799937081760508368410933616582304670341697702220861592094118584,
    90 * j + 12970266222821951908238832017437012833926954041754044720339217715735090654794035900165467603347200399286972293577514185160042759886273451795096540010776341195111063386226002087302655187063774492211705216085771188376904114451122233879335461184662325988906034108985846318956203108154200847042018311351750042620106733520176060379502012777188012688124964226336859257603912102163665957378270902134015780686136397524, ?_⟩
  push_cast
  ring

theorem c70_i39 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 39) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 111232340307009525875265567,
    96 * j + 889858722456076242896564499,
    54 * j + 500545531381542884673761302,
    90 * j + 834242552302571478339764038, ?_⟩
  push_cast
  ring

theorem c70_i49 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 49) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 30884625093650276258596314130948874808903875476363547,
    72 * j + 370615501123803315103155769571386540663299610006971875,
    54 * j + 277961625842852486327366827178539906386040670806154887,
    60 * j + 308846250936502762585963141309488783130547533811817677, ?_⟩
  push_cast
  ring

theorem c70_i59 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 59) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 81513388635602273894823786376301249248501665677089421845932348752609188048918004705095728331877028314318724002269576015320746604619629329695190923180837601205655286218413237115747733784243849,
    96 * j + 652107109084818191158590291010409993988013325416715374767458790020873504391344037640765826655016226514549792018156608122565973144821179345786578090737285984283049503412392182953815004673883045,
    54 * j + 366810248860210232526707038693355621618257495546902398306695569386741346220131021172930777493446627414434258010213092068943359910059444091143551086208346464614976409078238662175743068277049811,
    90 * j + 611350414767017054211178397822259369363762492578170663844492615644568910366885035288217962489077712357390430017021820114905599816790602037588964964171522216655423132813816533992908638227600001, ?_⟩
  push_cast
  ring

theorem c70_i69 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 69) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 21995600034941982020656136533,
    72 * j + 263947200419303784631486277807,
    54 * j + 197960400314477838481549840561,
    60 * j + 219956000349419820519491430553, ?_⟩
  push_cast
  ring

theorem c70_i79 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 79) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 300698152090049850447709333837211472989278036664269903942438970326071620626551050832542104590426380574076441528074661,
    72 * j + 3608377825080598205372512006046537675871336439971238847309267643912859447518704804112021345102915080220863174842608263,
    54 * j + 2706283368810448654029384004534903256903502329978429135481950732934644585639026616040102733681632391781344683210720193,
    60 * j + 3006981520900498504477093338372114729892780366642699039424389703260716206265588869437152943711979741980894542787953289, ?_⟩
  push_cast
  ring

theorem c70_i6 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 6) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 8957688547447086800867365877878909147505278031832943052031150199512443981310361598955790754865482981932715931839170681030611172828161951915245052033055091857729306080846706659587420628012771556968820724992723802735990481744544306878923477973525637422990737273998935675320057949597160044152659019638929659938565992643609333328131783099132530579352544248601495,
    72 * j + 107492262569365041610408390534546909770063336381995316624373802394149327775724339187469489058385795783192591182070048172367334073937943422982940624396661102292751672970160479915049047536153258683625848699912685632831885780934531682547081764262049179203868747968220617629281337711472271953861433594622906893519140324399609435692183639916579298832449726216472071,
    54 * j + 80619196927023781207806292900910182327547502286496487468280351795611995831793254390602116793789346837394443386552536129275500555453457567237205468297495826719563754727620359936286785652114944012719386524934514224623914335700898761910311322580562671334374612269501172665021749681705417524240094372567120022203184791029279112096887821802140151648857724663728899,
    60 * j + 89576885474470868008673658778789091475052780318329430520311501995124439813103615989557907548654829819327159318391706810306111728281619519152450520330550918577293060808467066595874206280127715569688207249927238027359904817445443068789234804026830310646957468508681728884250709641834655019367514524674008005282368046328157599931546623651131992788946374216585389, ?_⟩
  push_cast
  ring

theorem c70_i16 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 16) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 203840992977538629341779688368942749979438719278714131936152149518221495493252,
    72 * j + 2446091915730463552101356260427312999753264631344577682086263471246524116440735,
    54 * j + 1834568936797847664076017195320484749814948473508433087011535469435386015173232,
    60 * j + 2038409929775386293417796883689427499794387192787148203044237189847514270339273, ?_⟩
  push_cast
  ring

theorem c70_i26 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 26) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 152516812202737556647068514119627425892259578337315127690882123846151,
    72 * j + 1830201746432850679764822169435529110707114947400233858095345901404823,
    54 * j + 1372651309824638009823616627076646833030336210391709263612384931051123,
    60 * j + 1525168122027375566470685141196274258922595789622425403408175125109997, ?_⟩
  push_cast
  ring

theorem c70_i36 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 36) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 792350991803953514112131699668475185988327690779496160127250499760489438033835979035911340791402166566727325303312507688271365501018165506579990391708155487443670100515627236,
    72 * j + 9508211901647442169345580396021702231859932289353953921527005997125873256406031748430936089496825998800727903639751365661212517039573207568180032711189765623483963773673782543,
    54 * j + 7131158926235581627009185297016276673894949217015465441145254497844404942304523811323202067122619499100545927729813496800497853149191961495801352688720794275281054693043620688,
    60 * j + 7923509918039535141121316996684751859883276907794961601272504997604894380338359790359113407914021665667273253033126159220625477141150111741645951330166500689713690233730070377, ?_⟩
  push_cast
  ring

theorem c70_i46 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 46) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 1112561752603791408005007953488098675696540168910071403436329572219712721528572563205636977402968265283305439675456682857663316456353743455519041091181247423199836979606453089942807125928662736119902,
    72 * j + 13350741031245496896060095441857184108358482026920856841235954866636552658342870758467643728835619183399665276105480194291959797476387515389868345590587890702731322785178211798117681146130971089530835,
    54 * j + 10013055773434122672045071581392888081268861520190642630926966149977414493757153068850732796626714387549748957079110145718969848107287563240292847212403787186870553163893735522241450200554218130372282,
    60 * j + 11125617526037914080050079534880986756965401689100714034363295722197127215285725632056369774029682652833054396754566828576633164563658633371328401819311307464799955117698763747173314259238968310684053, ?_⟩
  push_cast
  ring

theorem c70_i56 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 56) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 4652675820922788421701789306813676363165869766001784723123416374078098503189715436668940806759299276633570930549612315741581338334217330050286334016299532332622140301263627988037848198077580522201146825470507424701975147534292039836382707135816072366319132888524734270622102089935493002514597,
    96 * j + 37221406567382307373614314454509410905326958128014277784987330992624788025517723493351526454074394213068567444396898525932650706673738640402290672130396258660977122410109023904302785584620644178855173778578069712585026327718547851010100692891002791652794697501817909845212934193235358585934429,
    54 * j + 20937041194152547897658051880661543634246413947008031254055373683351443264353719465010233630416846744851069187473255420837116022503977985226288503073347895496799631355686325946170316891349112350538152273316137516867663253004915222752912418661365100270786889859217549862848929278083667335422577,
    90 * j + 34895068656920913162763419801102572723744023245013385423425622805585738773922865775017056050694744574751781979122092368061860037506629975377147505122246492494666052259477209910283861485581853917698394402130047721130195186634165710999757343542530692580653248948546054749183272401347629848177971, ?_⟩
  push_cast
  ring

theorem c70_i66 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 66) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨60 * j + 9210444258418572209030951,
    162 * j + 24868199497730148324999266,
    114 * j + 17499844090995288727540190,
    144 * j + 22105066220204576595808249, ?_⟩
  push_cast
  ring

theorem c70_i76 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 76) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 624695053686950631373327700189792345767711937835601205653211477706232842441875787380816455510810566110858874357796980699639463276375654887562346901314075483002791950237312136135151021688055952771499030852993607338413985972430414551152565605537474980078356454019179561126154907705287746878792505378731015733368626543050679259251483260465,
    96 * j + 4997560429495605050986621601518338766141695502684809645225691821649862739535006299046531644086484528886870994862375845597115706211005239100498775210512603864022335601898497089081208173504447622171992246823948858707311887780050293293090153339808838228794883410806795918928655422456258457615296100148350033717074454211715317206255284138033,
    54 * j + 2811127741591277841179974650854065555954703720260205425439451649678047790988441043213674049798647547498864934610086413148377584743690446994030561055913339673512563776067904612608179597596251787471745638838471233022862936876310027447269259577912299920980651476741258825740148078180335862024270980750601003636714833937386825841450297885943,
    90 * j + 4685212902652129735299957751423442593257839533767009042399086082796746318314068405356123416331079245831441557683477355247295974572817411656717601759855566122520939626779841021013632662660419645786242731397452055038104894793784375635586131073788071968410536930518108927134615170875627161391400098749750450666358369935302182349692820193853, ?_⟩
  push_cast
  ring

theorem c70_i3 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 3) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 2304463737892211591262427164439553419660532419495713475478423388165544618098850517100548661419316247069733605055895412971853850644234929317754745309828487295472521378782368243316976447711326650093820403446371434596222795130547679108255878540736656506428400493513,
    72 * j + 27653564854706539095149125973274641035926389033948561705741080657986535417186206205206583937031794964836803260670744955662246207730819151813056943717941847545670256545388419101571232527538448781391343929903668692081256762477974087839484271064016007062669061662927,
    54 * j + 20740173641029904321361844479955980776944791775461421279305810493489901562889654653904937952773846223627602445503058716746684655798114363859792707788456385659252692409041314322260820662569170916132226260319211091298523817343197694257801355257560380022911095274821,
    60 * j + 23044637378922115912624271644395534196605324194957134754784233881655446180988505171005486614193162470697336050558954129718538506442349293177547453098284872954725213787823682587664479867451451069637370192237185646991167673871598030931120811358966508916749745626945, ?_⟩
  push_cast
  ring

theorem c70_i13 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 13) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 58052700607012106780744683979146068376662188291811626156133060384398753956726683632270068093791579734026243359787872276627046863470729220718277199737420938293560172839,
    96 * j + 464421604856096854245957471833168547013297506334493009249064483075190031653813469058160544750332637872209946881052287539016943794927804915204427701113919189318472604515,
    54 * j + 261237152731554480513351077906157307694979847313152317702598771729794392805270076345215306422062108803118095120735667004390240405237254362441976291146025632579970454266,
    90 * j + 435395254552590800855585129843595512824966412188587196170997952882990654675450127242025510703436848005196825200928658096618828116138592763632917869783488533243224980674, ?_⟩
  push_cast
  ring

theorem c70_i23 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 23) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 307929030408153854068172333061571482678010821286108169677532718125898026338439582288159786917895121,
    96 * j + 2463432243265230832545378664492571861424086570288865357420261745057584578028376483010081023914450381,
    54 * j + 1385680636836692343306775498777071672051048695787486763548897231592145475022000678776007049856191095,
    90 * j + 2309467728061153905511292497961786120085081159645811272581495385992362047128160368883896934361863997, ?_⟩
  push_cast
  ring

theorem c70_i33 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 33) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 114455183951531136242340876518443429056364054599962485983418382232834851860247023950985328812190720363409316306454735627939985205959960669148816705457204758831808042593973219186635112140993921068340237214119042835203,
    96 * j + 915641471612249089938727012147547432450912436799699887867347057862678814881976191607882630497525762907274530451637885023519881647679685353190568117891112120755781395064151672694383594575791487566718165388632928980487,
    54 * j + 515048327781890113090533944332995430753638245699831186925382720047756833371111607779433979654858241635341923379046310325729933426819823011169696368894666733019234068179111171126297825726054096874863756074731745989064,
    90 * j + 858413879636483521817556573888325717922730409499718644875637866746261388951852679632389966091430402725569872298410517209549889044699705018616156884984380073663330265707958738779016074560694287353285542427969931401028, ?_⟩
  push_cast
  ring

theorem c70_i43 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 43) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 1641206992799976414010797571372493438223352212131245733808230173567417551179276507273345005750292863169121181107499032569259172672721619714745936575259175129155779971150499289947167615724583433609541387375046663156266066559739864191602119,
    72 * j + 19694483913599716968129570856469921258680226545574948805698762082809010614151318087280140069003514358029454173289988390831110072072659436576951238903110101551492592281474331393766605485653511655745062187719269369841295033989271918292954659,
    54 * j + 14770862935199787726097178142352440944010169909181211604274071562106757960613488565460105051752635768522090629967491293123332554054494577432713429177332576163584458959773047445357596451093140028044320767572768628219593718815073243512304915,
    60 * j + 16412069927999764140107975713724934382233522121312457338082301735674175511792765072733450057502928631691211811074990325692591726727216197147459365752591751292937478927618373769183730450112859195893085142455555770345156597369939633738803749, ?_⟩
  push_cast
  ring

theorem c70_i53 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 53) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 77357901413069079113,
    72 * j + 928294816957415305127,
    54 * j + 696221112718048841221,
    60 * j + 773579014131189168785, ?_⟩
  push_cast
  ring

theorem c70_i63 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 63) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 6532949689175000436075284826929945760136008119192226824127774878176690123015410070018336000314173097024958154022296870572113137873173505433139170910310848589118439059868933003861355179778877849404121260372410490778547075667925883176093707723662957962430268828340791388910693630349868738675596771417308453854381614679,
    96 * j + 52263597513400003488602278615439566081088064953537814593022199025413520984123280560146688002513384776199665232178374964576905102985388043465113367282486788712947512478951464030890841438231022795232970082979284065753771814070858703373467182309499883684932099743405037107602039270826502991591290855884461411815586779835,
    54 * j + 29398273601287501962338781721184755920612036536365020708574986951795105553569345315082512001413778936612311693100335917574509120429280774449126269096398818651032975769410198517376098309004950322318545671675847279385047620391326443229686752787665231514636629575918079770204203082335686212641021727145273430983538212146,
    90 * j + 48997122668812503270564636201974593201020060893941701180958311586325175922615575525137520002356298227687186155167226529290848534048801290748543781827331364418388292949016997528960163848341583870530909452793078814070626290902729287532032651228114392455585651617669725349845441680816860700347333716859218699246849541834, ?_⟩
  push_cast
  ring

theorem c70_i73 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 73) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 7575011708507797690931,
    96 * j + 60600093668063776001911,
    54 * j + 34087552688285946915040,
    90 * j + 56812587813809760653932, ?_⟩
  push_cast
  ring

theorem c70_i0 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 0) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 29444852835975890716806762714001050669443055340350703340469985081750685045964132632061712510332358099625156944879915335,
    96 * j + 235558822687807125734454101712008405355544442722805626723759880654005480367713280313051666001983346564316719632535231263,
    54 * j + 132501837761891508225630432213004728012493749031578165032114932867878082706838731640528833252474511393956897231402505178,
    90 * j + 220836396269819180376050720355007880020822915052630275053524888113130137844731195679051723791549469910902543013177493090, ?_⟩
  push_cast
  ring

theorem c70_i10 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 10) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 8526351749156896781500381321470602415566353870955273797602703913983717601005717055316289393414324799965770647730630062680132685640351437370354688921403906362181448791642733821397261726294118121621864672723128808554548413332815818535535509910214068485065176021043031884372656000516294187717814654397608785903773374536968699719223784034842872298,
    72 * j + 102316220989882761378004575857647228986796246451463285571232446967804611212068604663795472720971897599589247772767560752161592227684217248444256267056846876346177385499712805856767140715529417459462376072677545702654580959993790103560871027047256560965709780639806043263385964465257185626045795118628649066858669986877387196791138558721872901707,
    54 * j + 76737165742412071033503431893235421740097184838597464178424335225853458409051453497846604540728923199691935829575670564121194170763162936333192200292635157259633039124784604392575355536647063094596782054508159276990935719995342571611411331859003952496161029738928971744212531647042635020883669106994137848865655153129173937717884855062491761126,
    60 * j + 85263517491568967815003813214706024155663538709552737976027039139837176010057170553162893934143247999657706477306300626801326856403514373703546889214039063621814487916427338213972617262941181216218646727231288085545484133328158424307766455241358386953582301792998665505307364755870975876467351140703979086554341840814176360824945029799227080669, ?_⟩
  push_cast
  ring

theorem c70_i20 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 20) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 16457429640665967188,
    72 * j + 197489155688339864687,
    54 * j + 148116866766262102336,
    60 * j + 164574296406943761929, ?_⟩
  push_cast
  ring

theorem c70_i30 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 30) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 108620350405531816938140518126455796821897661,
    72 * j + 1303444204866381803257686217583128931736673163,
    54 * j + 977583153649786352443264663185931553789873593,
    60 * j + 1086203504055318169381405181320365661099230721, ?_⟩
  push_cast
  ring

theorem c70_i40 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 40) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 15453,
    72 * j + 188867,
    54 * j + 141721,
    60 * j + 157329, ?_⟩
  push_cast
  ring

theorem c70_i50 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 50) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 1680673041983425041275493786290956129290124532475455328984360266243916459533897660869168405765273201748151587755200130561637152238353200044106626135245262495518565004984438713848301466902170656809704422335044612421946139,
    96 * j + 13445384335867400330203950290327649034320996259803642631874882129951331676271181286953347246122185613985212702041601044493097217906825600352853009969345366232495247406411496844279152086475275660798230619527905890151157475,
    54 * j + 7563028688925412685739722038309302581805560396139548980429621198097624067902539473911257825943729407866682144898400587527367185072589400198479818059411457215982711741526879586187333080155759200071345504540248137825111876,
    90 * j + 12605047814875687809566203397182170969675933993565914967382701996829373446504232456518763043239549013111136908164000979212278641787649000330799696861693630093361146422211572002265254046722945584825808312980995498509111272, ?_⟩
  push_cast
  ring

theorem c70_i60 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 60) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 832434974963640637903057885737352946277008553643282971148228592954523583504512762894717316599031740730227481771022231948449509490656485263968737999714156920900438330509180407873495244121429,
    72 * j + 9989219699563687654836694628848235355324102643719395653778743115454283002054153154736607799188380888762729781252266783381394243340171661005960178787356142208004217039768592711942878145897859,
    54 * j + 7491914774672765741127520971636176516493076982789546740334057336590712251540614866052455849391285666572047335939200087536045679715065905521319958491742595498533081157974298195393916230233425,
    60 * j + 8324349749636406379030578857373529462770085536432829711482285929545235835045127628947173165990317407302274817710222319484495204935550373228953178455478483994923281182612683771007407336045057, ?_⟩
  push_cast
  ring

theorem c70_i70 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 70) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 316850960090434222429448327624616364823489832948894855027283219713644292035743239085631206461442687755809489166951669525274671134965606879397011396058650256058470119484834257940636245037526744541478781207830910991808041657949829584796503074588251109095087590898625218788232761719609464877,
    96 * j + 2534807680723473779435586620996930918587918663591158840218265757709154336285945912685049651691541502046475913335613356202197369079724855035176091168469202048467760955878674063525089960300214004738046699570672210810477750063965778025720998714783864089112361513766600937342776020189481790669,
    54 * j + 1425829320406954000932517474310773641705704248270026847622774488711399314160844575885340429076492094901142701251282512863736020107345230957286551282263926152263115537681754160732863102668870380196204556815598710817920740921378966151193373552739004506762526625103165857443009186140598086037,
    90 * j + 2376382200678256668220862457184622736176173747116711412704624147852332190268074293142234048460820158168571168752137521439560033512242051595477585470439876920438525896136256934554771837781450628423170227168266284600879805192779298820787104113382945983117245516686612917253421547279988139119, ?_⟩
  push_cast
  ring

theorem c70_i80 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 80) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 2359879099647383120716107815202504722838487407449645166950138860787834286884142703603503776370795323236626468782620339200611372019092674787260454794773631303142628208610680451289538131118627124876711664731416267801701759040225246876519973022705,
    96 * j + 18879032797179064965728862521620037782707899259597161335601110886302674295073141628828030210966362585893011750260962713604890976152741398298083638358189050425141125036929524525483963865670160638320025574291765291344321228414018287886732531497473,
    54 * j + 10619455948413224043222485168411271252773193333523403251275624873545254290978642166215766993668578954564819109521791526402751174085917036542672046576481340864141877419626684622072566271978211756704447325592501382810936509567349040078396834312343,
    90 * j + 17699093247355373405370808614018785421288655555872338752126041455908757151631070277026278322780964924274698515869652544004585290143195060904453410960802234773569806450216175759738555707136891020517214045798333189545187485489752490845153175005085, ?_⟩
  push_cast
  ring

theorem c70_i7 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 7) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨60 * j + 337642373566826823361791606383947841983118254214557884508775529567429702851916536325209606904806132618027355129646733656477883935119634619997343773191560467388483698239273585701058979538611383786003974439282464763102152785872203698432410768696289499192773782668956715041230025982771650824072168475448567381859393255913231495250525470440658043675224017976804464796291,
    162 * j + 911634408630432423076837337236659173354419286379306288173693929832060197700174648078065938642976558068673858850046180872490286624823013473992828187617213261948905985246038681392859244754250736222210730986062654860375812521854949985767509075481098025060488679971615076102815608851555753052800608349304077464048450178596220627654816490734895885070300356581563461044260,
    114 * j + 641520509776970964387404052129500899767924683007659980566673506178116435418641419017898253119131651974251974746328793947307979476727305777994953169063964888038119026654619812832012061123361629193407551434636683049894090293157187027021580460523458432375050949245964774046414074068604705756147626591784857605252848168045563357538185691556583315052857034914395896436208,
    144 * j + 810341696560384376068299855321474820759483810114938922821061270961831286844599687180503056571534718283265652311152160775546921444287123087993625055659745121732360875774256605682541550892667321086409538654277915431445166686093288876237785844872189090453090682792378087764444619292178837291544387386377075718716981453339443776066195718989372096961267312745734880151777, ?_⟩
  push_cast
  ring

theorem c70_i17 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 17) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 32447037212714592944038328627151845679826206170572286399647007800498,
    72 * j + 389364446552575115328459943525822148157914478413761458525826600080287,
    54 * j + 292023334914431336496344957644366611118435858900651489274803614122446,
    60 * j + 324470372127145929440383286271518456798262065267994516828595846754437, ?_⟩
  push_cast
  ring

theorem c70_i27 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 27) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨12 * j + 877151453032869831979910335834614100519929850375350979536405585030918105034488312250883135057533299493357807528614983484348306816713685147890622539487324225814303773678682926097800823973972557591862928567772105428422652142844175673418035153174367123968641966459626982824185863704689265387124001097390420772503163159905329306108634551701069605779590905254022863,
    96 * j + 7017211624262958655839282686676912804159438803002807836291244680247344840275906498007065080460266395946862460228919867874786454533709481183124980315898593806514430189429463408782406591791780460734903428542176843427381217142753405387344281293363432731012543853095619102512390611309770301956342133861909281178537066651378751576947339796364147432149392018314039987,
    54 * j + 3947181538647914243909596511255763452339684326689079407913825132639131472655197405128974107758899847720110133878767425679567380675211583165507801427692959016164366981554073167440103707882876509163383178554974474427901934642798790530381158231070852230787307055919142533329485943564843351846039512698002671977938187348443633724097085662745544214083386687053243054,
    90 * j + 6578635897746523739849327518759605753899473877815132346523041887731885787758662341881623512931499746200183556464612376132612301125352638609179669046154931693607278302590121945733506179804794181938971964258290790713169891071331317550635263711097765408628061878794962013221246126761633968279301696642222761042588926845193988396760398166193941954278259549591545070, ?_⟩
  push_cast
  ring

theorem c70_i37 (j : ℕ) :
    ∃ x y z m : ℕ, ((108 * (83 * j + 37) + 70 : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  refine ⟨6 * j + 73276,
    72 * j + 885083,
    54 * j + 663688,
    60 * j + 737665, ?_⟩
  push_cast
  ring

/-- The class `n ≡ 70 (mod 108)`, split by the residue of `n` modulo `83`. -/
theorem class_70 (n : ℕ) (h : n % 108 = 70) :
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  apply order_sub
  obtain ⟨t, rfl⟩ : ∃ t, n = 108 * t + 70 := ⟨n / 108, by omega⟩
  obtain ⟨j, i, hi, rfl⟩ : ∃ j i : ℕ, i < 83 ∧ t = 83 * j + i :=
    ⟨t / 83, t % 83, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases i
  · exact c70_i0 j
  · exact c70_i1 j
  · exact c70_i2 j
  · exact c70_i3 j
  · exact c70_i4 j
  · exact c70_i5 j
  · exact c70_i6 j
  · exact c70_i7 j
  · exact c70_i8 j
  · exact c70_i9 j
  · exact c70_i10 j
  · exact c70_i11 j
  · exact c70_i12 j
  · exact c70_i13 j
  · exact c70_i14 j
  · exact c70_i15 j
  · exact c70_i16 j
  · exact c70_i17 j
  · exact c70_i18 j
  · exact c70_i19 j
  · exact c70_i20 j
  · exact c70_i21 j
  · exact c70_i22 j
  · exact c70_i23 j
  · exact c70_i24 j
  · exact c70_i25 j
  · exact c70_i26 j
  · exact c70_i27 j
  · exact c70_i28 j
  · exact c70_i29 j
  · exact c70_i30 j
  · exact c70_i31 j
  · exact c70_i32 j
  · exact c70_i33 j
  · exact c70_i34 j
  · exact c70_i35 j
  · exact c70_i36 j
  · exact c70_i37 j
  · exact c70_i38 j
  · exact c70_i39 j
  · exact c70_i40 j
  · exact c70_i41 j
  · exact c70_i42 j
  · exact c70_i43 j
  · exact c70_i44 j
  · exact c70_i45 j
  · exact c70_i46 j
  · exact c70_i47 j
  · exact c70_i48 j
  · exact c70_i49 j
  · exact c70_i50 j
  · exact c70_i51 j
  · exact c70_i52 j
  · exact c70_i53 j
  · exact c70_i54 j
  · exact c70_i55 j
  · exact c70_i56 j
  · exact c70_i57 j
  · exact c70_i58 j
  · exact c70_i59 j
  · exact c70_i60 j
  · exact c70_i61 j
  · exact c70_i62 j
  · exact c70_i63 j
  · exact c70_i64 j
  · exact c70_i65 j
  · exact c70_i66 j
  · exact c70_i67 j
  · exact c70_i68 j
  · exact c70_i69 j
  · exact c70_i70 j
  · exact c70_i71 j
  · exact c70_i72 j
  · exact c70_i73 j
  · exact c70_i74 j
  · exact c70_i75 j
  · exact c70_i76 j
  · exact c70_i77 j
  · exact c70_i78 j
  · exact c70_i79 j
  · exact c70_i80 j
  · exact c70_i81 j
  · exact c70_i82 j

theorem small_92 (k : ℕ) (hhi : k < 36) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((432 * k + (18 * 5 + 2) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨5, 1, 6, 0, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 7, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 0, 13, 8, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 12, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 9, 12, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 13, 1, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 13, 1, by norm_num, by norm_num⟩
  · exact ⟨12, 7, 18, 11, by norm_num, by norm_num⟩
  · exact ⟨14, 13, 16, 1, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 17, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 17, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 18, 0, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 19, 7, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 20, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 19, 3, by norm_num, by norm_num⟩
  · exact ⟨20, 7, 29, 20, by norm_num, by norm_num⟩
  · exact ⟨18, 21, 22, 17, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 21, 0, by norm_num, by norm_num⟩
  · exact ⟨26, 9, 30, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 22, 4, by norm_num, by norm_num⟩
  · exact ⟨9, 10, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨11, 10, 23, 8, by norm_num, by norm_num⟩
  · exact ⟨2, 17, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 16, 23, 11, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨24, 1, 30, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 24, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 9, 24, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 23, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 24, 8, by norm_num, by norm_num⟩
  · exact ⟨9, 7, 25, 3, by norm_num, by norm_num⟩

theorem small_200 (k : ℕ) (hhi : k < 21) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((432 * k + (18 * 11 + 2) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨2, 0, 6, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 7, 3, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 10, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 10, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 12, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 7, 15, 3, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 14, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 15, 3, by norm_num, by norm_num⟩
  · exact ⟨12, 4, 18, 8, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 16, 4, by norm_num, by norm_num⟩
  · exact ⟨15, 13, 19, 9, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 18, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨12, 16, 16, 6, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 18, 3, by norm_num, by norm_num⟩
  · exact ⟨12, 13, 19, 6, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 16, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 1, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 19, 0, by norm_num, by norm_num⟩

theorem small_308 (k : ℕ) (hhi : k < 35) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((432 * k + (18 * 17 + 2) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨3, 0, 7, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 9, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 6, 13, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 12, 0, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 12, 2, by norm_num, by norm_num⟩
  · exact ⟨4, 7, 13, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 15, 3, by norm_num, by norm_num⟩
  · exact ⟨12, 13, 15, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 12, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 16, 3, by norm_num, by norm_num⟩
  · exact ⟨7, 10, 16, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 15, 0, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 9, 18, 5, by norm_num, by norm_num⟩
  · exact ⟨20, 13, 23, 2, by norm_num, by norm_num⟩
  · exact ⟨4, 1, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨23, 6, 27, 8, by norm_num, by norm_num⟩
  · exact ⟨20, 3, 25, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 21, 8, by norm_num, by norm_num⟩
  · exact ⟨14, 17, 19, 8, by norm_num, by norm_num⟩
  · exact ⟨17, 4, 24, 3, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨18, 3, 25, 2, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 22, 5, by norm_num, by norm_num⟩
  · exact ⟨21, 9, 28, 14, by norm_num, by norm_num⟩
  · exact ⟨12, 7, 24, 11, by norm_num, by norm_num⟩
  · exact ⟨17, 18, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 24, 5, by norm_num, by norm_num⟩
  · exact ⟨15, 19, 22, 12, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 22, 1, by norm_num, by norm_num⟩
  · exact ⟨14, 8, 25, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 24, 0, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 24, 2, by norm_num, by norm_num⟩
  · exact ⟨10, 4, 25, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 2, 25, 5, by norm_num, by norm_num⟩

theorem small_380 (k : ℕ) (hhi : k < 33) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((432 * k + (18 * 21 + 2) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨3, 4, 7, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 6, 9, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 10, 10, 3, by norm_num, by norm_num⟩
  · exact ⟨9, 6, 13, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 13, 6, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 13, 0, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 16, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 15, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 10, 15, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 13, 1, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 15, 0, by norm_num, by norm_num⟩
  · exact ⟨20, 15, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 9, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨9, 13, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨7, 16, 16, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 4, 23, 11, by norm_num, by norm_num⟩
  · exact ⟨7, 13, 19, 5, by norm_num, by norm_num⟩
  · exact ⟨9, 10, 21, 8, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 21, 3, by norm_num, by norm_num⟩
  · exact ⟨14, 15, 21, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 17, 19, 5, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨7, 10, 22, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 15, 21, 8, by norm_num, by norm_num⟩
  · exact ⟨11, 19, 19, 7, by norm_num, by norm_num⟩
  · exact ⟨11, 15, 22, 6, by norm_num, by norm_num⟩
  · exact ⟨11, 13, 23, 5, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 23, 8, by norm_num, by norm_num⟩
  · exact ⟨12, 0, 25, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 11, 25, 2, by norm_num, by norm_num⟩

theorem small_416 (k : ℕ) (hhi : k < 43) :
    ∃ m x y z : ℕ, z ≤ m ∧ ((432 * k + (18 * 23 + 2) : ℕ) : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  interval_cases k
  · exact ⟨2, 6, 6, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 10, 3, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 12, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 12, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 13, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 12, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 10, 13, 4, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 12, 2, by norm_num, by norm_num⟩
  · exact ⟨6, 0, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 7, 17, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 18, 6, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 16, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 18, 2, by norm_num, by norm_num⟩
  · exact ⟨8, 5, 19, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨11, 9, 21, 11, by norm_num, by norm_num⟩
  · exact ⟨6, 16, 16, 6, by norm_num, by norm_num⟩
  · exact ⟨0, 16, 16, 0, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 19, 6, by norm_num, by norm_num⟩
  · exact ⟨0, 13, 19, 0, by norm_num, by norm_num⟩
  · exact ⟨17, 16, 22, 7, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 18, 0, by norm_num, by norm_num⟩
  · exact ⟨8, 12, 21, 5, by norm_num, by norm_num⟩
  · exact ⟨14, 19, 20, 11, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 22, 6, by norm_num, by norm_num⟩
  · exact ⟨0, 10, 22, 0, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 20, 2, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 24, 2, by norm_num, by norm_num⟩
  · exact ⟨14, 4, 25, 1, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 24, 2, by norm_num, by norm_num⟩
  · exact ⟨12, 18, 22, 8, by norm_num, by norm_num⟩
  · exact ⟨4, 16, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨9, 6, 25, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 24, 2, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 25, 0, by norm_num, by norm_num⟩
  · exact ⟨14, 18, 24, 8, by norm_num, by norm_num⟩
  · exact ⟨20, 4, 32, 20, by norm_num, by norm_num⟩
  · exact ⟨6, 19, 22, 3, by norm_num, by norm_num⟩
  · exact ⟨5, 13, 25, 1, by norm_num, by norm_num⟩
  · exact ⟨8, 20, 22, 2, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 26, 2, by norm_num, by norm_num⟩

/-- The class `n ≡ 2 (mod 18)`, split by the residue modulo `432`. -/
theorem class_2 (n : ℕ) (h : n % 18 = 2) :
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  obtain ⟨k, i, hi, rfl⟩ : ∃ k i : ℕ, i < 24 ∧ n = 432 * k + (18 * i + 2) :=
    ⟨n / 432, n % 432 / 18, by omega, by omega⟩
  interval_cases i
  · -- n = 432k + 2
    refine ⟨12 * k + 41, 4 * k + 4, 12 * k + 43, 4 * k + 22, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 20
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨24 * j + 14, 8 * j + 10, 24 * j + 13, 8 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨2, 1, 3, 0, by norm_num, by norm_num⟩
  · -- n = 432k + 38: in the class 38 (mod 108)
    exact class_38 _ (by omega)
  · -- n = 432k + 56
    refine ⟨12 * k + 2594, 2 * k + 396, 12 * k + 2596, 2 * k + 468, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 74
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨24 * j + 17, 8 * j + 11, 24 * j + 16, 8 * j + 2, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨3, 4, 4, 3, by norm_num, by norm_num⟩
  · -- n = 432k + 92
    by_cases hk : 36 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 36 := ⟨k - 36, by omega⟩
      refine ⟨6 * j + 56, 2 * j + 37, 6 * j + 52, 2 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 36 := by omega
      exact small_92 k hk'
  · -- n = 432k + 110
    refine ⟨12 * k + 44, 4 * k + 5, 12 * k + 46, 4 * k + 23, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 128
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨12 * j + 8, 4 * j + 9, 12 * j + 7, 4 * j, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨0, 4, 4, 0, by norm_num, by norm_num⟩
  · -- n = 432k + 146: in the class 38 (mod 108)
    exact class_38 _ (by omega)
  · -- n = 432k + 164: Dem'yanenko's identity of degree two, x - z = n and m - y = 9 n
    refine ⟨1886976 * k ^ 2 + 1432488 * k + 271868, 1886976 * k ^ 2 + 1432920 * k + 272032,
      628992 * k ^ 2 + 475624 * k + 89911, 628992 * k ^ 2 + 479512 * k + 91387, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 182
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨24 * j + 23, 8 * j + 13, 24 * j + 22, 8 * j + 4, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨3, 1, 6, 2, by norm_num, by norm_num⟩
  · -- n = 432k + 200
    by_cases hk : 21 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 21 := ⟨k - 21, by omega⟩
      refine ⟨4 * j + 32, 3 * j + 34, 4 * j + 14, 3 * j + 2, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 21 := by omega
      exact small_200 k hk'
  · -- n = 432k + 218
    refine ⟨12 * k + 47, 4 * k + 6, 12 * k + 49, 4 * k + 24, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 236
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨12 * j + 11, 4 * j + 10, 12 * j + 10, 4 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨8, 3, 9, 2, by norm_num, by norm_num⟩
  · -- n = 432k + 254: in the class 38 (mod 108)
    exact class_38 _ (by omega)
  · -- n = 432k + 272
    refine ⟨12 * k + 2600, 2 * k + 397, 12 * k + 2602, 2 * k + 469, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 290
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨6 * j + 2, 2 * j + 9, 6 * j + 1, 2 * j, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨3, 1, 7, 3, by norm_num, by norm_num⟩
  · -- n = 432k + 308
    by_cases hk : 35 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 35 := ⟨k - 35, by omega⟩
      refine ⟨6 * j + 53, 2 * j + 36, 6 * j + 49, 2 * j, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 35 := by omega
      exact small_308 k hk'
  · -- n = 432k + 326
    refine ⟨12 * k + 50, 4 * k + 7, 12 * k + 52, 4 * k + 25, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 344
    refine ⟨3 * k + 647, 1 * k + 180, 3 * k + 655, 1 * k + 252, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 362: in the class 38 (mod 108)
    exact class_38 _ (by omega)
  · -- n = 432k + 380
    by_cases hk : 33 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 33 := ⟨k - 33, by omega⟩
      refine ⟨3 * j + 35, 2 * j + 37, 3 * j + 19, 2 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 33 := by omega
      exact small_380 k hk'
  · -- n = 432k + 398
    refine ⟨24 * k + 11, 8 * k + 9, 24 * k + 10, 8 * k, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 416
    by_cases hk : 43 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 43 := ⟨k - 43, by omega⟩
      refine ⟨3 * j + 50, 1 * j + 36, 3 * j + 46, 1 * j, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 43 := by omega
      exact small_416 k hk'

/-- The class `n ≡ 16 (mod 18)`, split by the residue modulo `432`. -/
theorem class_16 (n : ℕ) (h : n % 18 = 16) :
    ∃ m x y z : ℕ, z ≤ m ∧ (n : ℤ) = x ^ 3 + y ^ 3 - (z ^ 3 + m ^ 3) := by
  obtain ⟨k, i, hi, rfl⟩ : ∃ k i : ℕ, i < 24 ∧ n = 432 * k + (18 * i + 16) :=
    ⟨n / 432, n % 432 / 18, by omega, by omega⟩
  interval_cases i
  · -- n = 432k + 16
    refine ⟨3 * k + 82, 1 * k + 8, 3 * k + 86, 1 * k + 44, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 34
    by_cases hk : 1 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨24 * j + 37, 8 * j + 7, 24 * j + 38, 8 * j + 16, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 1 := by omega
      interval_cases k
      · exact ⟨1, 2, 3, 0, by norm_num, by norm_num⟩
  · -- n = 432k + 52
    refine ⟨3 * k + 67, 2 * k + 31, 3 * k + 83, 2 * k + 67, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 70: in the class 70 (mod 108)
    exact class_70 _ (by omega)
  · -- n = 432k + 88
    refine ⟨24 * k + 16, 8 * k, 24 * k + 17, 8 * k + 9, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 106
    by_cases hk : 6 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
      refine ⟨12 * j + 34, 4 * j + 21, 12 * j + 32, 4 * j + 3, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 6 := by omega
      interval_cases k
      · exact ⟨3, 2, 5, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 3, 8, 0, by norm_num, by norm_num⟩
      · exact ⟨3, 8, 8, 3, by norm_num, by norm_num⟩
      · exact ⟨3, 5, 11, 3, by norm_num, by norm_num⟩
      · exact ⟨2, 8, 11, 1, by norm_num, by norm_num⟩
      · exact ⟨4, 10, 11, 1, by norm_num, by norm_num⟩
  · -- n = 432k + 124
    refine ⟨6 * k + 163, 2 * k + 36, 6 * k + 167, 2 * k + 72, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 142
    refine ⟨24 * k + 19, 8 * k + 1, 24 * k + 20, 8 * k + 10, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 160
    by_cases hk : 7 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
      refine ⟨6 * j + 22, 2 * j + 18, 6 * j + 20, 2 * j, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 7 := by omega
      interval_cases k
      · exact ⟨4, 2, 6, 0, by norm_num, by norm_num⟩
      · exact ⟨6, 8, 8, 6, by norm_num, by norm_num⟩
      · exact ⟨0, 8, 8, 0, by norm_num, by norm_num⟩
      · exact ⟨0, 5, 11, 0, by norm_num, by norm_num⟩
      · exact ⟨9, 6, 14, 7, by norm_num, by norm_num⟩
      · exact ⟨1, 5, 13, 1, by norm_num, by norm_num⟩
      · exact ⟨0, 2, 14, 0, by norm_num, by norm_num⟩
  · -- n = 432k + 178: in the class 70 (mod 108)
    exact class_70 _ (by omega)
  · -- n = 432k + 196
    refine ⟨24 * k + 22, 8 * k + 2, 24 * k + 23, 8 * k + 11, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 214
    by_cases hk : 5 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
      refine ⟨12 * j + 25, 4 * j + 18, 12 * j + 23, 4 * j, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 5 := by omega
      interval_cases k
      · exact ⟨1, 0, 6, 1, by norm_num, by norm_num⟩
      · exact ⟨4, 2, 9, 3, by norm_num, by norm_num⟩
      · exact ⟨6, 3, 11, 4, by norm_num, by norm_num⟩
      · exact ⟨1, 8, 10, 1, by norm_num, by norm_num⟩
      · exact ⟨1, 6, 12, 1, by norm_num, by norm_num⟩
  · -- n = 432k + 232
    by_cases hk : 8 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
      refine ⟨4 * j + 88, 3 * j + 56, 4 * j + 106, 3 * j + 88, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 8 := by omega
      interval_cases k
      · exact ⟨6, 0, 8, 4, by norm_num, by norm_num⟩
      · exact ⟨4, 6, 8, 0, by norm_num, by norm_num⟩
      · exact ⟨6, 2, 11, 3, by norm_num, by norm_num⟩
      · exact ⟨10, 11, 13, 10, by norm_num, by norm_num⟩
      · exact ⟨6, 8, 12, 4, by norm_num, by norm_num⟩
      · exact ⟨4, 9, 12, 1, by norm_num, by norm_num⟩
      · exact ⟨6, 8, 14, 6, by norm_num, by norm_num⟩
      · exact ⟨0, 8, 14, 0, by norm_num, by norm_num⟩
  · -- n = 432k + 250
    refine ⟨24 * k + 25, 8 * k + 3, 24 * k + 26, 8 * k + 12, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 268: Dem'yanenko's identity of degree two, x - z = n and m - y = 9 n
    refine ⟨1886976 * k ^ 2 + 2341032 * k + 726088, 1886976 * k ^ 2 + 2341464 * k + 726356,
      628992 * k ^ 2 + 778472 * k + 240867, 628992 * k ^ 2 + 782360 * k + 243279, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 286: in the class 70 (mod 108)
    exact class_70 _ (by omega)
  · -- n = 432k + 304
    refine ⟨24 * k + 28, 8 * k + 4, 24 * k + 29, 8 * k + 13, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 322
    by_cases hk : 5 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
      refine ⟨12 * j + 28, 4 * j + 19, 12 * j + 26, 4 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 5 := by omega
      interval_cases k
      · exact ⟨6, 3, 8, 1, by norm_num, by norm_num⟩
      · exact ⟨1, 3, 9, 1, by norm_num, by norm_num⟩
      · exact ⟨13, 2, 15, 0, by norm_num, by norm_num⟩
      · exact ⟨12, 11, 14, 9, by norm_num, by norm_num⟩
      · exact ⟨7, 9, 12, 4, by norm_num, by norm_num⟩
  · -- n = 432k + 340
    refine ⟨6 * k + 166, 2 * k + 37, 6 * k + 170, 2 * k + 73, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 358
    refine ⟨24 * k + 31, 8 * k + 5, 24 * k + 32, 8 * k + 14, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 376
    by_cases hk : 7 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
      refine ⟨6 * j + 25, 2 * j + 19, 6 * j + 23, 2 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 7 := by omega
      interval_cases k
      · exact ⟨16, 12, 14, 0, by norm_num, by norm_num⟩
      · exact ⟨6, 8, 8, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 8, 9, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 7, 11, 1, by norm_num, by norm_num⟩
      · exact ⟨10, 2, 16, 10, by norm_num, by norm_num⟩
      · exact ⟨5, 11, 11, 1, by norm_num, by norm_num⟩
      · exact ⟨4, 11, 12, 3, by norm_num, by norm_num⟩
  · -- n = 432k + 394: in the class 70 (mod 108)
    exact class_70 _ (by omega)
  · -- n = 432k + 412
    refine ⟨12 * k + 19, 4 * k, 12 * k + 20, 4 * k + 9, by omega, ?_⟩
    push_cast
    ring
  · -- n = 432k + 430
    by_cases hk : 5 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
      refine ⟨12 * j + 31, 4 * j + 20, 12 * j + 29, 4 * j + 2, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 5 := by omega
      interval_cases k
      · exact ⟨1, 6, 6, 1, by norm_num, by norm_num⟩
      · exact ⟨10, 2, 13, 7, by norm_num, by norm_num⟩
      · exact ⟨4, 3, 11, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 0, 12, 1, by norm_num, by norm_num⟩
      · exact ⟨10, 8, 15, 9, by norm_num, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351338.main := by
  intro h4 h5 n
  have hcases : n % 6 = 0 ∨ n % 6 = 3 ∨ n % 18 = 1 ∨ n % 18 = 10 ∨ n % 18 = 8 ∨ n % 18 = 17 ∨
      n % 18 = 7 ∨ n % 18 = 11 ∨ n % 18 = 2 ∨ n % 18 = 16 ∨ n % 9 = 4 ∨ n % 9 = 5 := by
    omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
  · -- n = 6k
    obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k := ⟨n / 6, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, 0, 0, 0, le_refl 0, by norm_num⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨j + 1, j + 2, j, j + 1, le_refl _, ?_⟩
      push_cast
      ring
  · -- n = 6k + 3
    obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 3 := ⟨n / 6, by omega⟩
    by_cases hk : 4 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      refine ⟨2 * j + 4, j + 4, 2 * j + 3, j, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 4 := by omega
      interval_cases k
      · exact ⟨5, 4, 4, 0, by norm_num, by norm_num⟩
      · exact ⟨0, 1, 2, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 2, 2, 0, by norm_num, by norm_num⟩
      · exact ⟨12, 4, 13, 8, by norm_num, by norm_num⟩
  · -- n = 18k + 1
    obtain ⟨k, rfl⟩ : ∃ k, n = 18 * k + 1 := ⟨n / 18, by omega⟩
    refine ⟨3 * k + 26, 2 * k + 14, 3 * k + 30, 2 * k + 23, by omega, ?_⟩
    push_cast
    ring
  · -- n = 18k + 10
    obtain ⟨k, rfl⟩ : ∃ k, n = 18 * k + 10 := ⟨n / 18, by omega⟩
    refine ⟨3 * k + 32, k + 6, 3 * k + 33, k + 15, by omega, ?_⟩
    push_cast
    ring
  · -- n = 18k + 8
    obtain ⟨k, rfl⟩ : ∃ k, n = 18 * k + 8 := ⟨n / 18, by omega⟩
    by_cases hk : 14 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 14 := ⟨k - 14, by omega⟩
      refine ⟨3 * j + 13, j + 9, 3 * j + 12, j, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 14 := by omega
      interval_cases k
      · exact ⟨0, 0, 2, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 0, 3, 0, by norm_num, by norm_num⟩
      · exact ⟨3, 2, 4, 1, by norm_num, by norm_num⟩
      · exact ⟨1, 0, 4, 1, by norm_num, by norm_num⟩
      · exact ⟨4, 3, 5, 2, by norm_num, by norm_num⟩
      · exact ⟨3, 0, 5, 0, by norm_num, by norm_num⟩
      · exact ⟨2, 0, 5, 1, by norm_num, by norm_num⟩
      · exact ⟨6, 2, 7, 1, by norm_num, by norm_num⟩
      · exact ⟨0, 3, 5, 0, by norm_num, by norm_num⟩
      · exact ⟨3, 2, 6, 3, by norm_num, by norm_num⟩
      · exact ⟨1, 4, 5, 0, by norm_num, by norm_num⟩
      · exact ⟨7, 4, 8, 3, by norm_num, by norm_num⟩
      · exact ⟨0, 2, 6, 0, by norm_num, by norm_num⟩
      · exact ⟨2, 5, 5, 0, by norm_num, by norm_num⟩
  · -- n = 18k + 17
    obtain ⟨k, rfl⟩ : ∃ k, n = 18 * k + 17 := ⟨n / 18, by omega⟩
    by_cases hk : 11 ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 11 := ⟨k - 11, by omega⟩
      refine ⟨3 * j + 10, 2 * j + 10, 3 * j + 6, 2 * j + 1, by omega, ?_⟩
      push_cast
      ring
    · have hk' : k < 11 := by omega
      interval_cases k
      · exact ⟨7, 4, 8, 6, by norm_num, by norm_num⟩
      · exact ⟨0, 2, 3, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 3, 3, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 2, 4, 0, by norm_num, by norm_num⟩
      · exact ⟨1, 3, 4, 1, by norm_num, by norm_num⟩
      · exact ⟨6, 3, 8, 6, by norm_num, by norm_num⟩
      · exact ⟨0, 0, 5, 0, by norm_num, by norm_num⟩
      · exact ⟨2, 3, 5, 1, by norm_num, by norm_num⟩
      · exact ⟨3, 4, 5, 1, by norm_num, by norm_num⟩
      · exact ⟨4, 3, 6, 0, by norm_num, by norm_num⟩
      · exact ⟨3, 2, 6, 0, by norm_num, by norm_num⟩
  · exact class_7 n h
  · exact class_11 n h
  · exact class_2 n h
  · exact class_16 n h
  · exact h4 n h
  · exact h5 n h

end OMA.R_oeis_a351338_R4
