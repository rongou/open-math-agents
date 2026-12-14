import Mathlib

/-!
# Conjectural bound on gaps between values assumed by quadratic forms

Source: https://mathoverflow.net/questions/312415
Listed on the desk as https://lefttosolve.com/p/mo-312415

Let `D` be a discriminant, i.e. `D ≡ 0` or `D ≡ 1 (mod 4)`, and let `𝒮(D)` be the set of
positive integers `n` such that `f(x, y) = n` for some binary quadratic form `f` with integer
coefficients and discriminant `D` and some integers `x, y`. Dietmann and Elsholtz
(arXiv:1810.03203) showed that `𝒮(D)` has gaps of length `≫ log X / log log |D|` infinitely
often. By analogy with Cramér's conjecture for primes, the source asks for evidence for the
following conjecture: there is a positive number `c_D` such that every interval
`[X, X + c_D (log X)^2]` contains an element of `𝒮(D)`.

Which part is stated. `main` states that conjecture (the displayed claim at the end of the
question), for every discriminant `D`, with the constant allowed to depend on `D`, exactly with
the bound `c_D (log X)^2` that the source writes. (A sentence earlier in the question speaks of
"the square of the average gap", which with an average gap of `c_D √(log X)` would be of order
`log X`; the explicitly displayed conjecture says `(log X)^2`, and that is what is stated.)

Reading of the range of `X`. The source says "for any positive real number `X`". Taken
literally this is false for every `D` and every `c_D`, for a trivial reason: `𝒮(D)` consists of
integers, and for `X > 1` close to `1` the interval `[X, X + c_D (log X)^2]` lies inside the open
interval `(1, 2)`. As with Cramér's conjecture (`p_{n+1} - p_n = O((log p_n)^2)`), which the
source states in the same words, the intended meaning is a statement about all large `X`.
We state it for every real `X ≥ 2`. Since `c_D` is existentially quantified, this is equivalent
to "for all sufficiently large `X`": every square `x^2` lies in `𝒮(D)` (take the principal form
at `y = 0`), so on any bounded range `2 ≤ X ≤ X₀` the next element of `𝒮(D)` is within a bounded
distance of `X`, while `(log X)^2 ≥ (log 2)^2 > 0`; enlarging `c_D` covers that range. Any other
fixed threshold `X₀ > 1` would give an equivalent statement as well.

Conventions.
- A binary quadratic form with integer coefficients is `f(x, y) = a x^2 + b x y + c y^2` with
  `a b c : ℤ`; its discriminant is `b^2 - 4 a c`. As in the source, all such forms count:
  definite or indefinite, primitive or not (no primitivity condition is imposed).
- `𝒮(D)` is the set `S D : Set ℕ` of positive integers represented by at least one such form of
  discriminant `D` at some integer point `(x, y)`.
- "`D` is a discriminant" is `D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]`. Perfect squares (including `0`)
  are allowed, as in the source; for them `𝒮(D)` is all positive integers.
- The interval is the closed real interval `[X, X + c_D (log X)^2]`, `log` is `Real.log`, and
  `c_D > 0`.
-/

namespace OMA.S_mo_312415

/-- `S D` is the set `𝒮(D)` of the source: the positive integers `n` with
`a x^2 + b x y + c y^2 = n` for some integers `a, b, c, x, y` with `b^2 - 4 a c = D`, i.e. the
positive integers represented by some binary quadratic form with integer coefficients and
discriminant `D`. -/
def S (D : ℤ) : Set ℕ :=
  {n | 0 < n ∧ ∃ a b c x y : ℤ,
    b ^ 2 - 4 * a * c = D ∧ a * x ^ 2 + b * x * y + c * y ^ 2 = (n : ℤ)}

/-- For every discriminant `D` (`D ≡ 0` or `1 mod 4`) there is `c_D > 0` such that for every
real `X ≥ 2` the closed interval `[X, X + c_D (log X)^2]` contains an element of `𝒮(D)`. -/
theorem main :
    ∀ D : ℤ, (D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) →
      ∃ cD : ℝ, 0 < cD ∧ ∀ X : ℝ, 2 ≤ X →
        ∃ n ∈ S D, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + cD * Real.log X ^ 2 := by
  sorry

end OMA.S_mo_312415
