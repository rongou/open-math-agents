import Mathlib

/-!
# A271082: existence of the `(3x + 1)`-polynomials

Source: https://oeis.org/A271082
Credit: @markbentzjr

A271082 is the triangle of coefficients of the `(3x + 1)`-polynomials. For an odd positive
integer `x`, one follows the accelerated Collatz trajectory in which every factor of `2` is
removed from `3 * x + 1` at each step. If the trajectory reaches `1`, the recorded division
exponents determine the coefficients displayed in the OEIS examples. The open content needed
for these polynomials to exist for every odd positive input is therefore the odd-input form of
the Collatz termination conjecture.

Conventions:
- `twoAdicExponent n` is the exact exponent of the largest power of `2` dividing `n` (with the
  totalized value `0` at `n = 0`; only positive arguments occur here).
- `compressedOddStep` is the fully accelerated odd Collatz step `(3 * x + 1) / 2 ^ e`, where
  `e` is that exact exponent. This is the iteration used in the OEIS examples, not the milder
  map dividing only one factor of `2`.
- An exponent trail ends immediately when `1` is first reached. Thus trailing spurious iterations
  of the fixed point `1` are not allowed.
- `coefficientsFromTrail` lists polynomial coefficients from the leading term downward. The
  input `x = 1` is the exceptional row `z - 3`, exactly as displayed on the OEIS page. For
  `x ≠ 1` and exponents `[e₁, ..., eₚ]`, the leading coefficient is `x`; for `1 ≤ j < p`, the
  coefficient in position `j` is `2 ^ (e₁ + ... + e_{j-1})` (with the empty sum `0` at `j = 1`);
  and the constant term is `2 ^ (e₁ + ... + e_{p-1}) - 2 ^ (e₁ + ... + eₚ)`.
  This is the ordering consistently shown by the OEIS examples and Maple program; the prose's
  compressed general-shape formula is ambiguous.
- The first conjunct of the main theorem is the Collatz termination content. The second conjunct
  is the displayed factor-at-`3` property of the resulting polynomial, written as evaluation at
  `3` rather than as a separate divisibility assertion.
-/

namespace OMA.S_oeis_a271082

/-- The exponent of the largest power of `2` dividing `n`, totalized to `0` at `n = 0`. -/
def twoAdicExponent (n : ℕ) : ℕ :=
  Nat.findGreatest (fun e => 2 ^ e ∣ n) n

/-- The fully accelerated Collatz step used to produce the odd trajectory. -/
def compressedOddStep (x : ℕ) : ℕ :=
  (3 * x + 1) / 2 ^ twoAdicExponent (3 * x + 1)

/-- `es` is the exact list of division exponents along the accelerated odd Collatz trajectory
of `x`, stopping at the first arrival at `1`. -/
def IsExponentTrail : ℕ → List ℕ → Prop
  | x, [] => x = 1
  | x, e :: es =>
      x ≠ 1 ∧ e = twoAdicExponent (3 * x + 1) ∧
        IsExponentTrail (compressedOddStep x) es

/-- The coefficients, from highest to lowest degree, of the `(3x + 1)`-polynomial determined
by an exponent trail. -/
def coefficientsFromTrail (x : ℕ) (es : List ℕ) : List ℤ :=
  if x = 1 then
    [1, -3]
  else
    let p := es.length
    (List.range (p + 1)).map fun j =>
      if j = 0 then
        (x : ℤ)
      else if j = p then
        (2 : ℤ) ^ (es.dropLast.sum) - (2 : ℤ) ^ (es.sum)
      else
        (2 : ℤ) ^ ((es.take (j - 1)).sum)

/-- Horner evaluation of a polynomial whose coefficients are listed from highest to lowest
degree. -/
def evalHighToLowAux (z : ℤ) : List ℤ → ℤ → ℤ
  | [], acc => acc
  | c :: cs, acc => evalHighToLowAux z cs (acc * z + c)

/-- Evaluate a high-to-low coefficient list at `z`. -/
def evalHighToLow (coeffs : List ℤ) (z : ℤ) : ℤ :=
  evalHighToLowAux z coeffs 0

/-- The sharp elementary content of the OEIS construction: every odd positive integer has a
terminating accelerated Collatz exponent trail, and its associated polynomial has `3` as a
root. -/
theorem main : ∀ x : ℕ, 0 < x → x % 2 = 1 →
    ∃ es : List ℕ, IsExponentTrail x es ∧
      evalHighToLow (coefficientsFromTrail x es) 3 = 0 := by
  sorry

end OMA.S_oeis_a271082
