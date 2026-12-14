import Mathlib

/-!
# A261918: Numbers which in base 5 are neither palindromes nor the sum of two palindromes.

Source: https://oeis.org/A261918
Credit: @GodGMN

A261918 lists the natural numbers `n` (11, 17, 23, 51, 131, ...) that are not base-5 palindromes
and are not the sum of two base-5 palindromes. The entry comments: "The terms less than 20000,
and conjecturally all terms, are the sum of three base 5 palindromes." We state the conjectural
part: every term of A261918 is a sum of three base-5 palindromes.

Conventions: `IsPal5 m` means the base-5 digit list of `m` reads the same in both directions.
`0` has the empty digit list and counts as a palindrome (as in A029952). This choice does not
change the statement: a non-palindrome is a sum of two palindromes, one of them `0`, only if it
is itself a palindrome, and a term of the sequence cannot be a sum of three palindromes one of
which is `0`, since it would then be a sum of two palindromes.

Note on the data: the definition below follows the name of the entry literally. The DATA section
of the entry also lists 131 and 181, although 131 = 12 + 119 = 22_5 + 434_5 and
181 = 57 + 124 = 212_5 + 444_5 are sums of two base-5 palindromes; all other listed terms below
300 agree with `IsTerm`.

Literature: Cilleruelo, Luca and Baxter, "Every positive integer is a sum of three palindromes",
Math. Comp. 87 (2018), prove that in every base g ≥ 5 each positive integer is a sum of three
palindromes, which implies this statement.
-/

namespace OMA.S_oeis_a261918

/-- `m` is a palindrome in base 5 (A029952, including `0`). -/
def IsPal5 (m : ℕ) : Prop := (Nat.digits 5 m).reverse = Nat.digits 5 m

/-- `n` is a term of A261918: neither a base-5 palindrome nor a sum of two base-5 palindromes. -/
def IsTerm (n : ℕ) : Prop :=
  ¬ IsPal5 n ∧ ¬ ∃ u v : ℕ, IsPal5 u ∧ IsPal5 v ∧ u + v = n

theorem main :
    ∀ n : ℕ, IsTerm n → ∃ u v w : ℕ, IsPal5 u ∧ IsPal5 v ∧ IsPal5 w ∧ u + v + w = n := by
  sorry

end OMA.S_oeis_a261918
