import OMAStatements.S_oeis_a188788

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a188788.R1: the denominator-cleared series and the order-5 recurrence of A188788

A188788 counts the 5-step self-avoiding walks on an `n x n x n x n` box.  Its generating
function is stated after multiplying by its denominator, and the same denominator gives a
recurrence of order five.  These are the two conjuncts of `main`:

* `H1`: `(1-x)^5 A(x)` has the numerator `1536, 31728, 36048, -7016, 2440, 184, -216` on
  the coefficients where it is supported.
* `H2`: `a(k+8) = 5a(k+7) - 10a(k+6) + 10a(k+5) - 5a(k+4) + a(k+3)` for every `k`.

`H1` fixes the first values together with the numerator; `H2` is the recurrence that carries the
sequence past them.  Both are stated with the index shift the entry uses.
-/

namespace OMA.R_oeis_a188788_R1

open OMA.S_oeis_a188788

/-- Step H1: the identity (1-x)^5 A(x) = numerator -/
def H1 : Prop :=
  (∀ n : ℕ, lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n = numerator n)

/-- Step H2: the order-5 recurrence -/
def H2 : Prop :=
  (∀ k : ℕ, sequence (k+8) = 5*sequence (k+7) - 10*sequence (k+6) + 10*sequence (k+5) - 5*sequence (k+4) + sequence (k+3))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188788.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a188788_R1
