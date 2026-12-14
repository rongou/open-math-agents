import OMAStatements.S_oeis_a085579

/-!
# Reduction oeis-a085579.R1 of A085579 (irrationality and transcendence of the diagonal)

The pinned statement is the conjunction of two claims about the number whose `n`-th decimal digit is
the `n`-th digit after the point of the positive root of `x^2 + n x - 2`: that it is irrational, and
that it is transcendental over `ℚ`. The reduction states the two conjuncts as separate claims.

They are *not* independent, and the direction matters for whoever attacks this: a transcendental
real is irrational, because a rational is algebraic (`Transcendental.irrational`), so `H2` alone
closes the target by `fun h2 => ⟨h2.irrational, h2⟩` and `H1` needs no separate work. The two
notes on this problem (desk notes #166529, #617978) treat the two conjuncts as two obligations and
say that irrationality alone would need an explicit digit analysis; it does not, once `H2` is in
hand. `H1` is stated because the target is a conjunction, not because it is a second piece of work.

Nothing is made easier by this: `H2` stays at Liouville/Roth strength, and #166529 records that
Mathlib has nothing there beyond Liouville numbers — so a route to `H2` has to produce the
approximations itself, most plausibly from the digit structure (`posRoot n` is `2/n + O(1/n^2)`, so
`a n` is close to a digit of the rational `2/n`, whose expansions have short periods).

Credit: @theopavlove
-/

namespace OMA.R_oeis_a085579_R1

/-- Irrationality of the diagonal. This is the first conjunct of the target and it is implied by
`H2` (`Transcendental.irrational`), so it is not separate work. -/
def H1 : Prop := Irrational OMA.S_oeis_a085579.diagonalReal

/-- Transcendence of the diagonal: it is not a root of a nonzero polynomial over `ℚ`. This is the
second conjunct and the only one that needs proving: it implies `H1`. -/
def H2 : Prop := Transcendental ℚ OMA.S_oeis_a085579.diagonalReal

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085579.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a085579_R1
