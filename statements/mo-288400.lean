import Mathlib

/-!
# Can knot non-equivalence be a proof-of-work for a cryptocurrency?

Source: https://mathoverflow.net/questions/288400
Credit: @tempico

## What the source asks, and what is stated here

The source asks whether the hashing resources spent by cryptocurrency miners could
be repurposed as evidence that two knots K1 and K2, given as grid diagrams G1 and
G2 of a common dimension (written D-bar in the source, `n` below), are far apart:
miners use a merkle root of financial transactions to seed a sequence of random
grid moves, apply it to one of G1 or G2 while keeping the dimension at most
D-bar + k for some small k, hash the resulting diagram G3, and win if the hash
begins with d zeros. The question (a blockquote in the source) is whether one can
hope for estimates of the probability that two grid diagrams of dimension D-bar
represent different knots, or equivalent knots that cannot be converted to one
another without increasing the grid dimension too much, and how big d then needs
to be.

The source fixes no distribution for its promised random choices (random hash
function, random knots, random grid moves), no accuracy target for the estimates,
no metric threshold for far away, and no security definition of the scheme; the
proposal itself is hedged (maybe, at least in theory, or something similar). The
headline question is therefore not a proposition with quantifiers, and it is not
formalizable as stated. In particular the source proposes no complexity
separation, and we do not invent a security definition the source does not make.

The one fully quantified mathematical assertion in the source, presented there as
an easy combinatorial exercise and the counting backbone of the proposal (the
space of grid diagrams equivalent to G1 or G2 is large from an approximate
counting perspective), reads:

  the number of grid diagrams of dimension D-bar is D-bar! * [D-bar! / e].

That assertion is what is stated below as `main`, with the bracket read as the
nearest integer.

## Encoding of grid diagrams

A grid diagram (as in the gridlink application the source points to) is an n by
n grid in which every row and every column contains exactly one X and exactly one
O, and no cell contains both an X and an O. It is the same data as a pair of
permutations x, o of Fin n, where x i is the column of the X of row i and o i is
the column of the O of row i: x and o being permutations says that each column
contains exactly one X and exactly one O, and the two marks of a row coincide,
which is forbidden, exactly when x i = o i. This pair-of-permutations encoding is
taken as the definition of `GridDiagram n`; rows and columns are labeled (the
grid is a fixed board), which is the convention in which the count of the source
is stated.

## The bracket, and the range of the dimension

The bracket [D-bar! / e] is the nearest integer to D-bar! / e. This reading is
forced by the counting exercise itself: for a fixed placement of the X marks, the
admissible placements of the O marks are the derangements relative to it, and the
derangement number !n satisfies the standard exact identity !n = round (n! / e)
(cf. Mathlib's `numDerangements`); a floor or a ceiling reading would already
fail at D-bar = 2, where the count is 2! * 1 = 2. In Mathlib the nearest-integer
function is `round : ℝ → ℤ` (halves toward positive infinity) and e is
`Real.exp 1` (Mathlib has no separate constant e). Since e is transcendental,
n! / e is never a half-integer, so the halving convention of `round` never
applies here. The bracket value is a nonnegative integer (n! / e > 0), and the
statement coerces it from ℤ to ℕ by `Int.toNat`, which truncates nothing here.

The source states no range for the dimension. At n = 0 the literal formula fails:
the empty grid is a single grid diagram, while 0! * [0! / e] = 1 * 0 = 0 (indeed
round (1 / e) = 0 while the derangement number !0 equals 1); no grid diagram of
the kind the source discusses has dimension 0. The statement below therefore
covers exactly the dimensions n with 1 ≤ n, which is the full range on which the
formula of the source is true.
-/

namespace OMA.S_mo_288400

open Equiv

/-- A grid diagram of dimension `n`: an `n × n` grid in which every row and every
column contains exactly one X and exactly one O, and no cell contains both an X
and an O; encoded as the pair of permutations giving, for each row, the column of
its X and the column of its O. -/
def GridDiagram (n : ℕ) : Type :=
  { p : Perm (Fin n) × Perm (Fin n) // ∀ i, p.1 i ≠ p.2 i }

instance {n : ℕ} :
    DecidablePred (fun p : Perm (Fin n) × Perm (Fin n) => ∀ i, p.1 i ≠ p.2 i) :=
  fun _ => Fintype.decidableForallFintype

instance (n : ℕ) : Fintype (GridDiagram n) := by
  show Fintype {p : Perm (Fin n) × Perm (Fin n) // ∀ i, p.1 i ≠ p.2 i}
  infer_instance

/-- The assertion of the source: the number of grid diagrams of dimension D-bar
(written `n` here) is D-bar! * [D-bar! / e], the bracket being the nearest
integer; see the module docstring for the reading of the bracket and the range of
the dimension. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    Fintype.card (GridDiagram n) =
      n.factorial * (round ((n.factorial : ℝ) / Real.exp 1)).toNat := by
  sorry

end OMA.S_mo_288400
