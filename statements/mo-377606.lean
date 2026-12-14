import Mathlib

/-!
# Irredundant bases of the symmetric group all have size n - 1

Source: https://mathoverflow.net/questions/377606, the answer (score 2) on IBIS groups. The
answer defines, for a permutation group `G` on a finite set `Ω`, a base as a sequence of points
`(x_1, ..., x_k)` whose pointwise stabiliser in `G` is trivial, and calls it irredundant if no
`x_i` is fixed by the stabiliser of `x_1, ..., x_{i-1}`. An IBIS group is one whose irredundant
bases all have the same size, and the answer gives as its first example: "the symmetric group
`S_n` with its natural action is perhaps the easiest". This file states that example with the
size made explicit: every irredundant base of `S_n` acting on `n` points has exactly `n - 1`
points.

Conventions: `Ω = Fin n`, `G = Equiv.Perm (Fin n)` acting by evaluation; a sequence is a
`List (Fin n)`; the stabiliser of `x_1, ..., x_{i-1}` is quantified as the permutations fixing
every entry of `l.take i` (the entries before position `i`, counting from `0`). For `n = 0`
the only list is empty and `n - 1 = 0` in `ℕ`.

Credit: @yhay81

Not stated here: the open problems the answer lists (which permutation groups are IBIS groups,
which matroids arise from them) and the other examples (`C_n`, `M_12`, `M_24`).
-/

namespace OMA.S_mo_377606

/-- Every irredundant base of the symmetric group `S_n` on `Fin n` has length `n - 1`. -/
theorem main :
    ∀ (n : ℕ) (l : List (Fin n)),
      (∀ g : Equiv.Perm (Fin n), (∀ x ∈ l, g x = x) → g = 1) →
      (∀ i : Fin l.length, ∃ g : Equiv.Perm (Fin n),
        (∀ x ∈ l.take i, g x = x) ∧ g (l.get i) ≠ l.get i) →
      l.length = n - 1 := by
  sorry

end OMA.S_mo_377606
