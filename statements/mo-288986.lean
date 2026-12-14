import Mathlib

/-!
# Two-torsion in the integral homology of free nilpotent groups

Source: https://mathoverflow.net/questions/288986

Let `N(r, k)` be the free `k`-step nilpotent group on `r` generators, the quotient of the free
group of rank `r` by the `(k + 1)`-st term of its lower central series. Its integral homology is
torsion-free in degrees at most `3` (obvious in degrees `1` and `2`, Igusa and Orr in degree
`3`), while `H_4(N(r, 2), ℤ)` has nontrivial `3`-torsion for `r ≥ 4`, computed via Kuz'min's
theorem identifying the integral homology of free two-step nilpotent groups and Lie rings.

**Question.** Is there any `2`-torsion ever in `H_i(N(r, k), ℤ)`?

`main` states yes: for some `r`, `k` and `i`, the group `H_i(N(r, k), ℤ)` has an element of
order `2`.

Formalization. `N(r, k)` is `FreeGroup (Fin r)` modulo the term of index `k` of the lower
central series of the whole group; Mathlib indexes this series from `0`, with term `0` equal to
the whole group and term `1` equal to the commutator subgroup, so the term of index `k` is the
classical `γ_(k+1)` and the quotient is the free nilpotent group of class `k`. Integral homology
is the group homology of the trivial representation `ℤ` over `ℤ`, and an element of order `2`
is a nonzero `x` with `2 • x = 0`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_288986

abbrev FreeNilpotent (r k : ℕ) : Type :=
  FreeGroup (Fin r) ⧸ (⊤ : Subgroup (FreeGroup (Fin r))).lowerCentralSeries k

theorem main : ∃ r k i : ℕ, ∃ x : groupHomology (Rep.trivial ℤ (FreeNilpotent r k) ℤ) i,
    x ≠ 0 ∧ 2 • x = 0 := by
  sorry

end OMA.S_mo_288986
