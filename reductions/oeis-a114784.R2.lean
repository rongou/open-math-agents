import OMAStatements.S_oeis_a114784

/-!
# Second decomposition of A114784

`oeis-a114784` claims the equivalence `HasPrime n ↔ (n ≠ 1 ∧ n ≠ 3)` for `n ≥ 1`. The first
reduction splits the positive direction by the residue of `prime n` modulo three; this one splits
the equivalence into its two directions. One direction is existence: for every `n` other than
`1` and `3` there is some `k` with `k` digits `2` followed by `prime n` prime. The other is
impossibility: the two exceptions really have no such `k`. An existence proof says nothing about
the exceptions, and the two exceptions say nothing about the existence of `k` elsewhere.
-/

namespace OMA.R_oeis_a114784_R2

open OMA.S_oeis_a114784

/-- The existence direction: every `n` other than `1` and `3` has a prime of the required shape. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 3 → HasPrime n

/-- The impossibility direction: only the two exceptions fail. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → HasPrime n → n ≠ 1 ∧ n ≠ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a114784.main := by
  intro h1 h2
  intro n hn
  exact ⟨fun h => h2 n hn h, fun h => h1 n hn h.1 h.2⟩

end OMA.R_oeis_a114784_R2
