import OMAStatements.S_oeis_a114784

/-!
# Third decomposition of A114784

`oeis-a114784` claims `HasPrime n ↔ (n ≠ 1 ∧ n ≠ 3)` for `n ≥ 1`. The first reduction splits the
positive direction by the residue of `prime n` modulo three, and the second splits the equivalence
into its two directions; this one splits at `n = 3`. For `n ≤ 3` the equivalence is a finite
check: the two exceptions fail and `n = 2` succeeds. For `n ≥ 4` the right-hand side is automatic,
so the whole equivalence becomes the single existence statement `HasPrime n`. The finite check and
the unbounded existence claim are independent obligations.
-/

namespace OMA.R_oeis_a114784_R3

open OMA.S_oeis_a114784

/-- The finite part: the equivalence holds at `n = 1, 2, 3`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 3 → (HasPrime n ↔ (n ≠ 1 ∧ n ≠ 3))

/-- The unbounded part: every `n ≥ 4` has a prime of the required shape. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → HasPrime n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a114784.main := by
  intro h1 h2
  intro n hn
  by_cases h3 : n ≤ 3
  · exact h1 n hn h3
  · have hn4 : 4 ≤ n := by omega
    exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => h2 n hn4⟩

end OMA.R_oeis_a114784_R3
