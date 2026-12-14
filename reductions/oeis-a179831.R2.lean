import OMAStatements.S_oeis_a179831

/-!
# Second decomposition of A179831

`oeis-a179831` states three things about the sequence `entry`: the value at index 164 is false,
exactly 119 of the indices `1` to `164` are false, and every index beyond 164 is true. The first
reduction lists the three conjuncts separately; this one splits at the boundary that matters for
the work. The two facts about the finite prefix are one computation: they inspect the first 164
terms and nothing beyond them. The tail is the only unbounded statement, and it says nothing
about the prefix. So the finite computation and the infinite claim are the two halves.
-/

namespace OMA.R_oeis_a179831_R2

open OMA.S_oeis_a179831

/-- The finite prefix: the last exceptional value, and how many there are. -/
def H1 : Prop :=
  entry 164 = false ∧
    ((Finset.range 164).filter fun i => entry (i + 1) = false).card = 119

/-- The tail: every index beyond 164 is true. -/
def H2 : Prop := ∀ n : ℕ, 164 < n → entry n = true

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179831.main := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end OMA.R_oeis_a179831_R2
