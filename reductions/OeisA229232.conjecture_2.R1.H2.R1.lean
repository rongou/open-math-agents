import OMAReductions.R_OeisA229232_conjecture_2_R1

/-!
# Split the large circular-permutation range by parity

Even and odd lengths require different cyclic patterns in the usual experimental
constructions.  The two steps isolate those constructions; `main` merely chooses
the applicable one using the exhaustive parity dichotomy on `ℕ`.
-/

-- Credit: @EN1AK

namespace OMA.R_OeisA229232_conjecture_2_R1_H2_R1

/-- The open construction for even length greater than sixteen. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ hn : n > 1, 16 < n → Even n →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val + 1) - 1).Prime

/-- The open construction for odd length greater than sixteen. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ hn : n > 1, 16 < n → Odd n →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val + 1) - 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA229232_conjecture_2_R1.H2 := by
  intro heven hodd n hn hlarge
  rcases Nat.even_or_odd n with h | h
  · exact heven n hn hlarge h
  · exact hodd n hn hlarge h

end OMA.R_OeisA229232_conjecture_2_R1_H2_R1
