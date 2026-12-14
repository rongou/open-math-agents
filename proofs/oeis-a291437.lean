import OMAStatements.S_oeis_a291437
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a291437.main) := by
  rintro ⟨-, hlb⟩
  have h0 : (0 : ℕ) ∈ {k : ℕ | Even k ∧ OMA.S_oeis_a291437.NeverPrime k} :=
    ⟨⟨0, rfl⟩, fun m => by simp [Nat.not_prime_one]⟩
  have := hlb h0
  norm_num at this
