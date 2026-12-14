import OMAStatements.S_oeis_a001277

namespace OMA.R_oeis_a001277_R1

open OMA.S_oeis_a001277

/-- The parity-dependent fixed-block formula. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → a n = if Even n then fixedBlock n else fixedBlock n - 1

/-- The third-order recurrence. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → a n - n*a (n-1) + ((n:ℤ)-1)*a (n-3) = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001277.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a001277_R1
