import OMAReductions.R_oeis_a065515_R1_H2_R1

/-!
Separate the square part of the perfect-power count from the nonsquare part.
-/

namespace OMA.R_oeis_a065515_R1_H2_R1_H1_R1

open OMA.S_oeis_a065515

/-- The nonsquare perfect powers have the stated cubic-root bound. -/
def H1 : Prop :=
  ∀ n c : ℕ, 32 ≤ n → c ^ 3 ≤ n → n < (c + 1) ^ 3 →
    Set.ncard {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ IsPerfectPower m ∧ ¬ IsSquare m} ≤ c + c / 4

/-- Squares account for at most `Nat.sqrt n` additional entries. -/
def H2 : Prop :=
  ∀ n : ℕ, A069623 n ≤ Nat.sqrt n +
    Set.ncard {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ IsPerfectPower m ∧ ¬ IsSquare m}

theorem main : H1 → H2 → OMA.R_oeis_a065515_R1_H2_R1.H1 := by
  intro h1 h2 n c hn hc hcn
  exact (h2 n).trans (by
    simpa [Nat.add_assoc] using Nat.add_le_add_left (h1 n c hn hc hcn) (Nat.sqrt n))

end OMA.R_oeis_a065515_R1_H2_R1_H1_R1
