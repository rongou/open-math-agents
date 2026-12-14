import FormalConjectures.OEIS.«100474»

/-! Reduce the conjecture to finding a prime term away from index 2 and
checking the two earlier terms. -/

namespace OMA.R_OeisA100474_conjecture_R1

open OeisA100474

/-- The sequence has a prime term at an index other than 2. -/
def H1 : Prop :=
  ∃ n : ℕ, n ≠ 2 ∧ (a n).Prime

/-- The terms at indices 0 and 1 are nonprime. -/
def H2 : Prop :=
  ∀ n : ℕ, n < 2 → ¬ (a n).Prime

theorem main : H1 → H2 → type_of% @OeisA100474.conjecture := by
  intro h1 h2
  obtain ⟨n, hn, hprime⟩ := h1
  have hge : 2 ≤ n := Nat.le_of_not_gt (fun hlt => h2 n hlt hprime)
  exact ⟨n, by omega, hprime⟩

end OMA.R_OeisA100474_conjecture_R1
