import OMAStatements.S_mo_135608
import Mathlib

namespace OMA.R_mo_135608_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 200 → (∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p)

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → (∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p)

theorem main : H1 → H2 → type_of% @OMA.S_mo_135608.main := by
  intro h1 h2 n hn
  by_cases hb : n ≤ 200
  · exact h1 n hn hb
  · exact h2 n (by omega)

end OMA.R_mo_135608_R1
