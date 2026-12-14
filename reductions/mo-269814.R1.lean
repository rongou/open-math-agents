import OMAStatements.S_mo_269814
import Mathlib

namespace OMA.R_mo_269814_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → n ≤ 200 → (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x.totient + y.totient)

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → Even n → (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x.totient + y.totient)

theorem main : H1 → H2 → type_of% @OMA.S_mo_269814.main := by
  intro h1 h2 n hn hev
  by_cases hb : n ≤ 200
  · exact h1 n hn hev hb
  · exact h2 n (by omega) hev

end OMA.R_mo_269814_R1
