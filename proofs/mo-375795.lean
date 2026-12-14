import OMAStatements.S_mo_375795
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  intro V M W
  have key : ∀ b : V → Bool, OMA.S_mo_375795.feasible M W b ↔ OMA.S_mo_375795.cnf M W b := by
    intro b
    unfold OMA.S_mo_375795.feasible OMA.S_mo_375795.cnf OMA.S_mo_375795.blackCount
    have h1 : ∀ x y z : Bool, 2 ≤ x.toNat + y.toNat + z.toNat ↔ ((x || y) = true ∧ (x || z) = true ∧ (y || z) = true) := by
      decide
    have h2 : ∀ x y z : Bool, x.toNat + y.toNat + z.toNat ≤ 1 ↔ ((!x || !y) = true ∧ (!x || !z) = true ∧ (!y || !z) = true) := by
      decide
    simp only [h1, h2]
  exact exists_congr key
