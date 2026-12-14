import OMAStatements.S_mo_81816

namespace PrimePowerDivisibility

open OMA.S_mo_81816

theorem nonnegative_exponents (m : ℕ) :
    ∃ p a : Fin m → ℕ, valid p a := by
  refine ⟨fun _ => 3, fun _ => 0, monotone_const, ?_, ?_⟩
  · intro _
    change Nat.Prime 3 ∧ Odd (3 : ℕ)
    decide
  · simp

end PrimePowerDivisibility

theorem OMA.solution : type_of% @OMA.S_mo_81816.main := by
  intro m _
  exact PrimePowerDivisibility.nonnegative_exponents m
