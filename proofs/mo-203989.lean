import OMAStatements.S_mo_203989

-- Crux: For the class A = ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
-- intersection A boundaryClass = 1 ∧ intersection A firstChernDual = 1.

open OMA.S_mo_203989

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203989.main) := by
  intro hmain
  let A : HomologyClass := ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  have hp : intersection A boundaryClass = 1 ∧ intersection A firstChernDual = 1 := by
    decide
  have hpositive : 0 < intersection A boundaryClass := by
    rw [hp.1]
    decide
  have hstrict := hmain A hpositive
  rw [hp.1, hp.2] at hstrict
  exact (lt_irrefl (1 : ℤ)) hstrict
