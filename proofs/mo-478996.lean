import OMAStatements.S_mo_478996

namespace CodeDistanceMarginals

open OMA.S_mo_478996

private def weak : Code where
  entry i a := if (i = 0 ∧ a = 0) ∨ (i = 1 ∧ a = 15) then 1 else 0
  squaredNorm := 1

private def strong : Code where
  entry i a := if (i = 0 ∧ (a = 0 ∨ a = 15)) ∨ (i = 1 ∧ (a = 3 ∨ a = 12)) then 1 else 0
  squaredNorm := 2

end CodeDistanceMarginals

open CodeDistanceMarginals in
set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_mo_478996.main :=
  ⟨weak, strong, by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, 0, 1, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, 0, 5, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
