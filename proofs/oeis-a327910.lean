import OMAStatements.S_oeis_a327910

open OMA.S_oeis_a327910

namespace OMA.P_oeis_a327910
end OMA.P_oeis_a327910

theorem OMA.solution : type_of% @OMA.S_oeis_a327910.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [row, b, List.range_succ]
