import OMAStatements.S_oeis_a324249
import Mathlib

-- Problem: oeis-a324249
-- Upstream: https://oeis.org/A324249
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_oeis_a324249.main := by
  open OMA.S_oeis_a324249 in
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · unfold DropsAt
    decide +kernel
  · refine ⟨27, 283, 37, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ?_, ?_, by norm_num⟩
    · unfold DropsAt
      decide +kernel
    · unfold DropsAt
      decide +kernel
