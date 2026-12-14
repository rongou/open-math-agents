import OMAStatements.S_mo_376870
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_376870.main := by
  refine ⟨27, 48, [(0,0,3,25), (3,0,24,4), (3,4,22,6), (25,4,2,26), (3,10,13,15), (16,10,1,27),
    (17,10,8,20), (0,25,16,12), (17,30,10,18), (0,37,17,11)], ?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_376870.IsDissection OMA.S_mo_376870.Covers
    decide +kernel
  · unfold OMA.S_mo_376870.TileCongruent
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
