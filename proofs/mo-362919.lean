import OMAStatements.S_mo_362919
import Mathlib

open OMA.S_mo_362919

private lemma noMaxAt (T c : ℝ) (hT : 0 < T) (hc : c ≠ 0)
    (z : ℝ → ℝ) (hz : ContinuousOn z (Set.Icc 0 T)) (h0 : z 0 = 0) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Set.Icc 0 T) ∧ y 0 = 0 ∧
      density T c z < density T c y := by
  refine ⟨fun t => z t + c * t, hz.add (continuousOn_const.mul continuousOn_id), by simp [h0], ?_⟩
  apply Real.exp_lt_exp.mpr
  simp only [h0, mul_zero, add_zero, sub_zero]
  have h := mul_pos (sq_pos_of_ne_zero hc) hT
  linarith only [h]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362919.main) := by
  intro hall
  obtain ⟨z, hz, h0, hmax⟩ := hall 1 zero_lt_one 1 one_ne_zero
  obtain ⟨y, hy, hy0, hgt⟩ := noMaxAt 1 1 zero_lt_one one_ne_zero z hz h0
  exact (not_lt_of_ge (hmax y hy hy0)) hgt
