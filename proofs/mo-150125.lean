import OMAStatements.S_mo_150125
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  refine ⟨contDiff_const_smul 2, contDiff_const_smul _, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [norm_smul, Real.norm_eq_abs, abs_two]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [smul_smul]; norm_num
  · rw [smul_smul]; norm_num
  · exact map_smul O (2 : ℝ) x
