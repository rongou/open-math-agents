import OMAStatements.S_mo_445329

open OMA.S_mo_445329

namespace OMA.P_mo_445329
end OMA.P_mo_445329

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445329.main) := by
  intro h
  have key := h 2 (by norm_num) !![0, 1; 0, 0] 1 one_pos (fun Y => ((2:ℂ))⁻¹ • Y)
    (by
      intro X
      ext i j
      simp [S]
      ring)
    (by
      intro X
      ext i j
      simp [S]
      ring)
    !![0, 0; 1, 0] 1
  have h00 := congrFun (congrFun key 0) 0
  simp [left, Matrix.mul_apply, Fin.sum_univ_two] at h00
