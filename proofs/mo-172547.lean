import OMAStatements.S_mo_172547
import Mathlib

open OMA.S_mo_172547

theorem OMA.solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, h⟩
  have key := h (fun _ => 1) ⟨contDiff_const, fun x => rfl⟩
  have hh : h1 (fun _ => (1:ℝ)) = 1 := by simp [h1]
  have hd : dualSize (fun _ => (1:ℝ)) ≤ 0 := by
    unfold dualSize
    apply Real.sSup_le
    · rintro a ⟨v, -, -, rfl⟩
      simp
    · exact le_rfl
  rw [hh] at key
  linarith
