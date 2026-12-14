import OMAStatements.S_mo_214586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214586.main := by
  intro a z hD hz
  refine ⟨36 * z * ((a ^ 3 - 3 * a ^ 2 + 3) * (a ^ 3 - 6 * a ^ 2 + 12 * a - 6) *
    (a ^ 9 - 18 * a ^ 8 + 144 * a ^ 7 - 666 * a ^ 6 + 1836 * a ^ 5 - 3024 * a ^ 4 + 3348 * a ^ 3
      - 2592 * a ^ 2 + 1296 * a - 216)) / OMA.S_mo_214586.D a ^ 2, ?_⟩
  have hz' : z ^ 2 = -24 * a + 36 * a ^ 2 - 12 * a ^ 3 + a ^ 4 := hz
  have hD' := hD
  simp only [OMA.S_mo_214586.D] at hD'
  simp only [OMA.S_mo_214586.Q, OMA.S_mo_214586.N, OMA.S_mo_214586.D]
  field_simp
  rw [hz']
  ring
