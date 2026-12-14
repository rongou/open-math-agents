import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R3.H3 := by
  intro A a d N hd
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
    intro x y h
    have h' : x * d = y * d := by simpa using h
    exact Nat.eq_of_mul_eq_mul_right hd h'
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_inter]
  constructor
  · rintro ⟨i, ⟨hi, hA⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, hA⟩
  · rintro ⟨⟨i, hi, rfl⟩, hA⟩
    exact ⟨i, ⟨hi, hA⟩, rfl⟩
