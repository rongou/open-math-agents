import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2
open Finset

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2.R2
-- Credit: @joffewilliam

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2.H1 := by
  intro S a d M hd
  have hinj : Function.Injective (fun j : ℕ => a + d * j) := fun x y h => by
    have h' : d * x = d * y := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hd h'
  have e : ((Icc 1 M).image (fun j => a + d * j)) ∩ S
      = ((Icc 1 M).filter (fun j => a + d * j ∈ S)).image (fun j => a + d * j) := by
    ext x
    simp only [mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hx⟩
      exact ⟨j, ⟨hj, hx⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hx⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hx⟩
  rw [e, card_image_of_injective _ hinj]
