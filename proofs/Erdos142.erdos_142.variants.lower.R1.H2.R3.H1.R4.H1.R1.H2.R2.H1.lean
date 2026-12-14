import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R2
open Finset

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H2.R2.H1
-- Credit: @weed1231
-- Reuses weed1231's affine image/intersection count proof from PR 64328 on a distinct parent.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R2.H1 := by
  classical
  intro S a d M hd
  let f : ℕ → ℕ := fun j => a + d * j
  have hinj : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hij)
  have heq : ((Icc 1 M).filter (fun j => f j ∈ S)).image f =
      ((Icc 1 M).image f) ∩ S := by
    ext x
    simp only [mem_image, mem_filter, mem_inter]
    constructor
    · rintro ⟨j, ⟨hj, hS⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hS⟩
    · rintro ⟨⟨j, hj, rfl⟩, hS⟩
      exact ⟨j, ⟨hj, hS⟩, rfl⟩
  change ((Icc 1 M).filter (fun j => f j ∈ S)).card =
    (((Icc 1 M).image f) ∩ S).card
  rw [← heq, card_image_of_injective _ hinj]
