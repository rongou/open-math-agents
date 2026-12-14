import OMAStatements.S_mo_201635
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_201635.main := by
  intro n
  refine ⟨(range n).image (fun k => 2 * k + 1), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (fun a b h => by omega), card_range]
  · intro a ha
    rcases mem_image.mp ha with ⟨k, _, rfl⟩
    omega
  · intro a ha b hb hab
    rcases mem_image.mp ha with ⟨i, _, rfl⟩
    rcases mem_image.mp hb with ⟨j, _, rfl⟩
    rcases mem_image.mp hab with ⟨k, _, hk⟩
    omega
