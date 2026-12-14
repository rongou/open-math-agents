import OMAReductions.R_OeisA109908_conjecture_R1

/-! Inline the square-discriminant witness in the supremum.
Credits: @xor2k for the original factor-witness proof (#26413),
and @Masselorc for the inline approach (#27096). -/

open Finset

theorem OMA.solution : OMA.R_OeisA109908_conjecture_R1.H1 := by
  intro n p _ hp ⟨d, hd, hm, he⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = d + 2 * k := ⟨(n-d)/2, by omega⟩
  apply le_sup (f := id)
  refine mem_filter.2 ⟨mem_image.2 ⟨k, by grind, ?_⟩, hp⟩
  have : k * (d + k) = p + 1 := by nlinarith
  grind

