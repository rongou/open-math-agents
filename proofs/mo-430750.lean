import OMAStatements.S_mo_430750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  refine ⟨?_, ?_⟩
  · intro W X Y _ _ f g h hh hc
    obtain ⟨_, A, B, hA, hB, hq⟩ := hh
    obtain ⟨C, hC⟩ := hc
    refine ⟨A * C + B, fun w => ?_⟩
    have h1 := hq (f w) (g w)
    have h2 := hC w
    simp only [Function.comp] at h2
    have h3 : A * dist (h (f w)) (h (g w)) ≤ A * C :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  · refine ⟨id, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨1, 0, le_rfl, le_rfl, fun x y => by simp⟩
    · exact ⟨1, 0, le_rfl, le_rfl, fun x y => by simp [dist_nonneg]⟩
    · exact ⟨1, 0, le_rfl, le_rfl, fun x y => by simp [dist_nonneg]⟩
    · exact ⟨0, fun x => by simp⟩
    · rintro ⟨C, hC⟩
      have := hC (|C| + 1)
      simp at this
      have : |(|C| + 1)| = |C| + 1 := abs_of_pos (by positivity)
      linarith [le_abs_self C]
