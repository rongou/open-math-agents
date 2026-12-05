import OMAStatements.S_mo_430750
import Mathlib

open OMA.S_mo_430750

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  refine ⟨?_, ?_⟩
  · rintro W X Y _ _ f g h ⟨-, A, B, hA, hB, hq⟩ ⟨C, hC⟩
    refine ⟨A * C + B, fun w => ?_⟩
    have h2 : dist (h (f w)) (h (g w)) ≤ C := hC w
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ A)
    linarith [hq (f w) (g w)]
  · refine ⟨fun x => x, fun _ => 0, fun _ => 0, ⟨1, 0, le_rfl, le_rfl, fun x y => by simp⟩,
      ⟨1, 0, le_rfl, le_rfl, fun x y => by simp⟩, ⟨1, 0, le_rfl, le_rfl, fun x y => by simp⟩,
      ⟨0, fun x => by simp⟩, ?_⟩
    rintro ⟨C, hC⟩
    have h2 : dist (|C| + 1) (0:ℝ) ≤ C := hC (|C| + 1)
    rw [Real.dist_eq, sub_zero] at h2
    have h3 : |(|C| + 1)| = |C| + 1 := abs_of_nonneg (by positivity)
    have h4 := le_abs_self C
    linarith
