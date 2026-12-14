import OMAStatements.S_mo_143924
import Mathlib
open OMA.S_mo_143924
theorem OMA.solution : type_of% @OMA.S_mo_143924.main := by
  refine ⟨fun z w => ?_, ⟨fun z => ?_, fun z => ?_⟩, fun U _ u v Du Dv hu hv => ⟨forall₂_congr fun p _ => ⟨fun ⟨a, b, c, d⟩ h => ?_, fun H => ?_⟩, forall₂_congr fun p hp => ?_⟩⟩
  iterate 3 ext <;> simp [diagonal, hmul, undiagonal] <;> ring
  · obtain ⟨x, y⟩ := h
    have e (D : (ℝ × ℝ) →L[ℝ] ℝ) : D (x, y) = x * D (1, 0) + y * D (0, 1) := by
      rw [show ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) by simp]; simp only [map_add, map_smul, smul_eq_mul]
    rw [e, e (Dv p), hmul, hmul, ← c, a, d, b]
    ext <;> simp <;> ring
  · have := H (1, 0); have := H (0, 1)
    simp [hmul, PDE] at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · refine ⟨fun ⟨a, b, c, d⟩ => ⟨(hu p hp).add (hv p hp), (hu p hp).sub (hv p hp), ?_⟩, fun ⟨_, _, h⟩ => ?_⟩ <;> simp at * <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
