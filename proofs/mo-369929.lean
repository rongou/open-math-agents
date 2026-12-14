import OMAStatements.S_mo_369929
import Mathlib

open OMA.S_mo_369929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369929.main) := by
  intro h
  let q (x : Fin 2 → ℝ) : ℝ := |x 0| + |x 1| + min |x 0| |x 1|
  let a : Fin 2 → ℝ := ![1, 0]
  let b : Fin 2 → ℝ := ![0, 1]
  have hq : IsQuasinorm q := ⟨by dsimp [q]; fun_prop, fun _ => by dsimp [q]; positivity,
    fun x hx => funext fun i => by
      dsimp [q] at hx
      have := le_min (abs_nonneg (x 0)) (abs_nonneg (x 1))
      fin_cases i <;> (dsimp; exact abs_eq_zero.1 (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])),
    fun t x ht => by simp only [q, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, ← mul_min_of_nonneg _ _ ht]; ring,
    2, by norm_num, fun x y => by
      dsimp [q]; linarith [abs_add_le (x 0) (y 0), abs_add_le (x 1) (y 1), min_le_left |x 0 + y 0| |x 1 + y 1|,
        le_min (abs_nonneg (x 0)) (abs_nonneg (x 1)), le_min (abs_nonneg (y 0)) (abs_nonneg (y 1)), abs_nonneg (x 1 + y 1)]⟩
  obtain ⟨e, he, hmax⟩ := h 2 q hq (segment ℝ a b) (segment_eq_image ℝ a b ▸ isCompact_Icc.image (by fun_prop)) ⟨a, left_mem_segment ℝ a b⟩
  obtain ⟨⟨u, v, hu, hv, huv, rfl⟩, hext⟩ := mem_extremePoints.1 he
  have h1 := hmax ![1 / 2, 1 / 2] ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by funext i; fin_cases i <;> norm_num [a, b]⟩
  simp [q, a, b, Pi.smul_apply, abs_of_nonneg hu, abs_of_nonneg hv] at h1
  norm_num at h1
  have := congrFun (hext a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b)
    ⟨u, v, by linarith [min_le_left u v], by linarith [min_le_right u v], huv, rfl⟩).1 0
  simp [a, b] at this; linarith [min_le_right u v]
