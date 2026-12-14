import OMAStatements.S_mo_22532
import Mathlib
open OMA.S_mo_22532
def sample (a : ℝ) (x : Fin 2) (y : Fin 3) (s : Fin 2) (t : Fin 6) : ℝ :=
  (1 - 2 * (s : ℝ)) * (1 + (t : ℝ)) + (x : ℝ) * (if y = 2 then -a else a) * (if t = 0 then 6 else 0)
lemma calcSS (a : ℝ) (w : Fin 6 → ℝ) : change (sample a) w = (a * (6 * w 0)) ^ 2 / 3 := by
  have h0 : (0 : Fin 3) ≠ 2 := by decide
  have h1 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [change, xSS, pooled, cells, sample, Fin.sum_univ_succ, h0, h1] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_22532.main := by
  intro B
  let a := 6 * |B| + 6
  refine ⟨sample a, ?_, ?_⟩ <;> rw [calcSS]
  · norm_num [avg, a]; nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg (|B|)]
  · have h := Real.sq_sqrt zero_le_two
    have hp : 0 < Real.sqrt 2 := by positivity
    simp [contrast, a]; field_simp; nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg (|B|)]
