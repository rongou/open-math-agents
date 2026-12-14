import OMAStatements.S_mo_203497
import Mathlib

open OMA.S_mo_203497

theorem OMA.solution : type_of% @OMA.S_mo_203497.main := by
  rintro ⟨W, hW⟩
  let x : S1 := ⟨(1, 0), by norm_num⟩
  let y : S1 := ⟨(-1, 0), by norm_num⟩
  let h : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  set w := W x y h with hw
  let u : S1 := ⟨(-w.1.1, -w.1.2), by nlinarith [w.2]⟩
  have key := hW x y h u
  rw [← hw] at key
  have huw : arcDist u w = Real.pi := by
    unfold arcDist
    have h1 : u.1.1 * w.1.1 + u.1.2 * w.1.2 = -1 := by
      have := w.2
      simp only [u]
      nlinarith
    rw [h1, Real.arccos_neg_one]
  have hux : arcDist u x = Real.arccos (-w.1.1) := by simp [arcDist, u, x]
  have huy : arcDist u y = Real.arccos (w.1.1) := by simp [arcDist, u, y]
  rw [huw, hux, huy, Real.arccos_neg] at key
  have hh : (h : ℝ) = 1 / 2 := rfl
  rw [hh] at key
  nlinarith [Real.pi_pos]
