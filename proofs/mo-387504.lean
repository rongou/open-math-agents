import OMAStatements.S_mo_387504
import Mathlib

open OMA.S_mo_387504

theorem OMA.solution : type_of% @OMA.S_mo_387504.main := by
  intro V _ _ _ A B x y w r t d hr hw hw' A0 A1 B0 B1 H he
  have dt : d ⊤ = r := by simp [d,r]
  have db : d ⊥ = 0 := by simp [d]
  have ht : t = (x:ℝ) + y - r := rfl
  constructor
  · intro a ha
    obtain e | e := he
    · have h := H a ha _ B1
      simp only [sup_top_eq, dt] at h
      rw [e]
      linear_combination h + r * ht + r * e
    · have h := H a ha _ B0
      simp [sup_bot_eq, db] at h
      rw [e]
      linarith only [h]
  · intro b hb
    obtain e | e := he
    · have h := H _ A0 b hb
      simp [bot_sup_eq, db] at h
      have ey : (y:ℝ) = (1-w)*t+r := by linarith
      rw [ey]
      linarith only [h]
    · have h := H _ A1 b hb
      simp only [top_sup_eq, dt] at h
      have ey : (y:ℝ) = (1-w)*t := by linarith
      rw [ey]
      linear_combination h - r * e
