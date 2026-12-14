import OMAStatements.S_mo_412501

open OMA.S_mo_412501 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_412501.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩
    exact ⟨(C x, C y), by simp [evaluate]⟩
  · rintro a b ⟨p, q⟩
    simp [evaluate, sectionAction, fiberAction]
  · rintro ⟨f, hf, heq⟩
    have h1 := heq 1 0 (0, 1)
    have h2 := hf (0, 1)
    have hfa : fiberAction 1 0 (0, 1) = (0, 1) := by simp [fiberAction]
    rw [hfa] at h1
    have h3 : (f (0, 1)).1 = (f (0, 1)).1 + (C 0 + C 1 * X) * (f (0, 1)).2 :=
      congrArg Prod.fst h1
    have hq0 : X * (f (0, 1)).2 = 0 := by
      have h4 : (C 0 + C 1 * X) * (f (0, 1)).2 = 0 := by linear_combination -h3
      simpa using h4
    have hqz : (f (0, 1)).2 = 0 := by
      rcases mul_eq_zero.mp hq0 with h | h
      · exact absurd h X_ne_zero
      · exact h
    have h5 : ((f (0, 1)).2).eval 0 = 1 := congrArg Prod.snd h2
    rw [hqz] at h5
    simp at h5
