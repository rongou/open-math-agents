import OMAStatements.S_mo_86316

open OMA.S_mo_86316

theorem OMA.solution : type_of% @OMA.S_mo_86316.main := by
  intro α β γ P Q preEval postEval _ complete T p
  classical
  constructor
  · rintro ⟨q, hq⟩ x y hxy
    rw [← hq x, ← hq y, hxy]
  · intro h
    obtain ⟨q, hq⟩ := complete (fun y => if hy : ∃ x, T x = y then preEval p hy.choose else default)
    refine ⟨q, fun s => ?_⟩
    rw [hq]
    have hs : ∃ x, T x = T s := ⟨s, rfl⟩
    rw [dif_pos hs]
    exact h _ _ hs.choose_spec
