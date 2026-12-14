import OMAStatements.S_mo_406284

theorem OMA.solution : type_of% @OMA.S_mo_406284.main := by
  constructor
  · intro ω h0 h1 h2
    constructor
    · intro hpent
      have h := hpent 1 1 1 1
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, h0, h1, h2] at h
      simpa [sq] using h
    · intro hsq a b c d
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rw [sq] at hsq
      rcases hcases a with rfl | rfl <;>
        rcases hcases b with rfl | rfl <;>
        rcases hcases c with rfl | rfl <;>
        rcases hcases d with rfl | rfl <;>
        simp [h0, h1, h2, h11, hsq]
  · refine ⟨fun a b c => if a = 1 ∧ b = 1 ∧ c = 1 then Units.mk0 (2 : ℚ) (by norm_num) else 1,
      ?_, ?_, ?_, ?_⟩
    · intro y z; simp
    · intro x z; simp
    · intro x y; simp
    · intro hpent
      have h := hpent 1 1 1 1
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11] at h
      simp at h
      have hval := congrArg Units.val h
      norm_num at hval
