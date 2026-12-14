import OMAStatements.S_mo_389529

theorem OMA.solution : type_of% @OMA.S_mo_389529.main := by
  refine ⟨fun t u v => (u.1 * v.1, u.1 * v.2 + u.2 * v.1 + (t - 1) * u.2 * v.2), (1, 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t u v w
    ext <;> simp <;> ring
  · intro t u
    constructor <;> (ext <;> simp)
  · intro t u v w
    ext <;> simp <;> ring
  · intro t u v w
    ext <;> simp <;> ring
  · intro t c u v
    constructor <;> (ext <;> simp <;> ring)
  · refine ⟨(0, 1), by simp, ?_⟩
    ext <;> simp
  · intro e he
    have h1 : e.1 * e.1 = e.1 := congrArg Prod.fst he
    have h2 : e.1 * e.2 + e.2 * e.1 + (1 - 1) * e.2 * e.2 = e.2 := congrArg Prod.snd he
    have h1' : e.1 = 0 ∨ e.1 = 1 := by
      have : e.1 * (e.1 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · left; exact h
      · right; linarith
    rcases h1' with h0 | h1eq
    · left
      have he2 : e.2 = 0 := by rw [h0] at h2; linarith
      ext <;> simp [h0, he2]
    · right
      have he2 : e.2 = 0 := by rw [h1eq] at h2; linarith
      ext <;> simp [h1eq, he2]
  · refine ⟨LinearMap.snd ℚ ℚ ℚ, ?_, ?_⟩
    · intro u v
      simp
      ring
    · intro u hu
      have h1 := hu (1, 0)
      have h2 := hu (0, 1)
      simp at h1 h2
      ext <;> simp [h1, h2]
  · intro t ht
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
    let f : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
      { toFun := fun u => (u.1, u.1 + (t - 1) * u.2)
        invFun := fun w => (w.1, (w.2 - w.1) / (t - 1))
        map_add' := fun u v => by ext <;> simp <;> ring
        map_smul' := fun c u => by ext <;> simp <;> ring
        left_inv := fun u => by
          ext
          · simp
          · simp
            field_simp [ht1]
        right_inv := fun w => by
          ext
          · simp
          · simp
            field_simp [ht1]
            ring }
    refine ⟨f, ?_, ?_⟩
    · ext <;> simp [f]
    · intro u v
      ext <;> simp [f] <;> ring
