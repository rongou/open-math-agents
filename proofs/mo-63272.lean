import OMAStatements.S_mo_63272

open OMA.S_mo_63272

theorem OMA.solution : type_of% @OMA.S_mo_63272.main := by
  intro C T H _ _ _ _ _ A dF wedgeF hA hB
  have key : ∀ B : T, dF B = wedgeF (B -ᵥ A) := by
    intro B
    have := hB A (B -ᵥ A)
    rw [vsub_vadd, hA, zero_add] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext B
    simp only [Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker]
    constructor
    · intro h
      exact ⟨B -ᵥ A, by rw [← key]; exact h, vsub_vadd B A⟩
    · rintro ⟨a, ha, rfl⟩
      rw [key, vadd_vsub]
      exact ha
  · intro h0
    ext B
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    rw [key, h0, LinearMap.zero_apply]
  · intro a ha hne
    refine ⟨?_, ?_⟩
    · intro s t hst
      have h1 : s • a = t • a := vadd_right_cancel A hst
      exact smul_left_injective ℝ hne h1
    · intro t
      rw [key, vadd_vsub, map_smul]
      rw [LinearMap.mem_ker] at ha
      rw [ha, smul_zero]
  · intro L V _ a x y z
    simp [cyc]
