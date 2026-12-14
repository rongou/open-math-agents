import OMAStatements.S_mo_313259

open OMA.S_mo_313259

theorem OMA.solution : type_of% @OMA.S_mo_313259.main := by
  intro A Ω1 Ω2 _ _ _ _ _ _ _ _ C
  constructor
  · intro f g h
    have h0 : C.int (C.d1 ((f * g) • C.d0 h)) = 0 := C.int_d1 _
    rw [C.d1_smul, C.d1_d0, smul_zero, add_zero, C.d0_mul, map_add, LinearMap.add_apply,
      C.wedge_smul_left, C.wedge_smul_left, C.wedge_antisymm (C.d0 f) (C.d0 h),
      smul_neg, map_add, map_neg] at h0
    unfold tau
    linarith
  · intro a₀ a₁ a₂ a₃
    unfold tau
    have h1 : C.int (a₀ • C.wedge (C.d0 (a₁ * a₂)) (C.d0 a₃)) =
        C.int ((a₀ * a₁) • C.wedge (C.d0 a₂) (C.d0 a₃)) +
        C.int ((a₀ * a₂) • C.wedge (C.d0 a₁) (C.d0 a₃)) := by
      rw [C.d0_mul, map_add, LinearMap.add_apply, C.wedge_smul_left, C.wedge_smul_left,
        smul_add, smul_smul, smul_smul, map_add]
    have h2 : C.int (a₀ • C.wedge (C.d0 a₁) (C.d0 (a₂ * a₃))) =
        C.int ((a₀ * a₂) • C.wedge (C.d0 a₁) (C.d0 a₃)) +
        C.int ((a₀ * a₃) • C.wedge (C.d0 a₁) (C.d0 a₂)) := by
      rw [C.d0_mul, map_add, C.wedge_smul_right, C.wedge_smul_right,
        smul_add, smul_smul, smul_smul, map_add]
    have h3 : (a₃ * a₀ : A) = a₀ * a₃ := mul_comm a₃ a₀
    rw [h1, h2, h3]
    ring
