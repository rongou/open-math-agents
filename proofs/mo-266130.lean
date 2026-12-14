import OMAStatements.S_mo_266130

theorem OMA.solution : type_of% @OMA.S_mo_266130.main := by
  intro n hn
  have hnz : (n : ℤ) ≠ 0 := by omega
  let f : ℤ →ₗ[ℤ] ℤ := (n : ℤ) • LinearMap.id
  let g : ℤ →ₗ[ℤ] ZMod n := (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap
  refine ⟨f, g, inferInstance, ?_, ?_, ZMod.intCast_surjective, ?_⟩
  · intro a b hab
    exact mul_left_cancel₀ hnz (show (n : ℤ) * a = (n : ℤ) * b from hab)
  · intro a
    change (a : ZMod n) = 0 ↔ ∃ b : ℤ, (n : ℤ) * b = a
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun _ ↦ eq_comm
  · intro hfree
    let _ : Fact (1 < n) := ⟨hn⟩
    have ht : (n : ℤ) • (1 : ZMod n) = 0 := by
      rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self]
    exact one_ne_zero ((smul_eq_zero_iff_right hnz).mp ht)
