import OMAStatements.S_mo_164333

open OMA.S_mo_164333

theorem OMA.solution : type_of% @OMA.S_mo_164333.main := by
  intro f hf h3 x
  have hmul : ∀ y : ℤ_[2], f y = y * f 1 := by
    have key : (fun y : ℤ_[2] => f y) = (fun y : ℤ_[2] => y * f 1) := by
      refine PadicInt.denseRange_intCast.equalizer hf (by fun_prop) ?_
      funext n
      simp only [Function.comp_apply]
      have := map_zsmul f n (1 : ℤ_[2])
      simpa [zsmul_eq_mul] using this
    intro y
    exact congrFun key y
  set u := f 1 with hu
  have hu3 : u * u * u = 1 := by
    have := h3 1
    rw [hmul (f (f 1)), hmul (f 1), hmul 1] at this
    simpa [mul_assoc] using this
  have hne : u * u + u + 1 ≠ 0 := by
    intro h0
    have h1 := congrArg (PadicInt.toZMod (p := 2)) h0
    simp only [map_add, map_mul, map_one, map_zero] at h1
    generalize PadicInt.toZMod (p := 2) u = v at h1
    revert v
    decide
  have hfac : (u - 1) * (u * u + u + 1) = 0 := by
    have : (u - 1) * (u * u + u + 1) = u * u * u - 1 := by ring
    rw [this, hu3, sub_self]
  have hu1 : u = 1 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hne
  rw [hmul x, hu1, mul_one]
