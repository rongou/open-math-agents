import OMAStatements.S_mo_403531

theorem OMA.solution : type_of% @OMA.S_mo_403531.main := by
  let a : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have ha : a ≠ 0 := by
    intro h
    rw [AddCircle.coe_eq_zero_iff] at h
    rcases h with ⟨n, hn⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    have h0 : (n : ℝ) ≤ 0 ∨ (1 : ℝ) ≤ (n : ℝ) := by
      rcases le_or_gt n 0 with hle | hgt
      · left; exact_mod_cast hle
      · right; exact_mod_cast hgt
    rcases h0 with hle | hge <;> linarith
  let f : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₜ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    (Homeomorph.addRight a).prodCongr (Homeomorph.refl _)
  refine ⟨f, ?_, ?_⟩
  · intro ⟨x, y⟩ hxy
    have hx : x + a = x := congrArg Prod.fst hxy
    exact ha (by simpa using hx)
  · refine ⟨{
      toFun := fun p => (p.2.1 + ((p.1 : ℝ) * (1 / 2 : ℝ) : AddCircle (1 : ℝ)), p.2.2)
      continuous_toFun := by
        refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
        refine (continuous_fst.comp continuous_snd).add ?_
        exact (AddCircle.continuous_mk' _).comp
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
      map_zero_left := fun ⟨x, y⟩ => by
        simp
      map_one_left := fun ⟨x, y⟩ => by
        simp [f, a]
    }⟩
