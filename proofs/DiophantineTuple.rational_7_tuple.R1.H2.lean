import OMAReductions.R_DiophantineTuple_rational_7_tuple_R1

/-! The integer square relations give rational square products after rescaling. -/

-- Credit: @longvvy

theorem OMA.solution : OMA.R_DiophantineTuple_rational_7_tuple_R1.H2 := by
  intro d m u hd hm hu hdistinct hinj hsquare
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  let v (i : Fin 6) : ℚ := (u i : ℚ) ^ 2 - (d : ℚ) ^ 2
  refine ⟨(m : ℚ) / (d : ℚ) ^ 2, fun i => v i / (m : ℚ),
    div_ne_zero hmq (pow_ne_zero _ hdq), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply div_ne_zero _ hmq
    exact sub_ne_zero.mpr (by exact_mod_cast hu i)
  · intro i h
    have e := (div_eq_div_iff hmq (pow_ne_zero 2 hdq)).mp h
    have e' : (d : ℚ) ^ 2 * ((u i : ℚ) ^ 2 - (d : ℚ) ^ 2) = (m : ℚ) ^ 2 := by
      simpa only [v, mul_comm, pow_two] using e
    exact hdistinct i (by exact_mod_cast e')
  · intro i j hij h
    have e := (div_left_inj' hmq).mp h
    change (u i : ℚ) ^ 2 - (d : ℚ) ^ 2 = (u j : ℚ) ^ 2 - (d : ℚ) ^ 2 at e
    have ec : (u i : ℚ) ^ 2 = (u j : ℚ) ^ 2 := by linarith
    exact hinj i j hij (by exact_mod_cast ec)
  · intro i
    refine ⟨(u i : ℚ) / (d : ℚ), ?_⟩
    dsimp only [v]
    field_simp
    <;> ring
  · intro i j hij
    obtain ⟨z, hz⟩ := hsquare i j hij
    have hzq : v i * v j + (m : ℚ) ^ 2 = (z : ℚ) ^ 2 := by
      dsimp only [v]
      exact_mod_cast hz
    refine ⟨(z : ℚ) / (m : ℚ), ?_⟩
    field_simp
    linear_combination hzq
