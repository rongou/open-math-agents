import OMAStatements.S_mo_201889

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_201889.main := by
  refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩
  intro f hf _ J
  have C : Convex ℝ (Ioi (-1 : ℝ)) := convex_Ioi _
  refine ⟨C, ?_⟩
  intro x hx y hy a b ha hb hab
  have Z : a * x + b * y ∈ Ioi (-1 : ℝ) := C hx hy ha hb hab
  have U := (J x hx).const_mul a
  have V := (J y hy).const_mul b
  simp only [div_one, smul_eq_mul]
  calc
    (∫ u in Ioi (0 : ℝ), u ^ (a * x + b * y) * f u) ≤
        ∫ u in Ioi (0 : ℝ), (a * (u ^ x * f u) + b * (u ^ y * f u)) := by
      apply integral_mono_ae (J _ Z) (U.add V)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      have K :
          Real.log u * (a * x + b * y) = a * (Real.log u * x) + b * (Real.log u * y) := by ring
      have P : u ^ (a * x + b * y) ≤ a * u ^ x + b * u ^ y := by
        simp only [Real.rpow_def_of_pos (show 0 < u from hu), K]
        exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
      calc
        _ ≤ (a * u ^ x + b * u ^ y) * f u := mul_le_mul_of_nonneg_right P (hf u hu).le
        _ = _ := by simp only [Pi.add_apply]; ring
    _ = _ := by rw [integral_add U V, integral_const_mul, integral_const_mul]


