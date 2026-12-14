import OMAStatements.S_mo_217396

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217396.main) := by
  intro h
  let g : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  have hc := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).comp_linearMap g
  have hcv : ConvexOn ℝ (Set.Icc (-1) 1) ((fun t : ℝ => t ^ 2) ∘ ⇑g) :=
    hc.subset (by simp) (convex_Icc _ _)
  have contra := h 2 _ hcv ![1, -1] ![-1, 1]
    (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp)
  norm_num [g, Function.comp_apply, Pi.sup_apply, Pi.inf_apply] at contra
