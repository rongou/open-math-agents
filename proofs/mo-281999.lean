import OMAStatements.S_mo_281999

theorem OMA.solution : type_of% @OMA.S_mo_281999.main := by
  intro V _ _ U U' hvac hcomm1 hcomm2
  set L2 : V →ₗ[ℝ] V := U.L 2 - U'.L 2
  set Lm2 : V →ₗ[ℝ] V := U.L (-2) - U'.L (-2)
  have hdiff : OMA.S_mo_281999.conformalVector U - OMA.S_mo_281999.conformalVector U' =
      Lm2 U.vac := by
    simp [OMA.S_mo_281999.conformalVector, Lm2, hvac]
  have hL2_vac : L2 U.vac = 0 := by
    change U.L 2 U.vac - U'.L 2 U.vac = 0
    rw [U.L2_vac, ← hvac, U'.L2_vac, sub_self]
  have hL0_vac : U.L 0 U.vac - U'.L 0 U.vac = 0 := by
    rw [U.L0_vac, ← hvac, U'.L0_vac, sub_self]
  have hadj : ∀ u v : V, @inner ℝ V _ (Lm2 u) v = @inner ℝ V _ u (L2 v) := by
    intro u v
    simp only [Lm2, L2, LinearMap.sub_apply, inner_sub_left, inner_sub_right,
      U.adjoint_2, U'.adjoint_2]
  have hvir_coset : L2 (Lm2 U.vac) - Lm2 (L2 U.vac) = ((U.c - U'.c) / 2) • U.vac := by
    have h1 := U.vir_2_neg2 U.vac
    have h2 := U'.vir_2_neg2 U.vac
    have hc1 := hcomm1 U.vac
    have hc2 := hcomm2 U.vac
    -- Expand L2 (Lm2 vac) - Lm2 (L2 vac)
    have hexp : L2 (Lm2 U.vac) - Lm2 (L2 U.vac) =
        (U.L 2 (U.L (-2) U.vac) - U.L (-2) (U.L 2 U.vac)) -
        (U'.L 2 (U'.L (-2) U.vac) - U'.L (-2) (U'.L 2 U.vac)) -
        (U'.L 2 (Lm2 U.vac) - Lm2 (U'.L 2 U.vac)) -
        (L2 (U'.L (-2) U.vac) - U'.L (-2) (L2 U.vac)) := by
      simp only [L2, Lm2, LinearMap.sub_apply, map_sub]
      abel
    rw [hexp, hc1, hc2, sub_self, sub_self, sub_zero, sub_zero, h1, h2]
    rw [U.L0_vac, ← hvac, U'.L0_vac, smul_zero, zero_add, zero_add, hvac]
    rw [← sub_smul]
    congr 1
    ring
  have hnorm_sq : @inner ℝ V _ (Lm2 U.vac) (Lm2 U.vac) =
      ((U.c - U'.c) / 2) * @inner ℝ V _ U.vac U.vac := by
    rw [hadj]
    have hsub : L2 (Lm2 U.vac) = ((U.c - U'.c) / 2) • U.vac := by
      have := hvir_coset
      rw [hL2_vac, map_zero, sub_zero] at this
      exact this
    rw [hsub, inner_smul_right]
  have hvac_pos : 0 < @inner ℝ V _ U.vac U.vac :=
    real_inner_self_pos.mpr U.vac_ne_zero
  constructor
  · intro hc
    have h0 : @inner ℝ V _ (Lm2 U.vac) (Lm2 U.vac) = 0 := by
      rw [hnorm_sq, hc, sub_self, zero_div, zero_mul]
    have hlm0 : Lm2 U.vac = 0 := inner_self_eq_zero.mp h0
    rw [← hdiff] at hlm0
    exact sub_eq_zero.mp hlm0
  · intro hω
    have hlm0 : Lm2 U.vac = 0 := by
      rw [← hdiff, hω, sub_self]
    have h0 : ((U.c - U'.c) / 2) * @inner ℝ V _ U.vac U.vac = 0 := by
      rw [← hnorm_sq, hlm0, inner_zero_left]
    have hc0 : (U.c - U'.c) / 2 = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hvac_pos)
    linarith
