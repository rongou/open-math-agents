import OMAStatements.S_mo_90597

open OMA.S_mo_90597

theorem OMA.solution : type_of% @OMA.S_mo_90597.main := by
  have hF (x) : objective x = 2 + 6 * x ^ 4 := by unfold objective divergence; ring
  have hstrict := Even.strictConvexOn_pow (by decide : Even 4) (by decide)
  refine ⟨hstrict, ⟨convex_univ, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy a b ha hb hab
    have h := hstrict.2 hx hy hxy ha hb hab
    simp only [hF, smul_eq_mul] at h ⊢
    nlinarith only [h, hab]
  · intro x hx
    rw [hF, hF]
    have h : 0 < 6 * x ^ 4 := by positivity
    simpa using h
  · norm_num [divergence]
  · norm_num [divergence]
  · have hDeriv : deriv objective = fun x => 24 * x ^ 3 := funext fun x => by
      convert (((hasDerivAt_pow 4 x).const_mul 6).const_add 2).deriv using 1
      · congr 1
        funext z
        exact hF z
      · ring
    rw [hDeriv]
    simpa using ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 24).deriv
  · intro r m hr hm hstrong
    let e := min (r / 2) (min (m / 48) (1 / 2))
    have he : 0 < e := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
    have her : e < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hem : e ≤ m / 48 := (min_le_right _ _).trans (min_le_left _ _)
    have he1 : e ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hx : e ∈ Set.Ioo (-r) r := ⟨by linarith, her⟩
    have hy : -e ∈ Set.Ioo (-r) r := ⟨by linarith, by linarith⟩
    have h := hstrong.2 hx hy
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
    change objective ((1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e)) ≤
      (1 / 2 : ℝ) • objective e + (1 / 2 : ℝ) • objective (-e) -
        (1 / 2 : ℝ) * (1 / 2 : ℝ) * (m / 2 * ‖e - -e‖ ^ 2) at h
    simp only [smul_eq_mul, hF, Real.norm_eq_abs, sq_abs] at h
    have hesq : e ^ 2 ≤ e := by nlinarith [mul_nonneg he.le (show 0 ≤ 1 - e by linarith)]
    have hsmall : 0 < m / 2 - 6 * e ^ 2 := by linarith
    nlinarith only [h, mul_pos hsmall (pow_pos he 2)]

