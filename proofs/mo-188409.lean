import OMAStatements.S_mo_188409

open OMA.S_mo_188409 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_188409.main := by
  intro a b z r ha hb hz hr
  refine ⟨fun x => ⟨fun h => ?_, fun ⟨h1, h2⟩ => by ext i; fin_cases i <;> simp [field, h1, h2]⟩,
    fun s d _ _ => ⟨fun h => ?_, ?_, fun hth => ⟨fun x hi => ⟨by unfold energy; positivity, ?_⟩,
      fun x t hx hi _ => ?_⟩⟩⟩
  · have h3 := congrFun h 3
    have h2 := congrFun h 2
    simp [field] at h3 h2
    have h1 : x 1 = 0 := h3.resolve_left hr.ne'
    exact ⟨h1, by nlinarith⟩
  · ext i
    fin_cases i <;> simp [field, J, dotProduct, Fin.sum_univ_four] <;> ring
  · rw [Matrix.charpoly, Matrix.det_succ_column_zero]
    simp [Matrix.charmatrix, J, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix,
      Matrix.scalar_apply, Matrix.diagonal, Fin.succAbove]
    ring
  · refine ⟨fun he => ?_, fun h => by subst h; simp [energy]⟩
    unfold energy at he
    have hc : 0 < 2 * r / a := by positivity
    have hk : 0 < r / b := by positivity
    have h1 : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 1 + x 2 - s), sq_nonneg (x 0 + x 1 + x 2 + x 3 - s - d),
        mul_nonneg hk.le (sq_nonneg (x 2))]
    have h2 : x 2 = 0 := by
      by_contra h2
      nlinarith [sq_nonneg (x 0 + x 1 + x 2 - s), sq_nonneg (x 0 + x 1 + x 2 + x 3 - s - d),
        mul_pos hk (sq_pos_of_ne_zero h2)]
    have h0 : x 0 = s := by nlinarith [sq_nonneg (x 0 + x 1 + x 2 + x 3 - s - d)]
    ext i
    fin_cases i <;> dsimp <;> nlinarith
  · have hL := ((hx 0).add (hx 1)).add (hx 2)
    have hV := (((((hL.sub_const s).pow 2).add ((hx 1).const_mul (2 * r / a))).add
      (((hx 2).pow 2).const_mul (r / b))).add (((hL.add (hx 3)).sub_const s |>.sub_const d).pow 2))
    have hV' : HasDerivAt (fun u => energy a b r s d (x u))
        (-(2 * r / a * ((b + r - a * s) * x t 1) + 2 * r * x t 1 ^ 2 +
          2 * r / b * z * x t 2 ^ 2)) t :=
      hV.congr_deriv (by simp [field]; field_simp; ring)
    rw [hV'.deriv]
    have : 0 ≤ b + r - a * s := by linarith
    have : 0 ≤ 2 * r / a * ((b + r - a * s) * x t 1) + 2 * r * x t 1 ^ 2 +
        2 * r / b * z * x t 2 ^ 2 := by positivity
    linarith
