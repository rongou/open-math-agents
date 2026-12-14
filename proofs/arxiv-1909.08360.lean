import OMAStatements.S_arxiv_1909_08360

open OMA.S_arxiv_1909_08360

private theorem exp_linear_deriv (a x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (a * y)) (Real.exp (a * x) * a) x := by
  simpa using ((hasDerivAt_id' x).const_mul a).exp

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08360.main := by
  intro ν lam hν hlam w₀ forcing W hw hW
  classical
  let V := vorticityFormula ν lam w₀ forcing
  have hv0 : V 0 = w₀ := by
    by_cases h : ν = lam <;> simp [V, vorticityFormula, h]
  have hV (x : ℝ) :
      HasDerivAt V (forcing * Real.exp (-lam * x) - ν * V x) x := by
    have hn := exp_linear_deriv (-ν) x
    have hl := exp_linear_deriv (-lam) x
    by_cases h : ν = lam
    · subst lam
      simp only [V, vorticityFormula, if_pos rfl]
      convert (hn.mul_const w₀).add (((hasDerivAt_id' x).mul hn).mul_const forcing) using 1 <;> try rfl
      · funext y
        simp [V, vorticityFormula]
      · simp only [if_true]
        ring
    · simp only [V, vorticityFormula, if_neg h]
      convert (hn.mul_const w₀).add ((hl.sub hn).const_mul (forcing / (ν - lam))) using 1 <;> try rfl
      · funext y
        simp [V, vorticityFormula, h]
      · field_simp [sub_ne_zero.mpr h]
        <;> ring
  let D : ℝ → ℝ := fun x => (W x - V x) * Real.exp (ν * x)
  have hd (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) :
      HasDerivWithinAt D 0 (Set.Ici 0) x := by
    have hh := ((hW x hx).sub (hV x).hasDerivWithinAt).mul
      (exp_linear_deriv ν x).hasDerivWithinAt
    convert hh using 1 <;> first | rfl | (try simp only [if_true, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; ring) | (funext y; simp [V, vorticityFormula, *])
  intro t ht
  have hb := (convex_Ici (𝕜 := ℝ) (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (C := 0) (fun x _ => by simp) (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from Set.mem_Ici.mpr le_rfl) ht
  have hD0 : D 0 = 0 := by simp [D, hw, hv0]
  have hDt : D t = 0 := by
    simpa [hD0] using hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp hDt).resolve_right (Real.exp_pos _).ne')
