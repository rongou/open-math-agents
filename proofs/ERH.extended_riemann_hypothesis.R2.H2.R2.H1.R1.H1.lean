import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `ERH.extended_riemann_hypothesis.R2.H2.R2.H1.R1.H1`

We prove the three analytic and arithmetic bridge statements:
1. Functional-equation reflection: for primitive `χ` and `0 < Re(s) < 1/2`, the Gamma factor
   `gammaFactor χ s` is nonzero (by `Complex.Gammaℝ_ne_zero_of_re_pos`), so `L(s, χ) = 0` forces
   `Λ(s, χ) = 0`; applying `completedLFunction_one_sub` to the primitive inverse character `χ⁻¹`
   forces `Λ(1 - s, χ⁻¹) = 0`, hence `L(1 - s, χ⁻¹) = 0`.
2. Non-existence of primitive characters modulo `2`: every unit in `ZMod 2` equals `1`, so every
   character `χ : DirichletCharacter ℂ 2` equals `1` and has conductor `1 ≠ 2`.
3. For modulus `1`, `χ.LFunction = riemannZeta` by `DirichletCharacter.LFunction_modOne_eq`.
-/

private lemma gammaFactor_ne_zero_of_re_pos {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [ho.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private lemma dirichlet_mod_two_eq_one (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  apply MulChar.ext
  intro a
  have hne : (a : ZMod 2) ≠ 0 := by
    intro h0
    have h1 := a.mul_inv
    rw [h0, zero_mul] at h1
    exact (by decide : (0 : ZMod 2) ≠ 1) h1
  have hval_lt : (a : ZMod 2).val < 2 := ZMod.val_lt _
  have hval_ne0 : (a : ZMod 2).val ≠ 0 := by
    intro hv0
    apply hne
    rw [← ZMod.natCast_zmod_val (a : ZMod 2), hv0]
    rfl
  have hval1 : (a : ZMod 2).val = 1 := by omega
  have ha1 : (a : ZMod 2) = 1 := by
    rw [← ZMod.natCast_zmod_val (a : ZMod 2), hval1]
    rfl
  rw [ha1, map_one, map_one]

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro q _ χ hχ s hre0 hre_lt hzero
    have hχinv : χ⁻¹.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hχ
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hre0
      linarith
    have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)
    have hgam := gammaFactor_ne_zero_of_re_pos χ hre0
    have hcomp : DirichletCharacter.completedLFunction χ s = 0 := by
      rw [hL, div_eq_zero_iff] at hzero
      exact hzero.resolve_right hgam
    have hfe := hχinv.completedLFunction_one_sub s
    rw [inv_inv, hcomp, mul_zero] at hfe
    have h1s0 : 1 - s ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      simp at hr
      linarith
    refine ⟨hχinv, ?_⟩
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl h1s0),
      hfe, zero_div]
  · intro χ hχ
    have h1 : χ = 1 := dirichlet_mod_two_eq_one χ
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hχ
    omega
  · intro χ
    exact DirichletCharacter.LFunction_modOne_eq
