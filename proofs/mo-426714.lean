import OMAStatements.S_mo_426714

open OMA.S_mo_426714

theorem OMA.solution : type_of% @OMA.S_mo_426714.main := by
  intro n
  let toFun : skewHermitianSubspace n × skewHermitianSubspace n → Matrix (Fin n) (Fin n) ℂ :=
    fun p => p.1.1 + Complex.I • p.2.1
  let invFun : Matrix (Fin n) (Fin n) ℂ → skewHermitianSubspace n × skewHermitianSubspace n :=
    fun M =>
      (⟨((2 : ℂ)⁻¹) • (M - M.conjTranspose), by
          change (((2 : ℂ)⁻¹) • (M - M.conjTranspose)).conjTranspose =
            -(((2 : ℂ)⁻¹) • (M - M.conjTranspose))
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
          simp only [star_inv₀, star_ofNat]
          rw [← smul_neg, neg_sub]⟩,
       ⟨(-Complex.I * (2 : ℂ)⁻¹) • (M + M.conjTranspose), by
          change ((-Complex.I * (2 : ℂ)⁻¹) • (M + M.conjTranspose)).conjTranspose =
            -((-Complex.I * (2 : ℂ)⁻¹) • (M + M.conjTranspose))
          simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]⟩)
  refine ⟨{
    toFun := toFun
    map_add' := fun p q => by
      simp [toFun, smul_add]
      abel
    map_smul' := fun c p => by
      ext i j
      simp only [toFun, Matrix.add_apply, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd,
        Submodule.coe_smul_of_tower, Complex.real_smul, smul_eq_mul, RingHom.id_apply]
      ring
    invFun := invFun
    left_inv := fun ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ => by
      have hX' : X.conjTranspose = -X := hX
      have hY' : Y.conjTranspose = -Y := hY
      ext i j
      · simp only [invFun, toFun, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX', hY', Complex.star_def,
          Complex.conj_I, smul_eq_mul, Matrix.neg_apply]
        ring
      · simp only [invFun, toFun, Matrix.smul_apply, Matrix.add_apply,
          Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX', hY', Complex.star_def,
          Complex.conj_I, smul_eq_mul, Matrix.neg_apply]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (Y i j) * (-hI2)
    right_inv := fun M => by
      ext i j
      simp only [invFun, toFun, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(M i j + M.conjTranspose i j) / 2) * hI2
  }, ?_⟩
  intro U X Y
  simp [toFun, Matrix.mul_add, Matrix.add_mul]
