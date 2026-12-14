import OMAStatements.S_mo_309287

open TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309287.main) := by
  intro hmain
  let u := (TensorProduct.rid ℤ (ℤ × ℤ)).toLinearMap
  have heq := hmain ℤ (ℤ × ℤ) ℤ (ℤ × ℤ) (1, 0) u
  have hv := congr_fun heq (LinearMap.snd ℤ ℤ ℤ)
  simp only [OMA.S_mo_309287.p, OMA.S_mo_309287.smulDom, OMA.S_mo_309287.smulTarget,
    OMA.S_mo_309287.smulHom, LinearMap.comp_apply, u, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_one] at hv
  change TensorProduct.rid ℤ (ℤ × ℤ) (((1 : ℤ), 0) ⊗ₜ[ℤ] 1) =
    TensorProduct.rid ℤ (ℤ × ℤ) (((1 : ℤ), 1) ⊗ₜ[ℤ] 0) at hv
  rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul, zero_smul] at hv
  exact one_ne_zero (congr_arg Prod.fst hv)
