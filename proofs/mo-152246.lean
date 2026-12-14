import OMAStatements.S_mo_152246

private lemma map_two_smul_mem
    {V : Type} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℂ (TensorProduct ℚ ℂ V)) :
    ∀ x ∈ W, TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ)
      ((2 : ℚ) • (LinearMap.id : V →ₗ[ℚ] V)) x ∈ W := by
  intro x hx
  have hmap : TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ)
      ((2 : ℚ) • (LinearMap.id : V →ₗ[ℚ] V)) x = (2 : ℂ) • x := by
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c v =>
      simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Rat.smul_def]
    | add a b ha hb =>
      simp [map_add, ha, hb, smul_add]
  rw [hmap]
  exact W.smul_mem (2 : ℂ) hx

theorem OMA.solution : type_of% @OMA.S_mo_152246.main := by
  intro V _ _ V20 V11 V02 q ⟨v, hv⟩
  let φ : V ≃ₗ[ℚ] V :=
    { toLinearMap := (2 : ℚ) • (LinearMap.id : V →ₗ[ℚ] V)
      invFun := fun x => ((2 : ℚ)⁻¹) • x
      left_inv := fun x => by
        simp [smul_smul]
      right_inv := fun x => by
        simp [smul_smul] }
  refine ⟨φ, map_two_smul_mem V20, map_two_smul_mem V11, map_two_smul_mem V02, ?_⟩
  intro hiso
  have h1 : q (φ v) = q v := hiso v
  have h2 : q (φ v) = (2 : ℚ) * (2 : ℚ) * q v := by
    change q ((2 : ℚ) • v) = (2 : ℚ) * (2 : ℚ) * q v
    rw [QuadraticMap.map_smul]
    simp [smul_eq_mul]
  rw [h2] at h1
  have h3 : (3 : ℚ) * q v = 0 := by linarith
  have h4 : q v = 0 := by
    rcases mul_eq_zero.mp h3 with h3' | hqv
    · norm_num at h3'
    · exact hqv
  exact hv h4
