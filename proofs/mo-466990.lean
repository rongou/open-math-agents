import OMAStatements.S_mo_466990

open OMA.S_mo_466990

open scoped InnerProductSpace ZeroAtInfty

theorem OMA.solution : type_of% @OMA.S_mo_466990.main := by
  intro X H _ _ _ _ _ _ feature B hB hfeat test htest
  let Tl : H →ₗ[ℝ] C₀(X, ℝ) :=
    { toFun := test
      map_add' := by
        intro a b
        ext x
        simp [htest, inner_add_right]
      map_smul' := by
        intro c a
        ext x
        simp [htest, inner_smul_right] }
  have hTl : ∀ h, ‖Tl h‖ ≤ B * ‖h‖ := by
    intro h
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    rw [BoundedContinuousFunction.norm_le (mul_nonneg hB (norm_nonneg h))]
    intro x
    show ‖test h x‖ ≤ _
    rw [htest]
    calc ‖⟪feature x, h⟫_ℝ‖ ≤ ‖feature x‖ * ‖h‖ := norm_inner_le_norm _ _
      _ ≤ B * ‖h‖ := mul_le_mul_of_nonneg_right (hfeat x) (norm_nonneg h)
  let T : H →L[ℝ] C₀(X, ℝ) := Tl.mkContinuous B hTl
  have hT : ‖T‖ ≤ B := LinearMap.mkContinuous_norm_le _ hB _
  let meanl : StrongDual ℝ C₀(X, ℝ) →ₗ[ℝ] H :=
    { toFun := fun μ => (InnerProductSpace.toDual ℝ H).symm (μ.comp T)
      map_add' := by
        intro a b
        apply ext_inner_right ℝ
        intro v
        simp [InnerProductSpace.toDual_symm_apply, inner_add_left]
      map_smul' := by
        intro c a
        apply ext_inner_right ℝ
        intro v
        simp [InnerProductSpace.toDual_symm_apply, inner_smul_left] }
  have hmeanl : ∀ μ, ‖meanl μ‖ ≤ B * ‖μ‖ := by
    intro μ
    show ‖(InnerProductSpace.toDual ℝ H).symm (μ.comp T)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map, mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
  let mean : StrongDual ℝ C₀(X, ℝ) →L[ℝ] H :=
    @LinearMap.mkContinuous ℝ ℝ (StrongDual ℝ C₀(X, ℝ)) H _ _ _ _ _ _ (RingHom.id ℝ) meanl B hmeanl
  have hmean : ∀ (μ : StrongDual ℝ C₀(X, ℝ)) (h : H), ⟪mean μ, h⟫_ℝ = μ (test h) := by
    intro μ h
    show ⟪(InnerProductSpace.toDual ℝ H).symm (μ.comp T), h⟫_ℝ = μ (test h)
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨mean, hmean, ?_, ?_⟩
  · intro μ
    rw [mul_comm]
    exact hmeanl μ
  · refine WeakBilin.continuous_of_continuous_eval _ ?_
    intro f
    have key : ∀ μ : WeakDual ℝ C₀(X, ℝ),
        f (mean μ.toStrongDual) = μ (test ((InnerProductSpace.toDual ℝ H).symm f)) := by
      intro μ
      have h1 := hmean μ.toStrongDual ((InnerProductSpace.toDual ℝ H).symm f)
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply] at h1
      exact h1
    show Continuous fun μ : WeakDual ℝ C₀(X, ℝ) => f (mean μ.toStrongDual)
    exact (WeakDual.eval_continuous
      (test ((InnerProductSpace.toDual ℝ H).symm f))).congr (fun μ => (key μ).symm)
