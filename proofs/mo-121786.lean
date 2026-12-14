import OMAStatements.S_mo_121786
import Mathlib
-- Credit: @pankajarm

theorem OMA.dualReprAux.{u, v, w} {W : Type u} {E : Type v} {F : Type w}
    [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (J : W →L[ℝ] E × F) (hJ : ∀ w : W, ‖J w‖ = ‖w‖) (f : W →L[ℝ] ℝ) :
    ∃ (ψ₀ : E →L[ℝ] ℝ) (ψ₁ : F →L[ℝ] ℝ),
      (∀ w : W, f w = ψ₀ (J w).1 + ψ₁ (J w).2) ∧
      ‖ψ₀‖ ≤ ‖f‖ ∧
      ‖ψ₁‖ ≤ ‖f‖ ∧
      ∀ x : E × F, |ψ₀ x.1 + ψ₁ x.2| ≤ ‖f‖ * ‖x‖ := by
  set L : W →ₗ[ℝ] E × F := (J : W →ₗ[ℝ] E × F) with hL
  have hker : LinearMap.ker L ≤ LinearMap.ker (f : W →ₗ[ℝ] ℝ) := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have h0 : ‖w‖ = 0 := by rw [← hJ w]; simp [hL] at hw; simp [hw]
    have := f.le_opNorm w
    rw [h0, mul_zero] at this
    exact norm_le_zero_iff.mp this
  let g₀ : LinearMap.range L →ₗ[ℝ] ℝ :=
    ((LinearMap.ker L).liftQ (f : W →ₗ[ℝ] ℝ) hker).comp
      (L.quotKerEquivRange.symm : LinearMap.range L →ₗ[ℝ] W ⧸ LinearMap.ker L)
  have hg₀ : ∀ w : W, g₀ ⟨L w, LinearMap.mem_range_self L w⟩ = f w := by
    intro w
    simp only [g₀, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    have : L.quotKerEquivRange.symm ⟨L w, LinearMap.mem_range_self L w⟩
        = Submodule.Quotient.mk w := L.quotKerEquivRange_symm_apply_image w _
    rw [this, Submodule.liftQ_apply]
    rfl
  have hbd : ∀ y : LinearMap.range L, ‖g₀ y‖ ≤ ‖f‖ * ‖y‖ := by
    rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hy
    rw [hg₀ w]
    have h := f.le_opNorm w
    have e : ‖(⟨L w, hy⟩ : LinearMap.range L)‖ = ‖w‖ := by
      rw [Submodule.coe_norm]; exact hJ w
    rw [e]; exact h
  let g : StrongDual ℝ (LinearMap.range L) := g₀.mkContinuous ‖f‖ hbd
  obtain ⟨Φ, hΦ, hΦn⟩ := exists_extension_norm_eq (LinearMap.range L) g
  have hΦle : ‖Φ‖ ≤ ‖f‖ := by
    rw [hΦn]; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg f) hbd
  refine ⟨Φ.comp (ContinuousLinearMap.inl ℝ E F), Φ.comp (ContinuousLinearMap.inr ℝ E F),
    ?_, ?_, ?_, ?_⟩
  · intro w
    have h1 := hΦ ⟨L w, LinearMap.mem_range_self L w⟩
    have h2 : g ⟨L w, LinearMap.mem_range_self L w⟩ = f w := by
      simp only [g, LinearMap.mkContinuous_apply]; exact hg₀ w
    rw [h2] at h1
    rw [← h1]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
    congr 1
    simp [hL]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x => ?_
    have h := Φ.le_opNorm ((x, 0) : E × F)
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.inl_apply]
    calc ‖Φ (x, 0)‖ ≤ ‖Φ‖ * ‖((x, 0) : E × F)‖ := h
      _ ≤ ‖f‖ * ‖x‖ := by
        rw [Prod.norm_def]; simp only [norm_zero]
        rw [max_eq_left (norm_nonneg x)]
        exact mul_le_mul_of_nonneg_right hΦle (norm_nonneg x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x => ?_
    have h := Φ.le_opNorm ((0, x) : E × F)
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.inr_apply]
    calc ‖Φ (0, x)‖ ≤ ‖Φ‖ * ‖((0, x) : E × F)‖ := h
      _ ≤ ‖f‖ * ‖x‖ := by
        rw [Prod.norm_def]; simp only [norm_zero]
        rw [max_eq_right (norm_nonneg x)]
        exact mul_le_mul_of_nonneg_right hΦle (norm_nonneg x)
  · intro x
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
    have e : ((x.1, 0) + (0, x.2) : E × F) = x := by simp
    rw [e]
    have h := Φ.le_opNorm x
    rw [← Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_right hΦle (norm_nonneg x))

theorem OMA.solution : type_of% @OMA.S_mo_121786.main :=
  fun J hJ f => OMA.dualReprAux J hJ f
