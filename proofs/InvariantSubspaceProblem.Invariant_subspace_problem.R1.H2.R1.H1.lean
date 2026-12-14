import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1

open scoped lp

theorem OMA.solution : OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1.H1 := by
  intro h T hT
  have hne : T ≠ 0 := by
    intro h0
    have hinj := (hT 0).1
    simp only [h0, zero_smul, sub_zero] at hinj
    have hx : (lp.single 2 0 (1 : ℂ) : ℓ²(ℕ, ℂ)) ≠ 0 := by
      intro hz
      have := congrArg (fun f : ℓ²(ℕ, ℂ) => f 0) hz
      simp at this
    exact hx (hinj (by simp))
  have hnorm : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  set c : ℂ := ((‖T‖ : ℝ) : ℂ)⁻¹ with hc
  have hc0 : c ≠ 0 := by simp [hc, hnorm]
  set S := c • T with hS
  have hS1 : ‖S‖ = 1 := by
    rw [hS, norm_smul, hc, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact inv_mul_cancel₀ hnorm
  have hshift : ∀ w : ℂ, S - w • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)
      = c • (T - (c⁻¹ * w) • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) := by
    intro w
    rw [hS, smul_sub, smul_smul, mul_inv_cancel_left₀ hc0]
  have hgood : ∀ w : ℂ, Function.Injective (S - w • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) ∧
      DenseRange (S - w • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) := by
    intro w
    obtain ⟨hi, hd⟩ := hT (c⁻¹ * w)
    rw [hshift w]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply hi
      simpa [hc0] using hxy
    · have hcont : Continuous (fun v : ℓ²(ℕ, ℂ) => c • v) := continuous_const_smul c
      have hsurj : Function.Surjective (fun v : ℓ²(ℕ, ℂ) => c • v) :=
        fun v => ⟨c⁻¹ • v, by simp [smul_smul, hc0]⟩
      have := hsurj.denseRange.comp hd hcont
      convert this using 1
      funext v
      rfl
  obtain ⟨V⟩ := h S hS1 hgood
  refine ⟨⟨V.toSubspace, V.ne_bot, V.ne_top, V.is_closed, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  have hm : S x ∈ V.toSubspace := V.is_fixed ⟨x, hx, rfl⟩
  have : T x = c⁻¹ • S x := by simp [hS, smul_smul, hc0]
  change T x ∈ V.toSubspace
  rw [this]
  exact V.toSubspace.smul_mem _ hm
