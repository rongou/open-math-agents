import OMAStatements.S_mo_224435

open OMA.S_mo_224435

open MeasureTheory Filter Topology

namespace OMA.P_mo_224435
end OMA.P_mo_224435

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224435.main) := by
  intro h
  let T : W0 →L[ℝ] ℝ := (BoundedContinuousFunction.evalCLM ℝ (0:ℝ)).comp
    ((ContinuousLinearMap.snd ℝ Bounded Bounded).comp W0.subtypeL)
  obtain ⟨f, g, hf, hg, hT⟩ := h T
  have hT' : ∀ φ : Tests, deriv φ 0 = (∫ x, f x * φ x) - ∫ x, g x * deriv φ x := by
    intro φ
    rw [← hT φ]
    show deriv φ 0 = (TestFunction.lineDerivCLM ℝ (1:ℝ) φ : Tests) 0
    rw [TestFunction.lineDerivCLM_apply_of_le le_top,
      (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
    rfl
  let β : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ρ : ℝ → ℝ := fun x => x * β x
  have hρc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := contDiff_id.mul β.contDiff
  have hρs : HasCompactSupport ρ := by
    show HasCompactSupport ((fun x : ℝ => x) * ⇑β)
    exact β.hasCompactSupport.mul_left
  have hρ0 : deriv ρ 0 = 1 := by
    have hd : HasDerivAt ρ (1 * β 0 + 0 * deriv β 0) 0 :=
      (hasDerivAt_id' (0:ℝ)).mul ((β.contDiff (n := 1)).differentiable one_ne_zero 0).hasDerivAt
    rw [hd.deriv, β.one_of_mem_closedBall (by simp [β])]
    ring
  obtain ⟨C0, hC0⟩ := hρc.continuous.bounded_above_of_compact_support hρs
  have hdc : Continuous (deriv ρ) := hρc.continuous_deriv (by simp)
  obtain ⟨C1, hC1⟩ := hdc.bounded_above_of_compact_support hρs.deriv
  obtain ⟨R, hR⟩ := hρs.deriv.isCompact.isBounded.subset_closedBall (0:ℝ)
  have hφ : ∀ n : ℕ, ∃ φ : Tests, ∀ x, φ x = ρ (((n:ℝ)+1) * x) / ((n:ℝ)+1) := by
    intro n
    refine ⟨⟨fun x => ρ (((n:ℝ)+1) * x) / ((n:ℝ)+1), ?_, ?_, ?_⟩, fun x => rfl⟩
    · exact (hρc.comp (contDiff_const.mul contDiff_id)).div_const _
    · have hc := hρs.comp_smul (c := ((n:ℝ)+1)) (by positivity)
      refine hc.mono ?_
      intro x hx
      simp only [Function.mem_support, smul_eq_mul] at hx ⊢
      intro h0
      exact hx (by rw [h0]; simp)
    · simp
  choose φ hφ using hφ
  have hderiv : ∀ (n : ℕ) (x : ℝ), deriv (φ n) x = deriv ρ (((n:ℝ)+1) * x) := by
    intro n x
    have e : (φ n : ℝ → ℝ) = fun x => ρ (((n:ℝ)+1) * x) / ((n:ℝ)+1) := funext (hφ n)
    rw [e]
    have h1 : HasDerivAt (fun x => ((n:ℝ)+1) * x) ((n:ℝ)+1) x := by
      simpa using (hasDerivAt_id' x).const_mul ((n:ℝ)+1)
    have hd : HasDerivAt (fun x => ρ (((n:ℝ)+1) * x))
        (deriv ρ (((n:ℝ)+1) * x) * ((n:ℝ)+1)) x :=
      (hρc.differentiable (by simp) _).hasDerivAt.comp x h1
    rw [(hd.div_const ((n:ℝ)+1)).deriv]
    field_simp
  have hone : ∀ n : ℕ, (∫ x, f x * φ n x) - (∫ x, g x * deriv (φ n) x) = 1 := by
    intro n
    rw [← hT', hderiv]
    simpa using hρ0
  have L1 : Tendsto (fun n : ℕ => ∫ x, f x * φ n x) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun x => C0 * ‖f x‖)
      (F := fun n x => f x * φ n x) (f := fun _ => 0)
      (fun n => hf.aestronglyMeasurable.mul (φ n).continuous.aestronglyMeasurable)
      (hf.norm.const_mul C0) ?_ ?_
    · simpa using this
    · intro n
      refine ae_of_all _ (fun x => ?_)
      rw [norm_mul, hφ, norm_div, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1),
        mul_comm C0]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (div_le_self (norm_nonneg _) (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])).trans (hC0 _)
    · refine ae_of_all _ (fun x => ?_)
      have hb : Tendsto (fun n : ℕ => φ n x) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n : ℕ => C0 * (1 / ((n:ℝ) + 1))) (fun n => ?_) ?_
        · rw [hφ, norm_div, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1), mul_one_div]
          exact div_le_div_of_nonneg_right (hC0 _) (by positivity)
        · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C0
      simpa using hb.const_mul (f x)
  have L2 : Tendsto (fun n : ℕ => ∫ x, g x * deriv (φ n) x) atTop (𝓝 0) := by
    simp_rw [hderiv]
    have := tendsto_integral_of_dominated_convergence (fun x => C1 * ‖g x‖)
      (F := fun n x => g x * deriv ρ (((n:ℝ)+1) * x)) (f := fun _ => 0)
      (fun n => hg.aestronglyMeasurable.mul
        (hdc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (hg.norm.const_mul C1) ?_ ?_
    · simpa using this
    · intro n
      refine ae_of_all _ (fun x => ?_)
      rw [norm_mul, mul_comm C1]
      exact mul_le_mul_of_nonneg_left (hC1 _) (norm_nonneg _)
    · filter_upwards [(Set.countable_singleton (0:ℝ)).ae_notMem volume] with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      have hx' : 0 < |x| := abs_pos.mpr hx0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (R / |x|)] with n hn
      have hlt : R < |((n:ℝ)+1) * x| := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)+1)]
        rw [div_lt_iff₀ hx'] at hn
        nlinarith [abs_nonneg x]
      have hnot : ((n:ℝ)+1) * x ∉ tsupport (deriv ρ) := by
        intro hmem
        have hm := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
        linarith
      show (0:ℝ) = g x * deriv ρ (((n:ℝ)+1) * x)
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have L := L1.sub L2
  simp only [hone, sub_zero] at L
  have h10 : (1:ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds L
  norm_num at h10
