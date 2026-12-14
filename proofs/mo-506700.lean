import OMAStatements.S_mo_506700

open OMA.S_mo_506700

namespace OMA.P_mo_506700

open Set Metric

lemma invertible_of_coercive {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →L[ℝ] H →L[ℝ] ℝ) (c : ℝ) (hc : 0 < c)
    (hA : ∀ h : H, c * ‖h‖ ^ 2 ≤ A h h) : A.IsInvertible := by
  have hcoer : IsCoercive A := ⟨c, hc, fun u => by have := hA u; nlinarith⟩
  have hinj : Function.Injective A := by
    intro u w huw
    have h1 := hA (u - w)
    have h2 : A (u - w) = 0 := by rw [map_sub, huw, sub_self]
    rw [h2] at h1
    simp only [zero_apply] at h1
    have : ‖u - w‖ ^ 2 ≤ 0 := by
      by_contra hne
      push Not at hne
      nlinarith
    have : ‖u - w‖ = 0 := by nlinarith [norm_nonneg (u - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hsurj : Function.Surjective A := by
    intro φ
    refine ⟨hcoer.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ H).symm φ), ?_⟩
    ext v
    rw [← IsCoercive.continuousLinearEquivOfBilin_apply hcoer]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact InnerProductSpace.toDual_symm_apply
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩

end OMA.P_mo_506700

open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_506700.main := by
  intro H _ _ _ E x₀ hE hmin ⟨c, hc, hcoer⟩
  set F : ℝ × H → ℝ := fun y => E y.1 y.2 with hFdef
  set G : ℝ × H → (H →L[ℝ] ℝ) := fun p => fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ ℝ H
    with hGdef
  have hFd : Differentiable ℝ F := hE.differentiable (by norm_num)
  have hGc : ContDiff ℝ 1 G := by
    have : ContDiff ℝ 1 (fun p => fderiv ℝ F p) := hE.fderiv_right (by norm_num)
    exact this.clm_comp contDiff_const
  have hGd : Differentiable ℝ G := hGc.differentiable (by norm_num)
  have hG : ∀ ε x, HasFDerivAt (E ε) (G (ε, x)) x := by
    intro ε x
    have h1 : HasFDerivAt (fun x : H => (ε, x)) (ContinuousLinearMap.inr ℝ ℝ H) x :=
      hasFDerivAt_prodMk_right ε x
    exact (hFd (ε, x)).hasFDerivAt.comp x h1
  set u : ℝ × H := (0, x₀) with hudef
  set A := fderiv ℝ (fun x => fderiv ℝ (E 0) x) x₀ with hAdef
  have hAeq : fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ ℝ H = A := by
    have h1 : (fun x => fderiv ℝ (E 0) x) = fun x => G (0, x) := by
      funext x; exact (hG 0 x).fderiv
    rw [hAdef, h1]
    exact ((hGd u).hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right (0:ℝ) x₀)).fderiv.symm
  have hinv : (fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ ℝ H).IsInvertible := by
    rw [hAeq]; exact OMA.P_mo_506700.invertible_of_coercive A c hc hcoer
  have hGu : G u = 0 := hmin.hasFDerivAt_eq_zero (hG 0 x₀)
  have hcda : ContDiffAt ℝ 1 G u := hGc.contDiffAt
  set ψ := hcda.implicitFunction one_ne_zero hinv with hψdef
  have hψ0 : ψ 0 = x₀ := hcda.implicitFunction_apply_self one_ne_zero hinv
  have hψeq := hcda.eventually_apply_implicitFunction one_ne_zero hinv
  have hψcd : ContDiffAt ℝ 1 ψ 0 := hcda.contDiffAt_implicitFunction one_ne_zero hinv
  have hψcont : ContinuousAt ψ 0 := hψcd.continuousAt
  -- Hessian bound near u
  set D2 := fderiv ℝ G with hD2def
  have hD2c : Continuous D2 := hGc.continuous_fderiv (by norm_num)
  obtain ⟨ρ, hρ, hρball⟩ : ∃ ρ > 0, ∀ p, dist p u < ρ → ‖D2 p - D2 u‖ < c / 2 := by
    obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.mp
      (hD2c.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (D2 u) (half_pos hc)))
    refine ⟨ρ, hρ, fun p hp => ?_⟩
    have := h (mem_ball.mpr hp)
    rw [Set.mem_preimage, mem_ball] at this
    convert this using 1
    exact (dist_eq_norm (D2 p) (D2 u)).symm
  have hbound : ∀ p, dist p u < ρ → ∀ h : H, c / 2 * ‖h‖ ^ 2 ≤ D2 p (0, h) h := by
    intro p hp h
    have e1 : D2 u (0, h) h = A h h := by
      rw [← hAeq]; rfl
    have e2 := hcoer h
    have e3 : |(D2 p - D2 u) (0, h) h| ≤ ‖D2 p - D2 u‖ * ‖((0 : ℝ), h)‖ * ‖h‖ := by
      rw [← Real.norm_eq_abs]
      exact ContinuousLinearMap.le_opNorm₂ _ _ _
    have e4 : ‖((0 : ℝ), h)‖ = ‖h‖ := by simp
    rw [e4] at e3
    have e5 : (D2 p - D2 u) (0, h) h = D2 p (0, h) h - D2 u (0, h) h := by
      simp
    rw [e5] at e3
    have e6 := (abs_le.mp e3).1
    have e7 := hρball p hp
    have e8 : ‖D2 p - D2 u‖ * ‖h‖ * ‖h‖ ≤ c / 2 * ‖h‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right e7.le (mul_nonneg (norm_nonneg h) (norm_nonneg h))
      nlinarith
    nlinarith
  -- strict minimality
  have hstrict : ∀ ε : ℝ, |ε| < ρ → ∀ z ∈ ball x₀ ρ, G (ε, z) = 0 →
      ∀ y ∈ ball x₀ ρ, y ≠ z → E ε z < E ε y := by
    intro ε hε z hz hGz y hy hyz
    set v := y - z with hv
    have hvne : v ≠ 0 := sub_ne_zero.mpr hyz
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
    have hmem : ∀ t ∈ Icc (0:ℝ) 1, dist (ε, z + t • v) u < ρ := by
      intro t ht
      have := (convex_ball x₀ ρ).add_smul_sub_mem hz hy ht
      rw [mem_ball] at this
      rw [Prod.dist_eq, hudef]
      simp only [Real.dist_eq, sub_zero]
      exact max_lt hε this
    set w : ℝ → H := fun t => z + t • v with hw
    have hwd : ∀ t, HasDerivAt w v t := by
      intro t
      have := ((hasDerivAt_id t).smul_const v).const_add z
      simp only [id, one_smul] at this
      exact this
    have hpd : ∀ t, HasDerivAt (fun t => ((ε, w t) : ℝ × H)) ((0 : ℝ), v) t := by
      intro t
      exact (hasDerivAt_const t ε).prodMk (hwd t)
    set k : ℝ → ℝ := fun t => G (ε, w t) v with hk
    have hkd : ∀ t, HasDerivAt k (D2 (ε, w t) (0, v) v) t := by
      intro t
      have h0 : HasFDerivAt G (D2 (ε, w t)) ((fun t => ((ε, w t) : ℝ × H)) t) :=
        (hGd (ε, w t)).hasFDerivAt
      have h1' := h0.comp_hasDerivAt t (hpd t)
      have h1 : HasDerivAt (fun t => G (ε, w t)) (D2 (ε, w t) (0, v)) t := h1'
      have := h1.clm_apply (hasDerivAt_const t v)
      simpa using this
    have hkmono : StrictMonoOn k (Icc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      · exact fun t _ => (hkd t).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hkd t).deriv]
        have := hbound _ (hmem t (Ioo_subset_Icc_self ht)) v
        have : 0 < c / 2 * ‖v‖ ^ 2 := by positivity
        linarith
    have hk0 : k 0 = 0 := by
      simp [hk, hw, hGz]
    set g : ℝ → ℝ := fun t => E ε (w t) with hg
    have hgd : ∀ t, HasDerivAt g (k t) t := by
      intro t
      have h0 : HasFDerivAt (E ε) (G (ε, w t)) (w t) := hG ε (w t)
      have h1 : HasDerivAt (fun t => E ε (w t)) (G (ε, w t) v) t := h0.comp_hasDerivAt t (hwd t)
      exact h1
    have hgmono : StrictMonoOn g (Icc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      · exact fun t _ => (hgd t).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hgd t).deriv]
        have := hkmono ⟨le_refl 0, zero_le_one⟩ (Ioo_subset_Icc_self ht) ht.1
        linarith
    have := hgmono ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_lt_one
    simpa [hg, hw, hv] using this
  -- choose δ
  have hev : ∀ᶠ ε in nhds (0:ℝ), G (ε, ψ ε) = 0 ∧ ψ ε ∈ ball x₀ ρ ∧ ContDiffAt ℝ 1 ψ ε ∧
      |ε| < ρ := by
    have e1 : ∀ᶠ ε in nhds (0:ℝ), G (ε, ψ ε) = 0 := by
      have := hψeq
      simpa [hGu] using this
    have e2 : ∀ᶠ ε in nhds (0:ℝ), ψ ε ∈ ball x₀ ρ := by
      apply hψcont.preimage_mem_nhds
      rw [hψ0]; exact ball_mem_nhds x₀ hρ
    have e3 : ∀ᶠ ε in nhds (0:ℝ), ContDiffAt ℝ 1 ψ ε := hψcd.eventually (by simp)
    have e4 : ∀ᶠ ε in nhds (0:ℝ), |ε| < ρ := by
      have : ball (0:ℝ) ρ ∈ nhds (0:ℝ) := ball_mem_nhds 0 hρ
      filter_upwards [this] with ε hε
      simpa [Real.dist_eq] using hε
    filter_upwards [e1, e2, e3, e4] with ε h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp hev
  have hI : ∀ ε ∈ Ioo (-δ) δ, dist ε 0 < δ := by
    intro ε hε
    rw [Real.dist_eq, sub_zero, abs_lt]; exact hε
  refine ⟨δ, ρ, ψ, hδ, hρ, hψ0, ?_, ?_⟩
  · intro ε hε
    exact (hδp (hI ε hε)).2.2.1.contDiffWithinAt
  · intro ε hε
    obtain ⟨h1, h2, _, h4⟩ := hδp (hI ε hε)
    exact ⟨h2, fun y hy hne => hstrict ε h4 (ψ ε) h2 h1 y hy hne⟩
