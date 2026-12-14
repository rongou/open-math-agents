import OMAStatements.S_mo_55547
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

open OMA.S_mo_55547 MeasureTheory intervalIntegral
open scoped Gradient InnerProductSpace

private lemma norm_symp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : E →L[ℝ] E) (hJ_skew : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)
    (hJ_sq : ∀ x : E, J (J x) = -x) (x : E) :
    ‖J x‖ = ‖x‖ := by
  have hsq : ‖J x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    rw [hJ_skew, hJ_sq, inner_neg_right, neg_neg]
  nlinarith [norm_nonneg (J x), norm_nonneg x]

private lemma vectorField_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E →L[ℝ] E) (hJ_skew : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)
    (hJ_sq : ∀ x : E, J (J x) = -x) {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {L : ℝ} (hb : ∀ x : E, ‖fderiv ℝ (gradient h) x‖ ≤ L)
    (X : E → E) (hX : ∀ x v : E, ⟪J (X x), v⟫_ℝ = fderiv ℝ h x v) :
    ∀ x y : E, ‖X y - X x‖ ≤ L * ‖y - x‖ := by
  have hX_eq : X = fun x => -J (gradient h x) := by
    ext x
    have hJx : J (X x) = gradient h x := by
      apply ext_inner_right ℝ
      intro v
      rw [hX x v, ← toDual_gradient]
      rfl
    have := congrArg J hJx
    rw [hJ_sq] at this
    simpa [neg_eq_iff_eq_neg] using this
  have hdiff_fderiv : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hgrad_eq : gradient h = fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ h x) := rfl
  have hdiff_grad : Differentiable ℝ (gradient h) := by
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.differentiable.comp
      hdiff_fderiv
  intro x y
  rw [hX_eq]
  change ‖-J (gradient h y) - -J (gradient h x)‖ ≤ L * ‖y - x‖
  rw [neg_sub_neg, ← map_sub, norm_symp_eq J hJ_skew hJ_sq, norm_sub_rev]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff_grad z)
    (fun z _ => hb z) convex_univ (Set.mem_univ x) (Set.mem_univ y)

private lemma continuous_memLp_Ioc {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Set.Ioc 0 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hC t (Set.Ioc_subset_Icc_self ht))

private lemma coord_wirtinger {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf'_cont : Continuous f') (hper : f 1 = f 0) (hmean : ∫ t in (0 : ℝ)..1, f t = 0) :
    (2 * Real.pi) ^ 2 * ∫ t in (0 : ℝ)..1, (f t) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, (f' t) ^ 2 := by
  let g : ℝ → ℂ := fun t => (f t : ℂ)
  let g' : ℝ → ℂ := fun t => (f' t : ℂ)
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t =>
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hf t)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp
    (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt)
  have hg'_cont : Continuous g' := Complex.continuous_ofReal.comp hf'_cont
  have hsum_g := hasSum_sq_fourierCoeffOn zero_lt_one (continuous_memLp_Ioc hg_cont)
  have hsum_g' := hasSum_sq_fourierCoeffOn zero_lt_one (continuous_memLp_Ioc hg'_cont)
  have h0 : fourierCoeffOn zero_lt_one g 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, one_smul, neg_zero, fourier_zero, g]
    rw [intervalIntegral.integral_ofReal, hmean, Complex.ofReal_zero, smul_zero]
  have hterm : ∀ n : ℤ, ‖fourierCoeffOn zero_lt_one g n‖ ^ 2 ≤
      (1 / (2 * Real.pi) ^ 2) * ‖fourierCoeffOn zero_lt_one g' n‖ ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [h0, norm_zero, sq, mul_zero]
      positivity
    · have hrec := fourierCoeffOn_of_hasDerivAt zero_lt_one hn (fun t _ => hg t)
        (hg'_cont.intervalIntegrable 0 1)
      have hdiff : g 1 - g 0 = 0 := by simp [g, hper]
      rw [hdiff, mul_zero, zero_sub] at hrec
      simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul] at hrec
      have hnorm : ‖fourierCoeffOn zero_lt_one g n‖ =
          (1 / (2 * Real.pi * |(n : ℝ)|)) * ‖fourierCoeffOn zero_lt_one g' n‖ := by
        rw [hrec, norm_mul, norm_neg, norm_div, norm_one]
        have hpi : 0 < Real.pi := Real.pi_pos
        have h2piI : ‖(-2 : ℂ) * Real.pi * Complex.I * n‖ = 2 * Real.pi * |(n : ℝ)| := by
          rw [norm_mul, norm_mul, norm_mul]
          simp [abs_of_pos hpi, Complex.norm_I, Complex.norm_intCast]
        rw [h2piI, one_div]
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        exact_mod_cast Int.one_le_abs hn
      have hinv : 1 / (2 * Real.pi * |(n : ℝ)|) ≤ 1 / (2 * Real.pi) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [Real.pi_pos]
      have hnorm_le : ‖fourierCoeffOn zero_lt_one g n‖ ≤
          (1 / (2 * Real.pi)) * ‖fourierCoeffOn zero_lt_one g' n‖ := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      have hsq : ‖fourierCoeffOn zero_lt_one g n‖ ^ 2 ≤
          ((1 / (2 * Real.pi)) * ‖fourierCoeffOn zero_lt_one g' n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      calc ‖fourierCoeffOn zero_lt_one g n‖ ^ 2
          ≤ ((1 / (2 * Real.pi)) * ‖fourierCoeffOn zero_lt_one g' n‖) ^ 2 := hsq
        _ = (1 / (2 * Real.pi) ^ 2) * ‖fourierCoeffOn zero_lt_one g' n‖ ^ 2 := by ring
  have htsum : ∑' n : ℤ, ‖fourierCoeffOn zero_lt_one g n‖ ^ 2 ≤
      ∑' n : ℤ, (1 / (2 * Real.pi) ^ 2) * ‖fourierCoeffOn zero_lt_one g' n‖ ^ 2 :=
    hsum_g.summable.tsum_le_tsum hterm (hsum_g'.summable.mul_left _)
  rw [hsum_g.tsum_eq, tsum_mul_left, hsum_g'.tsum_eq] at htsum
  simp only [sub_zero, inv_one, one_smul, g, g', Complex.norm_real, Real.norm_eq_abs, sq_abs]
    at htsum
  have hpi2 : 0 < (2 * Real.pi) ^ 2 := by positivity
  calc (2 * Real.pi) ^ 2 * ∫ x in (0 : ℝ)..1, f x ^ 2
      ≤ (2 * Real.pi) ^ 2 * ((1 / (2 * Real.pi) ^ 2) * ∫ x in (0 : ℝ)..1, f' x ^ 2) :=
        mul_le_mul_of_nonneg_left htsum hpi2.le
    _ = ∫ x in (0 : ℝ)..1, f' x ^ 2 := by field_simp

theorem OMA.solution : type_of% @OMA.S_mo_55547.main := by
  intro E _ _ _ J hJ_skew hJ_sq h hh L hL hb X hX γ hγ hper
  have hL0 : 0 ≤ L := le_trans (norm_nonneg _) (hb 0)
  have hLip := vectorField_lipschitz J hJ_skew hJ_sq hh hb X hX
  have hX_cont : Continuous X :=
    continuous_iff_continuousAt.mpr fun x =>
      Metric.continuousAt_iff.mpr fun ε hε => by
        refine ⟨ε / (L + 1), by positivity, fun {y} hy => ?_⟩
        rw [dist_eq_norm]
        calc ‖X y - X x‖ ≤ L * ‖y - x‖ := hLip x y
          _ ≤ (L + 1) * ‖y - x‖ := by gcongr; linarith
          _ < (L + 1) * (ε / (L + 1)) :=
            mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hy) (by positivity)
          _ = ε := by field_simp
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hγ'_cont : Continuous (fun t => X (γ t)) := hX_cont.comp hγ_cont
  let γbar : E := ∫ t in (0 : ℝ)..1, γ t
  have hγ1 : γ 1 = γ 0 := by simpa using hper 0
  have hint_deriv : ∫ t in (0 : ℝ)..1, X (γ t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hγ t)
      (hγ'_cont.intervalIntegrable 0 1), hγ1, sub_self]
  let b := stdOrthonormalBasis ℝ E
  have hwirt_coord : ∀ i, (2 * Real.pi) ^ 2 * ∫ t in (0 : ℝ)..1, ⟪b i, γ t - γbar⟫_ℝ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ⟪b i, X (γ t)⟫_ℝ ^ 2 := by
    intro i
    refine coord_wirtinger (f := fun t => ⟪b i, γ t - γbar⟫_ℝ) (f' := fun t => ⟪b i, X (γ t)⟫_ℝ)
      (fun t => (innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt t ((hγ t).sub_const γbar))
      ((innerSL ℝ (b i)).continuous.comp hγ'_cont)
      (by simp [hγ1]) ?_
    have hcomm : ∫ t in (0 : ℝ)..1, ⟪b i, γ t - γbar⟫_ℝ =
        ⟪b i, ∫ t in (0 : ℝ)..1, (γ t - γbar)⟫_ℝ := by
      simpa only [innerSL_apply_apply] using
        ((innerSL ℝ (b i)).intervalIntegral_comp_comm (μ := volume) (f := fun t => γ t - γbar)
          ((hγ_cont.sub continuous_const).intervalIntegrable 0 1))
    rw [hcomm, intervalIntegral.integral_sub (hγ_cont.intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul, sub_self,
      inner_zero_right]
  have integral_norm_sq (g : ℝ → E) (hg : Continuous g) :
      (∑ i, ∫ t in (0 : ℝ)..1, ⟪b i, g t⟫_ℝ ^ 2) =
        ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 := by
    rw [← intervalIntegral.integral_finsetSum]
    · exact intervalIntegral.integral_congr fun t _ => b.sum_sq_inner_right (g t)
    · exact fun i _ => (((innerSL ℝ (b i)).continuous.comp hg).pow 2).intervalIntegrable 0 1
  have hwirt : (2 * Real.pi) ^ 2 * ∫ t in (0 : ℝ)..1, ‖γ t - γbar‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖X (γ t)‖ ^ 2 := by
    have hsum1 := integral_norm_sq (fun t => γ t - γbar) (hγ_cont.sub continuous_const)
    rw [← hsum1, ← integral_norm_sq _ hγ'_cont, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hwirt_coord i
  have hlip_int : ∫ t in (0 : ℝ)..1, ‖X (γ t)‖ ^ 2 ≤
      L ^ 2 * ∫ t in (0 : ℝ)..1, ‖γ t - γbar‖ ^ 2 := by
    have hshift : ∫ t in (0 : ℝ)..1, ‖X (γ t)‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..1, ‖X (γ t) - X γbar‖ ^ 2 := by
      have hid : ∀ t, ‖X (γ t) - X γbar‖ ^ 2 =
          ‖X (γ t)‖ ^ 2 - 2 * ⟪X (γ t), X γbar⟫_ℝ + ‖X γbar‖ ^ 2 := fun t =>
        norm_sub_sq_real (X (γ t)) (X γbar)
      simp_rw [hid]
      have h1 : IntervalIntegrable (fun t => ‖X (γ t)‖ ^ 2) volume 0 1 :=
        (hγ'_cont.norm.pow 2).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun t => 2 * ⟪X (γ t), X γbar⟫_ℝ) volume 0 1 :=
        (continuous_const.mul (hγ'_cont.inner continuous_const)).intervalIntegrable 0 1
      have h3 : IntervalIntegrable (fun _ : ℝ => ‖X γbar‖ ^ 2) volume 0 1 :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const, sub_zero, one_smul]
      have hcross : ∫ t in (0 : ℝ)..1, 2 * ⟪X (γ t), X γbar⟫_ℝ = 0 := by
        rw [intervalIntegral.integral_const_mul]
        have hcomm : ∫ t in (0 : ℝ)..1, ⟪X (γ t), X γbar⟫_ℝ =
            ⟪∫ t in (0 : ℝ)..1, X (γ t), X γbar⟫_ℝ := by
          have hsymm : (fun t => ⟪X (γ t), X γbar⟫_ℝ) =
              fun t => ⟪X γbar, X (γ t)⟫_ℝ := by
            ext t; exact real_inner_comm _ _
          rw [hsymm, real_inner_comm]
          simpa only [innerSL_apply_apply] using
            ((innerSL ℝ (X γbar)).intervalIntegral_comp_comm (μ := volume)
              (f := fun t => X (γ t)) (hγ'_cont.intervalIntegrable 0 1))
        rw [hcomm, hint_deriv, inner_zero_left, mul_zero]
      rw [hcross, sub_zero]
      linarith [sq_nonneg ‖X γbar‖]
    calc ∫ t in (0 : ℝ)..1, ‖X (γ t)‖ ^ 2
        ≤ ∫ t in (0 : ℝ)..1, ‖X (γ t) - X γbar‖ ^ 2 := hshift
      _ ≤ ∫ t in (0 : ℝ)..1, L ^ 2 * ‖γ t - γbar‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (((hγ'_cont.sub continuous_const).norm.pow 2).intervalIntegrable 0 1)
            ((continuous_const.mul ((hγ_cont.sub continuous_const).norm.pow 2)).intervalIntegrable 0 1)
            fun t _ => ?_
          have ht := hLip γbar (γ t)
          calc ‖X (γ t) - X γbar‖ ^ 2
              ≤ (L * ‖γ t - γbar‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ht 2
            _ = L ^ 2 * ‖γ t - γbar‖ ^ 2 := by ring
      _ = L ^ 2 * ∫ t in (0 : ℝ)..1, ‖γ t - γbar‖ ^ 2 :=
          intervalIntegral.integral_const_mul _ _
  have hI_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖γ t - γbar‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hL2 : L ^ 2 < (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_pos]
  have hI_zero : ∫ t in (0 : ℝ)..1, ‖γ t - γbar‖ ^ 2 = 0 := by nlinarith [hwirt, hlip_int]
  have hcont_sq : Continuous (fun t => ‖γ t - γbar‖ ^ 2) :=
    (hγ_cont.sub continuous_const).norm.pow 2
  have h_eq_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = γbar := by
    intro t ht
    by_contra hne
    have hpos_t : 0 < ‖γ t - γbar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hpos_int := intervalIntegral.integral_pos zero_lt_one hcont_sq.continuousOn
      (fun s _ => sq_nonneg _) ⟨t, ht, hpos_t⟩
    linarith
  have h0_eq : γ 0 = γbar := h_eq_Icc 0 (Set.left_mem_Icc.mpr zero_le_one)
  intro t
  have hfract : γ t = γ (Int.fract t) := by
    calc
      γ t = γ (Int.fract t + ⌊t⌋) := by rw [Int.fract_add_floor]
      _ = γ (Int.fract t) := by
        simpa only [mul_one] using (show Function.Periodic γ 1 from hper).int_mul ⌊t⌋ (Int.fract t)
  rw [hfract, h_eq_Icc (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, h0_eq]
