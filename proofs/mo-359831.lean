import OMAStatements.S_mo_359831

open MeasureTheory FourierTransform Real
open scoped SchwartzMap RealInnerProductSpace Topology Pointwise

section Part1

private noncomputable def C_sobolev (s : ℝ) : ℝ :=
  Real.sqrt ((1 + 2 * (4 : ℝ) ^ (2 * s)) * ∫ ξ : ℝ, (1 + |ξ| ^ (2 * s))⁻¹)

private lemma integrable_inv_one_add_rpow {s : ℝ} (hs : 1 / 2 < s) :
    Integrable (fun ξ : ℝ => (1 + |ξ| ^ (2 * s))⁻¹) volume := by
  have hs0 : 0 ≤ 2 * s := by linarith
  have hcont : Continuous (fun ξ : ℝ => (1 + |ξ| ^ (2 * s))⁻¹) := by
    refine Continuous.inv₀ (continuous_const.add (continuous_abs.rpow_const fun _ => Or.inr hs0))
      fun ξ => by positivity
  have h1 : IntegrableOn (fun ξ : ℝ => (1 + |ξ| ^ (2 * s))⁻¹) (Set.Icc (-1) 1) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hpow : IntegrableOn (fun ξ : ℝ => ξ ^ (-2 * s)) (Set.Ioi 1) volume := by
    rw [integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)]
    linarith
  have h2 : IntegrableOn (fun ξ : ℝ => (1 + |ξ| ^ (2 * s))⁻¹) (Set.Ioi 1) volume := by
    refine hpow.mono' (hcont.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 1 < ξ)
    have hξ0 : 0 < ξ := by linarith
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos hξ0,
      inv_le_iff_one_le_mul₀ (by positivity)]
    have hmul : 1 ≤ ξ ^ (2 * s) * ξ ^ (-2 * s) := by
      rw [← Real.rpow_add hξ0]; simp
    have hle : ξ ^ (2 * s) ≤ 1 + ξ ^ (2 * s) := by linarith
    calc 1 ≤ ξ ^ (2 * s) * ξ ^ (-2 * s) := hmul
      _ ≤ (1 + ξ ^ (2 * s)) * ξ ^ (-2 * s) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hξ0.le _)
      _ = ξ ^ (-2 * s) * (1 + ξ ^ (2 * s)) := mul_comm _ _
  have h3 : IntegrableOn (fun ξ : ℝ => (1 + |ξ| ^ (2 * s))⁻¹) (Set.Iio (-1)) volume := by
    have himg : Set.Iio (-1 : ℝ) = Neg.neg ⁻¹' Set.Ioi 1 := by ext x; simp
    have heq : IntegrableOn (fun ξ : ℝ => (1 + |ξ| ^ (2 * s))⁻¹) (Set.Ioi 1) volume ↔
        IntegrableOn (fun ξ : ℝ => (1 + |(-ξ)| ^ (2 * s))⁻¹) (Set.Iio (-1)) volume := by
      rw [himg, ← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (measurableEmbedding_neg)]
      rfl
    simpa [abs_neg] using heq.mp h2
  have hunion : (Set.univ : Set ℝ) = Set.Icc (-1) 1 ∪ (Set.Ioi 1 ∪ Set.Iio (-1)) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Iio, true_iff]
    by_cases hx1 : x ≤ 1
    · by_cases hx2 : -1 ≤ x
      · exact Or.inl ⟨hx2, hx1⟩
      · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  rw [← integrableOn_univ, hunion]
  exact h1.union (h2.union h3)

private lemma integral_inv_one_add_rpow_pos {s : ℝ} (hs : 1 / 2 < s) :
    0 < ∫ ξ : ℝ, (1 + |ξ| ^ (2 * s))⁻¹ := by
  have hint := integrable_inv_one_add_rpow hs
  have hs0 : 0 ≤ 2 * s := by linarith
  have hle : ∫ ξ in Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤
      ∫ ξ in Set.Icc (0 : ℝ) 1, (1 + |ξ| ^ (2 * s))⁻¹ := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc
      fun ξ hξ => ?_
    have h1 : |ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1], hξ.2⟩
    have h2 : |ξ| ^ (2 * s) ≤ 1 := Real.rpow_le_one (abs_nonneg ξ) h1 hs0
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have hpos : (0 : ℝ) < ∫ ξ in Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  have hsub : ∫ ξ in Set.Icc (0 : ℝ) 1, (1 + |ξ| ^ (2 * s))⁻¹ ≤
      ∫ ξ : ℝ, (1 + |ξ| ^ (2 * s))⁻¹ :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ => by positivity)
  linarith

private lemma cauchy_schwarz_real {p q : ℝ → ℝ} (hp : MemLp p 2 volume) (hq : MemLp q 2 volume) :
    (∫ x, p x * q x) ^ 2 ≤ (∫ x, p x ^ 2) * (∫ x, q x ^ 2) := by
  have hp2 : Integrable (fun x => p x ^ 2) := by simpa using hp.integrable_sq
  have hq2 : Integrable (fun x => q x ^ 2) := by simpa using hq.integrable_sq
  have hpq : Integrable (fun x => p x * q x) := by
    simpa [Pi.mul_def] using hp.integrable_mul hq
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x, p x ^ 2) * t ^ 2 + 2 * (∫ x, p x * q x) * t + ∫ x, q x ^ 2 := by
    intro t
    have hnonneg : 0 ≤ ∫ x, (t * p x + q x) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * p x + q x) ^ 2) =
        fun x => (t ^ 2 * (p x ^ 2) + 2 * t * (p x * q x)) + q x ^ 2 := by
      ext x; ring
    rw [hexp,
      integral_add (f := fun x => t ^ 2 * p x ^ 2 + 2 * t * (p x * q x)) (g := fun x => q x ^ 2)
        ((hp2.const_mul _).add (hpq.const_mul _)) hq2,
      integral_add (f := fun x => t ^ 2 * p x ^ 2) (g := fun x => 2 * t * (p x * q x))
        (hp2.const_mul _) (hpq.const_mul _),
      integral_const_mul, integral_const_mul] at hnonneg
    linarith
  have hp_nonneg : 0 ≤ ∫ x, p x ^ 2 := integral_nonneg fun x => sq_nonneg _
  rcases eq_or_lt_of_le hp_nonneg with hp0 | hp_pos
  · rw [← hp0, zero_mul]
    have hq_nonneg : 0 ≤ ∫ x, q x ^ 2 := integral_nonneg fun x => sq_nonneg _
    by_contra! hlt
    have hne : ∫ x, p x * q x ≠ 0 := by
      intro h0; rw [h0] at hlt; norm_num at hlt
    specialize hquad (-((∫ x, q x ^ 2) + 1) / (2 * ∫ x, p x * q x))
    rw [← hp0, zero_mul, zero_add] at hquad
    have heq : 2 * (∫ x, p x * q x) * (-((∫ x, q x ^ 2) + 1) / (2 * ∫ x, p x * q x)) =
        -((∫ x, q x ^ 2) + 1) := by field_simp
    rw [heq] at hquad
    linarith
  · have h := hquad (-(∫ x, p x * q x) / (∫ x, p x ^ 2))
    have hsimp : (∫ x, p x ^ 2) * (-(∫ x, p x * q x) / (∫ x, p x ^ 2)) ^ 2 +
        2 * (∫ x, p x * q x) * (-(∫ x, p x * q x) / (∫ x, p x ^ 2)) + ∫ x, q x ^ 2 =
        ((∫ x, p x ^ 2) * (∫ x, q x ^ 2) - (∫ x, p x * q x) ^ 2) / (∫ x, p x ^ 2) := by
      field_simp; ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private lemma plancherel_sq {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hFf2 : MemLp (𝓕 f) 2) :
    ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  let Ff_lp : Lp ℂ 2 (volume : Measure ℝ) := hFf2.toLp (𝓕 f)
  let f_lp : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  have hker : (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2) (𝓕 f_lp - Ff_lp) = 0 := by
    ext g
    simp only [map_sub, Lp.toTemperedDistributionCLM_apply, sub_apply, zero_apply, sub_eq_zero]
    rw [← Lp.fourier_toTemperedDistribution_eq f_lp]
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    have hlhs : ∫ x : ℝ, (𝓕 g x) • f_lp x = ∫ x : ℝ, (𝓕 g x) • f x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hx]
    have hrhs : ∫ ξ : ℝ, (g ξ) • Ff_lp ξ = ∫ ξ : ℝ, (g ξ) • 𝓕 f ξ := by
      refine integral_congr_ae ?_
      filter_upwards [hFf2.coeFn_toLp] with ξ hξ
      rw [hξ]
    rw [hlhs, hrhs]
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ))
      Real.continuous_fourierChar (by fun_prop) (g.integrable (μ := volume)) hf1
    have hlhs_eq : ∫ (x : ℝ), (𝓕 g) x • f x =
        ∫ (x : ℝ), VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) (⇑g) x • f x := rfl
    have hrhs_eq : ∫ (ξ : ℝ), g ξ • 𝓕 f ξ =
        ∫ (ξ : ℝ), g ξ • VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ).flip f ξ := by
      congr 1; ext ξ; congr 1
      rw [Real.fourier_eq]
      change ∫ (v : ℝ), 𝐞 (-⟪v, ξ⟫) • f v = ∫ (v : ℝ), 𝐞 (-⟪ξ, v⟫) • f v
      congr 1; ext v; rw [real_inner_comm]
    rw [hlhs_eq, hrhs_eq]
    exact hflip
  have heq : 𝓕 f_lp = Ff_lp := by
    rw [← sub_eq_zero]
    have hmem : 𝓕 f_lp - Ff_lp ∈
        LinearMap.ker ((Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2).toLinearMap) := by
      simpa [LinearMap.mem_ker] using hker
    rw [Lp.ker_toTemperedDistributionCLM_eq_bot] at hmem
    exact hmem
  have hnorm : ‖Ff_lp‖ ^ 2 = ‖f_lp‖ ^ 2 := by
    rw [← heq, Lp.norm_fourier_eq]
  have hnorm_eq : ∀ {u : ℝ → ℂ} (hu : MemLp u 2),
      ‖hu.toLp u‖ ^ 2 = ∫ x : ℝ, ‖u x‖ ^ 2 := by
    intro u hu
    have h1 : ((‖hu.toLp u‖ ^ 2 : ℝ) : ℂ) = inner ℂ (hu.toLp u) (hu.toLp u) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : inner ℂ (hu.toLp u) (hu.toLp u) =
        ∫ x : ℝ, inner ℂ (hu.toLp u x) (hu.toLp u x) :=
      L2.inner_def (hu.toLp u) (hu.toLp u)
    have h3 : ∫ x : ℝ, inner ℂ (hu.toLp u x) (hu.toLp u x) =
        ∫ x : ℝ, ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K]
      norm_cast
    exact Complex.ofReal_injective (h1.trans (h2.trans (h3.trans integral_ofReal)))
  rw [← hnorm_eq hFf2, ← hnorm_eq hf2, hnorm]

private lemma part1_ineq {s : ℝ} (hs : 1 / 2 < s) (u : ℝ → ℂ) (hu_cont : Continuous u)
    (hu_supp : ∀ x, x ∉ Set.Ioo (1 : ℝ) 2 → u x = 0)
    (hu_sob : Integrable (fun ξ : ℝ => |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2)) :
    ∀ x : ℝ, ‖u x‖ ≤ C_sobolev s * Real.sqrt (∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) := by
  have hs0 : 0 ≤ 2 * s := by linarith
  have hu_csupp : HasCompactSupport u := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
      fun x hx => ?_
    by_contra hnot
    exact hx (hu_supp x fun h => hnot (Set.Ioo_subset_Icc_self h))
  have hu1 : Integrable u := hu_cont.integrable_of_hasCompactSupport hu_csupp
  have hu2 : MemLp u 2 := hu_cont.memLp_of_hasCompactSupport hu_csupp
  have hu_norm_sq_int : Integrable (fun x : ℝ => ‖u x‖ ^ 2) := by
    simpa using hu2.norm.integrable_sq
  have hFu_cont : Continuous (𝓕 u) := by
    change Continuous (VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) u)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hu1
  have hFu_bound : ∀ ξ : ℝ, ‖𝓕 u ξ‖ ≤ ∫ x : ℝ, ‖u x‖ := by
    intro ξ
    rw [Real.fourier_eq]
    calc ‖∫ v : ℝ, 𝐞 (-⟪v, ξ⟫) • u v‖
        ≤ ∫ v : ℝ, ‖𝐞 (-⟪v, ξ⟫) • u v‖ := norm_integral_le_integral_norm _
      _ = ∫ v : ℝ, ‖u v‖ := by
        congr 1; ext v
        rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  have hFu2_int : Integrable (fun ξ : ℝ => ‖𝓕 u ξ‖ ^ 2) := by
    have h1 : IntegrableOn (fun ξ : ℝ => ‖𝓕 u ξ‖ ^ 2) (Set.Icc (-1) 1) volume :=
      (hFu_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have h2 : IntegrableOn (fun ξ : ℝ => ‖𝓕 u ξ‖ ^ 2) (Set.Icc (-1) 1)ᶜ volume := by
      refine hu_sob.integrableOn.mono' (hFu_cont.norm.pow 2).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with ξ hξ
      have hξ1 : 1 ≤ |ξ| := by
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hξ
        rcases hξ with h | h
        · linarith [neg_le_abs ξ]
        · linarith [le_abs_self ξ]
      have hrpow : 1 ≤ |ξ| ^ (2 * s) := Real.one_le_rpow hξ1 hs0
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_mul_of_one_le_left (sq_nonneg _) hrpow
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
    exact h1.union h2
  have hFu2 : MemLp (𝓕 u) 2 :=
    (memLp_two_iff_integrable_sq_norm hFu_cont.aestronglyMeasurable).mpr hFu2_int
  have hplanch := plancherel_sq hu1 hu2 hFu2
  have hL1_sq : (∫ x : ℝ, ‖u x‖) ^ 2 ≤ ∫ x : ℝ, ‖u x‖ ^ 2 := by
    let p : ℝ → ℝ := (Set.Icc (1 : ℝ) 2).indicator (fun _ => 1)
    let q : ℝ → ℝ := fun x => ‖u x‖
    have hp2 : MemLp p 2 := by
      refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
      · exact (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
      · have heq : (fun x : ℝ => ‖p x‖ ^ 2) = (Set.Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) := by
          ext x; by_cases hx : x ∈ Set.Icc (1 : ℝ) 2 <;> simp [p, hx]
        rw [heq, integrable_indicator_iff measurableSet_Icc]
        exact continuousOn_const.integrableOn_compact isCompact_Icc
    have hq2 : MemLp q 2 := hu2.norm
    have hcs := cauchy_schwarz_real hp2 hq2
    have hpq : ∫ x : ℝ, p x * q x = ∫ x : ℝ, ‖u x‖ := by
      congr 1; ext x
      by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
      · simp [p, q, hx]
      · have hx' : x ∉ Set.Ioo (1 : ℝ) 2 := fun h => hx (Set.Ioo_subset_Icc_self h)
        simp [p, q, hx, hu_supp x hx']
    have hpp : ∫ x : ℝ, p x ^ 2 = 1 := by
      have : (fun x => p x ^ 2) = (Set.Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ Set.Icc (1 : ℝ) 2 <;> simp [p, hx]
      rw [this, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      norm_num
    rw [hpq, hpp, one_mul] at hcs
    exact hcs
  have hL2_bound : ∫ ξ : ℝ, ‖𝓕 u ξ‖ ^ 2 ≤
      2 * (4 : ℝ) ^ (2 * s) * ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 := by
    let S := Set.Icc (-1 / 4 : ℝ) (1 / 4)
    have hS_meas : MeasurableSet S := measurableSet_Icc
    have hsplit := integral_add_compl hS_meas hFu2_int
    have hlow : ∫ ξ in S, ‖𝓕 u ξ‖ ^ 2 ≤ (1 / 2 : ℝ) * ∫ ξ : ℝ, ‖𝓕 u ξ‖ ^ 2 := by
      have hconst : ∫ ξ in S, ‖𝓕 u ξ‖ ^ 2 ≤ ∫ _ in S, ∫ x : ℝ, ‖u x‖ ^ 2 := by
        refine setIntegral_mono_on (hFu2_int.integrableOn)
          (integrableOn_const (by simp [S])) hS_meas fun ξ _ => ?_
        calc ‖𝓕 u ξ‖ ^ 2
            ≤ (∫ x : ℝ, ‖u x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hFu_bound ξ) 2
          _ ≤ ∫ x : ℝ, ‖u x‖ ^ 2 := hL1_sq
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
        at hconst
      rw [hplanch]
      linarith
    have hhigh : ∫ ξ in Sᶜ, ‖𝓕 u ξ‖ ^ 2 ≤
        (4 : ℝ) ^ (2 * s) * ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 := by
      have h1 : ∫ ξ in Sᶜ, ‖𝓕 u ξ‖ ^ 2 ≤
          ∫ ξ in Sᶜ, (4 : ℝ) ^ (2 * s) * (|ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) := by
        refine setIntegral_mono_on hFu2_int.integrableOn
          ((hu_sob.const_mul _).integrableOn) hS_meas.compl fun ξ hξ => ?_
        have hξ4 : 1 ≤ 4 * |ξ| := by
          rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hξ
          rcases hξ with h | h
          · linarith [neg_le_abs ξ]
          · linarith [le_abs_self ξ]
        have hrpow : 1 ≤ (4 : ℝ) ^ (2 * s) * |ξ| ^ (2 * s) := by
          rw [← Real.mul_rpow (by norm_num) (abs_nonneg ξ)]
          exact Real.one_le_rpow hξ4 hs0
        calc ‖𝓕 u ξ‖ ^ 2
            ≤ ((4 : ℝ) ^ (2 * s) * |ξ| ^ (2 * s)) * ‖𝓕 u ξ‖ ^ 2 :=
              le_mul_of_one_le_left (sq_nonneg _) hrpow
          _ = (4 : ℝ) ^ (2 * s) * (|ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) := by ring
      have h2 : ∫ ξ in Sᶜ, (4 : ℝ) ^ (2 * s) * (|ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) =
          (4 : ℝ) ^ (2 * s) * ∫ ξ in Sᶜ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 :=
        integral_const_mul _ _
      have h3 : ∫ ξ in Sᶜ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 ≤
          ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 :=
        setIntegral_le_integral hu_sob (Filter.Eventually.of_forall fun _ => by positivity)
      calc ∫ ξ in Sᶜ, ‖𝓕 u ξ‖ ^ 2
          ≤ (4 : ℝ) ^ (2 * s) * ∫ ξ in Sᶜ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 := h1.trans_eq h2
        _ ≤ (4 : ℝ) ^ (2 * s) * ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  let w : ℝ → ℝ := fun ξ => 1 + |ξ| ^ (2 * s)
  let p : ℝ → ℝ := fun ξ => (w ξ) ^ (-1 / 2 : ℝ)
  let q : ℝ → ℝ := fun ξ => (w ξ) ^ (1 / 2 : ℝ) * ‖𝓕 u ξ‖
  have hp_sq_eq : (fun ξ : ℝ => p ξ ^ 2) = fun ξ : ℝ => (1 + |ξ| ^ (2 * s))⁻¹ := by
    ext ξ
    have hw : 0 < w ξ := by dsimp [w]; positivity
    dsimp only [p, w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]
    norm_num [Real.rpow_neg_one, w]
  have hp2_int : Integrable (fun ξ : ℝ => p ξ ^ 2) := by
    rw [hp_sq_eq]
    exact integrable_inv_one_add_rpow hs
  have hcont_w (a : ℝ) : Continuous (fun ξ : ℝ => (w ξ) ^ a) :=
    Continuous.rpow_const (continuous_const.add (continuous_abs.rpow_const fun _ => Or.inr hs0))
      fun ξ => Or.inl (by dsimp [w]; positivity)
  have hp_meas : AEStronglyMeasurable p volume := (hcont_w (-1 / 2)).aestronglyMeasurable

  have hp_lp : MemLp p 2 :=
    (memLp_two_iff_integrable_sq_norm hp_meas).mpr (by simpa using hp2_int)
  have hq_sq_fun : (fun ξ : ℝ => q ξ ^ 2) =
      fun ξ : ℝ => ‖𝓕 u ξ‖ ^ 2 + |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 := by
    ext ξ
    have hw : 0 ≤ w ξ := by dsimp [w]; positivity
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hw]
    norm_num [w]
    ring
  have hq2_int : Integrable (fun ξ : ℝ => q ξ ^ 2) := by
    rw [hq_sq_fun]
    exact hFu2_int.add hu_sob
  have hq_meas : AEStronglyMeasurable q volume := ((hcont_w (1 / 2)).mul hFu_cont.norm).aestronglyMeasurable

  have hq_lp : MemLp q 2 :=
    (memLp_two_iff_integrable_sq_norm hq_meas).mpr (by simpa using hq2_int)
  have hpq_eq : (fun ξ : ℝ => p ξ * q ξ) = fun ξ : ℝ => ‖𝓕 u ξ‖ := by
    ext ξ
    have hw : 0 < w ξ := by dsimp [w]; positivity
    calc p ξ * q ξ = ((w ξ) ^ (-1 / 2 : ℝ) * (w ξ) ^ (1 / 2 : ℝ)) * ‖𝓕 u ξ‖ := by ring
      _ = (w ξ) ^ (0 : ℝ) * ‖𝓕 u ξ‖ := by rw [← Real.rpow_add hw]; norm_num
      _ = ‖𝓕 u ξ‖ := by simp
  have hFu1 : Integrable (𝓕 u) := by
    rw [← integrable_norm_iff hFu_cont.aestronglyMeasurable, ← hpq_eq]
    simpa [Pi.mul_def] using hp_lp.integrable_mul hq_lp
  have hcs := cauchy_schwarz_real hp_lp hq_lp
  rw [hpq_eq] at hcs
  have hq_sq_eq : ∫ ξ : ℝ, q ξ ^ 2 =
      (∫ ξ : ℝ, ‖𝓕 u ξ‖ ^ 2) + ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 := by
    rw [hq_sq_fun, integral_add hFu2_int hu_sob]
  rw [hp_sq_eq, hq_sq_eq] at hcs
  have hq_bound : (∫ ξ : ℝ, ‖𝓕 u ξ‖ ^ 2) + ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 ≤
      (1 + 2 * (4 : ℝ) ^ (2 * s)) * ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 := by
    calc (∫ ξ : ℝ, ‖𝓕 u ξ‖ ^ 2) + ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2
        ≤ (2 * (4 : ℝ) ^ (2 * s) * ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) +
            ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 := add_le_add_left hL2_bound _
      _ = (1 + 2 * (4 : ℝ) ^ (2 * s)) * ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 := by ring
  have hinv_pos := integral_inv_one_add_rpow_pos hs
  have hsob_nonneg : 0 ≤ ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 :=
    integral_nonneg fun _ => by positivity
  have hcs2 : (∫ ξ : ℝ, ‖𝓕 u ξ‖) ^ 2 ≤
      ((1 + 2 * (4 : ℝ) ^ (2 * s)) * ∫ ξ : ℝ, (1 + |ξ| ^ (2 * s))⁻¹) *
        ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 := by
    calc (∫ ξ : ℝ, ‖𝓕 u ξ‖) ^ 2
        ≤ (∫ ξ : ℝ, (1 + |ξ| ^ (2 * s))⁻¹) *
            ((∫ ξ : ℝ, ‖𝓕 u ξ‖ ^ 2) + ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) := hcs
      _ ≤ (∫ ξ : ℝ, (1 + |ξ| ^ (2 * s))⁻¹) *
            ((1 + 2 * (4 : ℝ) ^ (2 * s)) * ∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hq_bound hinv_pos.le
      _ = _ := by ring
  have hL1_Fu : ∫ ξ : ℝ, ‖𝓕 u ξ‖ ≤
      C_sobolev s * Real.sqrt (∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) := by
    rw [C_sobolev, ← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hcs2
  intro x
  have hinv_eq : 𝓕⁻ (𝓕 u) x = u x := congrFun (hu_cont.fourierInv_fourier_eq hu1 hFu1) x
  calc ‖u x‖ = ‖𝓕⁻ (𝓕 u) x‖ := by rw [hinv_eq]
    _ = ‖∫ ξ : ℝ, 𝐞 ⟪ξ, x⟫ • 𝓕 u ξ‖ := by rw [Real.fourierInv_eq]
    _ ≤ ∫ ξ : ℝ, ‖𝐞 ⟪ξ, x⟫ • 𝓕 u ξ‖ := norm_integral_le_integral_norm _
    _ = ∫ ξ : ℝ, ‖𝓕 u ξ‖ := by
      congr 1; ext ξ
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    _ ≤ C_sobolev s * Real.sqrt (∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) := hL1_Fu

/-! ### Part 2: Counterexample at `s = 1 / 2` -/

private noncomputable def bumpR (t : ℝ) : ℝ :=
  if |t| ≤ 1 / 4 then (1 - 16 * t ^ 2) ^ 3 else 0

private noncomputable def bump1R (t : ℝ) : ℝ :=
  if |t| ≤ 1 / 4 then -96 * t * (1 - 16 * t ^ 2) ^ 2 else 0

private noncomputable def bump2R (t : ℝ) : ℝ :=
  if |t| ≤ 1 / 4 then -96 * (1 - 16 * t ^ 2) * (1 - 80 * t ^ 2) else 0

private noncomputable def bump (t : ℝ) : ℂ := (bumpR t : ℂ)
private noncomputable def bump1 (t : ℝ) : ℂ := (bump1R t : ℂ)
private noncomputable def bump2 (t : ℝ) : ℂ := (bump2R t : ℂ)

private lemma quad_factor_bound {t t₀ : ℝ} (ht₀ : |t₀| = 1 / 4) (ht : |t - t₀| ≤ 1 / 2) :
    |1 - 16 * t ^ 2| ≤ 16 * |t - t₀| := by
  have hfac : 1 - 16 * t ^ 2 = 16 * (1 / 4 - t) * (1 / 4 + t) := by ring
  rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num)]
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4) |>.mp ht₀ with rfl | rfl
  · have h1 : |1 / 4 - t| = |t - 1 / 4| := abs_sub_comm _ _
    have h2 : |1 / 4 + t| ≤ 1 := by
      have : 1 / 4 + t = 1 / 2 + (t - 1 / 4) := by ring
      rw [this]
      calc |1 / 2 + (t - 1 / 4)| ≤ |1 / 2| + |t - 1 / 4| := abs_add_le _ _
        _ ≤ 1 / 2 + 1 / 2 := by norm_num; linarith [ht]
        _ = 1 := by norm_num
    calc 16 * |1 / 4 - t| * |1 / 4 + t| = 16 * |t - 1 / 4| * |1 / 4 + t| := by rw [h1]
      _ ≤ 16 * |t - 1 / 4| * 1 := by gcongr
      _ = 16 * |t - 1 / 4| := by ring
  · have h2 : |1 / 4 + t| = |t - -(1 / 4)| := by congr 1; ring
    have h1 : |1 / 4 - t| ≤ 1 := by
      have : 1 / 4 - t = 1 / 2 - (t - -(1 / 4)) := by ring
      rw [this]
      calc |1 / 2 - (t - -(1 / 4))| ≤ |1 / 2| + |t - -(1 / 4)| := abs_sub _ _
        _ ≤ 1 / 2 + 1 / 2 := by
          have : |t + 1 / 4| = |t - -(1 / 4)| := by congr 1; ring
          norm_num; linarith [ht]
        _ = 1 := by norm_num
    calc 16 * |1 / 4 - t| * |1 / 4 + t| ≤ 16 * 1 * |t - -(1 / 4)| := by
          rw [h2]; gcongr
      _ = 16 * |t - -(1 / 4)| := by ring

private lemma hasDerivAt_sq (t₀ : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t₀) t₀ :=
  (((hasDerivAt_id t₀).mul (hasDerivAt_id t₀)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by simp [Pi.mul_apply, sq])).congr_deriv
    (by simp only [id_eq]; ring)

private lemma hasDerivAt_bumpR (t₀ : ℝ) : HasDerivAt bumpR (bump1R t₀) t₀ := by
  rcases lt_trichotomy |t₀| (1 / 4) with hlt | heq | hgt
  · have hev : bumpR =ᶠ[𝓝 t₀] fun t => (1 - 16 * t ^ 2) ^ 3 := by
      have hopen : IsOpen {t : ℝ | |t| < 1 / 4} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with t ht
      rw [bumpR, if_pos ht.le]
    have hpoly : HasDerivAt (fun t : ℝ => (1 - 16 * t ^ 2) ^ 3)
        (-96 * t₀ * (1 - 16 * t₀ ^ 2) ^ 2) t₀ := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - 16 * t ^ 2) (-32 * t₀) t₀ :=
        (((hasDerivAt_sq t₀).const_mul 16).const_sub 1).congr_deriv (by ring)
      exact ((h1.mul (h1.mul h1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp only [Pi.mul_apply]; ring)).congr_deriv
        (by simp only [Pi.mul_apply]; ring)
    rw [bump1R, if_pos hlt.le]
    exact hpoly.congr_of_eventuallyEq hev
  · have hb0 : bumpR t₀ = 0 := by
      rw [bumpR, if_pos heq.le]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4) |>.mp heq with h | h <;> rw [h] <;> norm_num
    have hb1 : bump1R t₀ = 0 := by
      rw [bump1R, if_pos heq.le]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4) |>.mp heq with h | h <;> rw [h] <;> norm_num
    rw [hb1, hasDerivAt_iff_tendsto]
    refine squeeze_zero' (g := fun t => 4096 * |t - t₀| ^ 2)
      (Filter.Eventually.of_forall fun _ => by positivity) ?_ ?_
    · have hopen : IsOpen {t : ℝ | |t - t₀| < 1 / 2} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds (by norm_num : |t₀ - t₀| < 1 / 2)] with t ht
      rw [hb0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      have hq : |1 - 16 * t ^ 2| ≤ 16 * |t - t₀| := quad_factor_bound heq ht.le
      have hbr : |bumpR t| ≤ 4096 * |t - t₀| ^ 3 := by
        by_cases hcase : |t| ≤ 1 / 4
        · simp only [bumpR, if_pos hcase, abs_pow]
          calc |1 - 16 * t ^ 2| ^ 3 ≤ (16 * |t - t₀|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hq 3
            _ = 4096 * |t - t₀| ^ 3 := by ring
        · simp only [bumpR, if_neg hcase, abs_zero]
          positivity
      by_cases htt : t = t₀
      · subst htt; simp
      · have hpos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr htt)
        calc |t - t₀|⁻¹ * |bumpR t| ≤ |t - t₀|⁻¹ * (4096 * |t - t₀| ^ 3) := by gcongr
          _ = 4096 * |t - t₀| ^ 2 := by field_simp
    · exact Continuous.tendsto' (by fun_prop) t₀ 0 (by simp)
  · have hev : bumpR =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {t : ℝ | 1 / 4 < |t|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with t ht
      rw [bumpR, if_neg (not_le.mpr ht)]
    rw [bump1R, if_neg (not_le.mpr hgt)]
    exact (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_bump1R (t₀ : ℝ) : HasDerivAt bump1R (bump2R t₀) t₀ := by
  rcases lt_trichotomy |t₀| (1 / 4) with hlt | heq | hgt
  · have hev : bump1R =ᶠ[𝓝 t₀] fun t => -96 * t * (1 - 16 * t ^ 2) ^ 2 := by
      have hopen : IsOpen {t : ℝ | |t| < 1 / 4} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with t ht
      rw [bump1R, if_pos ht.le]
    have hpoly : HasDerivAt (fun t : ℝ => -96 * t * (1 - 16 * t ^ 2) ^ 2)
        (-96 * (1 - 16 * t₀ ^ 2) * (1 - 80 * t₀ ^ 2)) t₀ := by
      have hlin : HasDerivAt (fun t : ℝ => -96 * t) (-96) t₀ :=
        ((hasDerivAt_id t₀).const_mul (-96)).congr_deriv (by ring)
      have hq : HasDerivAt (fun t : ℝ => 1 - 16 * t ^ 2) (-32 * t₀) t₀ :=
        (((hasDerivAt_sq t₀).const_mul 16).const_sub 1).congr_deriv (by ring)
      exact ((hlin.mul (hq.mul hq)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp only [Pi.mul_apply]; ring)).congr_deriv
        (by simp only [Pi.mul_apply]; ring)
    rw [bump2R, if_pos hlt.le]
    exact hpoly.congr_of_eventuallyEq hev
  · have hb1 : bump1R t₀ = 0 := by
      rw [bump1R, if_pos heq.le]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4) |>.mp heq with h | h <;> rw [h] <;> norm_num
    have hb2 : bump2R t₀ = 0 := by
      rw [bump2R, if_pos heq.le]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4) |>.mp heq with h | h <;> rw [h] <;> norm_num
    rw [hb2, hasDerivAt_iff_tendsto]
    refine squeeze_zero' (g := fun t => 24576 * |t - t₀|)
      (Filter.Eventually.of_forall fun _ => by positivity) ?_ ?_
    · have hopen : IsOpen {t : ℝ | |t - t₀| < 1 / 2} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds (by norm_num : |t₀ - t₀| < 1 / 2)] with t ht
      rw [hb1, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      have hq : |1 - 16 * t ^ 2| ≤ 16 * |t - t₀| := quad_factor_bound heq ht.le
      have ht_le : |t| ≤ 1 := by
        calc |t| = |t₀ + (t - t₀)| := by ring_nf
          _ ≤ |t₀| + |t - t₀| := abs_add_le _ _
          _ ≤ 1 / 4 + 1 / 2 := by rw [heq]; linarith [ht.le]
          _ ≤ 1 := by norm_num
      have hb1_le : |bump1R t| ≤ 24576 * |t - t₀| ^ 2 := by
        by_cases hcase : |t| ≤ 1 / 4
        · simp only [bump1R, if_pos hcase, abs_mul, abs_pow]
          have h96 : |-96 * t| ≤ 96 := by
            rw [abs_mul, abs_of_neg (by norm_num)]
            linarith
          rw [← abs_mul]
          calc |-96 * t| * |1 - 16 * t ^ 2| ^ 2 ≤ 96 * (16 * |t - t₀|) ^ 2 := by
                gcongr
            _ = 24576 * |t - t₀| ^ 2 := by ring
        · simp only [bump1R, if_neg hcase, abs_zero]
          positivity
      by_cases htt : t = t₀
      · subst htt; simp
      · have hpos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr htt)
        calc |t - t₀|⁻¹ * |bump1R t| ≤ |t - t₀|⁻¹ * (24576 * |t - t₀| ^ 2) := by gcongr
          _ = 24576 * |t - t₀| := by field_simp
    · exact Continuous.tendsto' (by fun_prop) t₀ 0 (by simp)
  · have hev : bump1R =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {t : ℝ | 1 / 4 < |t|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with t ht
      rw [bump1R, if_neg (not_le.mpr ht)]
    rw [bump2R, if_neg (not_le.mpr hgt)]
    exact (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_bump (t : ℝ) : HasDerivAt bump (bump1 t) t :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_bumpR t)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)

private lemma hasDerivAt_bump1 (t : ℝ) : HasDerivAt bump1 (bump2 t) t :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_bump1R t)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)

private lemma bump_cont : Continuous bump :=
  Differentiable.continuous fun t => (hasDerivAt_bump t).differentiableAt

private lemma bump1_cont : Continuous bump1 :=
  Differentiable.continuous fun t => (hasDerivAt_bump1 t).differentiableAt

private lemma bump_supp (t : ℝ) (ht : 1 / 4 < |t|) : bump t = 0 := by
  rw [bump, bumpR, if_neg (not_le.mpr ht), Complex.ofReal_zero]

private lemma bump1_supp (t : ℝ) (ht : 1 / 4 < |t|) : bump1 t = 0 := by
  rw [bump1, bump1R, if_neg (not_le.mpr ht), Complex.ofReal_zero]

private lemma bump2_supp (t : ℝ) (ht : 1 / 4 < |t|) : bump2 t = 0 := by
  rw [bump2, bump2R, if_neg (not_le.mpr ht), Complex.ofReal_zero]

private lemma bump_int : Integrable bump := by
  refine bump_cont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 / 4 : ℝ)) (b := 1 / 4))
    fun t ht => ?_
  by_contra hnot
  exact ht (bump_supp t (by rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot; rcases hnot with h | h <;> [linarith [neg_le_abs t]; linarith [le_abs_self t]]))

private lemma bump1_int : Integrable bump1 := by
  refine bump1_cont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 / 4 : ℝ)) (b := 1 / 4))
    fun t ht => ?_
  by_contra hnot
  exact ht (bump1_supp t (by rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot; rcases hnot with h | h <;> [linarith [neg_le_abs t]; linarith [le_abs_self t]]))

private lemma bump2_int : Integrable bump2 := by
  have hmeas : Measurable bump2 := by
    refine Complex.continuous_ofReal.measurable.comp ?_
    exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (by fun_prop) measurable_const
  have hdom : Integrable ((Set.Icc (-(1 / 4) : ℝ) (1 / 4)).indicator (fun _ => (8000 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact continuousOn_const.integrableOn_compact isCompact_Icc
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  by_cases hcase : |t| ≤ 1 / 4
  · have ht_mem : t ∈ Set.Icc (-(1 / 4) : ℝ) (1 / 4) := Set.mem_Icc.mpr (abs_le.mp hcase)
    rw [Set.indicator_of_mem ht_mem, bump2, Complex.norm_real, Real.norm_eq_abs, bump2R, if_pos hcase]
    have hsq : t ^ 2 ≤ 1 / 16 := by
      have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      rw [this]
      nlinarith [abs_nonneg t]
    have ha1 : |1 - 16 * t ^ 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg t]
    have ha2 : |1 - 80 * t ^ 2| ≤ 5 := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg t]
    rw [abs_mul, abs_mul, abs_of_neg (by norm_num)]
    nlinarith [abs_nonneg (1 - 16 * t ^ 2), abs_nonneg (1 - 80 * t ^ 2)]
  · have ht_nmem : t ∉ Set.Icc (-(1 / 4) : ℝ) (1 / 4) := fun h => hcase (abs_le.mpr (Set.mem_Icc.mp h))
    rw [Set.indicator_of_notMem ht_nmem, bump2_supp t (not_le.mp hcase), norm_zero]

private lemma fourier_bump_decay :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ ξ : ℝ, (1 + |ξ| ^ 2) * ‖𝓕 bump ξ‖ ≤ C_dec := by
  have hd1 : 𝓕 (deriv bump) = fun ξ : ℝ => (2 * π * Complex.I * (ξ : ℂ)) • 𝓕 bump ξ :=
    Real.fourier_deriv bump_int (fun t => (hasDerivAt_bump t).differentiableAt)
      (by convert bump1_int using 1; ext t; exact (hasDerivAt_bump t).deriv)
  have hd2 : 𝓕 (deriv bump1) = fun ξ : ℝ => (2 * π * Complex.I * (ξ : ℂ)) • 𝓕 bump1 ξ :=
    Real.fourier_deriv bump1_int (fun t => (hasDerivAt_bump1 t).differentiableAt)
      (by convert bump2_int using 1; ext t; exact (hasDerivAt_bump1 t).deriv)
  have hb1_eq : deriv bump = bump1 := by ext t; exact (hasDerivAt_bump t).deriv
  have hb2_eq : deriv bump1 = bump2 := by ext t; exact (hasDerivAt_bump1 t).deriv
  rw [hb1_eq] at hd1
  rw [hb2_eq] at hd2
  have hb0_bound : ∀ ξ : ℝ, ‖𝓕 bump ξ‖ ≤ ∫ t : ℝ, ‖bump t‖ := by
    intro ξ; rw [Real.fourier_eq]
    calc ‖∫ v : ℝ, 𝐞 (-⟪v, ξ⟫) • bump v‖ ≤ ∫ v : ℝ, ‖𝐞 (-⟪v, ξ⟫) • bump v‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ v : ℝ, ‖bump v‖ := by
          congr 1; ext v
          rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  have hb2_bound : ∀ ξ : ℝ, ‖𝓕 bump2 ξ‖ ≤ ∫ t : ℝ, ‖bump2 t‖ := by
    intro ξ; rw [Real.fourier_eq]
    calc ‖∫ v : ℝ, 𝐞 (-⟪v, ξ⟫) • bump2 v‖ ≤ ∫ v : ℝ, ‖𝐞 (-⟪v, ξ⟫) • bump2 v‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ v : ℝ, ‖bump2 v‖ := by
          congr 1; ext v
          rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  let I0 := ∫ t : ℝ, ‖bump t‖
  let I2 := ∫ t : ℝ, ‖bump2 t‖
  refine ⟨I0 + (2 * π)⁻¹ ^ 2 * I2 + 1, by positivity, fun ξ => ?_⟩
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ => norm_nonneg _
  have hI2 : 0 ≤ I2 := integral_nonneg fun _ => norm_nonneg _
  have hxi2 : (2 * π) ^ 2 * |ξ| ^ 2 * ‖𝓕 bump ξ‖ ≤ I2 := by
    have hval := congrArg norm (congrFun hd2 ξ)
    have hval1 := congrFun hd1 ξ
    dsimp at hval hval1
    rw [hval1] at hval
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs] at hval
    calc (2 * π) ^ 2 * |ξ| ^ 2 * ‖𝓕 bump ξ‖
        = (2 * π * |ξ|) * (2 * π * |ξ| * ‖𝓕 bump ξ‖) := by ring
      _ = ‖𝓕 bump2 ξ‖ := hval.symm
      _ ≤ I2 := hb2_bound ξ
  have h2pi : 0 < 2 * π := by positivity
  have hxi2' : |ξ| ^ 2 * ‖𝓕 bump ξ‖ ≤ (2 * π)⁻¹ ^ 2 * I2 := by
    calc |ξ| ^ 2 * ‖𝓕 bump ξ‖ = (2 * π)⁻¹ ^ 2 * ((2 * π) ^ 2 * |ξ| ^ 2 * ‖𝓕 bump ξ‖) := by
          field_simp
      _ ≤ (2 * π)⁻¹ ^ 2 * I2 := by gcongr
  calc (1 + |ξ| ^ 2) * ‖𝓕 bump ξ‖ = ‖𝓕 bump ξ‖ + |ξ| ^ 2 * ‖𝓕 bump ξ‖ := by ring
    _ ≤ I0 + (2 * π)⁻¹ ^ 2 * I2 := add_le_add (hb0_bound ξ) hxi2'
    _ ≤ I0 + (2 * π)⁻¹ ^ 2 * I2 + 1 := by linarith

private lemma fourier_bump_cont : Continuous (𝓕 bump) := by
  change Continuous (VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) bump)
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) bump_int

private lemma fourier_bump_sq_int : Integrable (fun ξ : ℝ => ‖𝓕 bump ξ‖ ^ 2) := by
  obtain ⟨C, hC, hdec⟩ := fourier_bump_decay
  have hint1 : Integrable (fun ξ : ℝ => (1 + |ξ| ^ 2)⁻¹) := by
    simpa using integrable_inv_one_add_rpow (by norm_num : (1 / 2 : ℝ) < 1)
  refine (hint1.const_mul (C ^ 2)).mono' (fourier_bump_cont.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hw : 0 < 1 + |ξ| ^ 2 := by positivity
  have h1 : 1 ≤ 1 + |ξ| ^ 2 := by linarith [sq_nonneg |ξ|]
  have hbound : ‖𝓕 bump ξ‖ ≤ C * (1 + |ξ| ^ 2)⁻¹ := (le_mul_inv_iff₀ hw).mpr (by rw [mul_comm]; exact hdec ξ)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖𝓕 bump ξ‖ ^ 2 ≤ (C * (1 + |ξ| ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = C ^ 2 * ((1 + |ξ| ^ 2)⁻¹ * (1 + |ξ| ^ 2)⁻¹) := by ring
    _ ≤ C ^ 2 * (1 * (1 + |ξ| ^ 2)⁻¹) := by gcongr; exact inv_le_one_of_one_le₀ h1
    _ = C ^ 2 * (1 + |ξ| ^ 2)⁻¹ := by ring

private lemma xi_sq_fourier_bump_sq_int : Integrable (fun ξ : ℝ => |ξ| ^ 2 * ‖𝓕 bump ξ‖ ^ 2) := by
  obtain ⟨C, hC, hdec⟩ := fourier_bump_decay
  have hint1 : Integrable (fun ξ : ℝ => (1 + |ξ| ^ 2)⁻¹) := by
    simpa using integrable_inv_one_add_rpow (by norm_num : (1 / 2 : ℝ) < 1)
  refine (hint1.const_mul (C ^ 2)).mono'
    ((continuous_abs.pow 2).mul (fourier_bump_cont.norm.pow 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hw : 0 < 1 + |ξ| ^ 2 := by positivity
  have hbound : ‖𝓕 bump ξ‖ ≤ C * (1 + |ξ| ^ 2)⁻¹ := (le_mul_inv_iff₀ hw).mpr (by rw [mul_comm]; exact hdec ξ)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle1 : |ξ| ^ 2 * (1 + |ξ| ^ 2)⁻¹ ≤ 1 := by
    calc |ξ| ^ 2 * (1 + |ξ| ^ 2)⁻¹ ≤ (1 + |ξ| ^ 2) * (1 + |ξ| ^ 2)⁻¹ := by
          gcongr; linarith [sq_nonneg |ξ|]
      _ = 1 := mul_inv_cancel₀ hw.ne'
  calc |ξ| ^ 2 * ‖𝓕 bump ξ‖ ^ 2 ≤ |ξ| ^ 2 * (C * (1 + |ξ| ^ 2)⁻¹) ^ 2 := by gcongr
    _ = C ^ 2 * (|ξ| ^ 2 * (1 + |ξ| ^ 2)⁻¹) * (1 + |ξ| ^ 2)⁻¹ := by ring
    _ ≤ C ^ 2 * 1 * (1 + |ξ| ^ 2)⁻¹ := by gcongr
    _ = C ^ 2 * (1 + |ξ| ^ 2)⁻¹ := by ring

private lemma map_mul_left_volume {c : ℝ} (hc : c ≠ 0) :
    Measure.map (fun x : ℝ => c * x) (volume : Measure ℝ) = ENNReal.ofReal |c⁻¹| • volume := by
  ext s hs
  rw [Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => c * x)) hs, Measure.smul_apply,
    smul_eq_mul]
  have hpre : (fun x : ℝ => c * x) ⁻¹' s = c⁻¹ • s := by
    ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc)]
  rw [hpre, Measure.addHaar_smul (volume : Measure ℝ) c⁻¹ s, Module.finrank_self, pow_one]

private lemma integrable_comp_mul_left_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Integrable f volume) {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun x : ℝ => f (c * x)) volume := by
  have hf_map : Integrable f (Measure.map (fun x : ℝ => c * x) (volume : Measure ℝ)) := by
    rw [map_mul_left_volume hc]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure hf_map.1 (continuous_const.mul continuous_id).measurable.aemeasurable).mp hf_map

private lemma integral_comp_mul_left_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (hf : AEStronglyMeasurable f volume) {c : ℝ} (hc : c ≠ 0) :
    ∫ x : ℝ, f (c * x) = |c⁻¹| • ∫ y : ℝ, f y := by
  have hf_map : AEStronglyMeasurable f (Measure.map (fun x : ℝ => c * x) (volume : Measure ℝ)) := by
    rw [map_mul_left_volume hc]
    exact hf.smul_measure _
  calc ∫ x : ℝ, f (c * x)
      = ∫ y : ℝ, f y ∂(Measure.map (fun x : ℝ => c * x) (volume : Measure ℝ)) :=
        (integral_map (continuous_const.mul continuous_id).measurable.aemeasurable hf_map).symm
    _ = ∫ y : ℝ, f y ∂(ENNReal.ofReal |c⁻¹| • (volume : Measure ℝ)) := by
        rw [map_mul_left_volume hc]
    _ = (ENNReal.ofReal |c⁻¹|).toReal • ∫ y : ℝ, f y := integral_smul_measure _ _
    _ = |c⁻¹| • ∫ y : ℝ, f y := by rw [ENNReal.toReal_ofReal (abs_nonneg _)]

private noncomputable def bumpK (k : ℕ) (x : ℝ) : ℂ := bump ((2 : ℝ) ^ k * (x - 3 / 2))

private lemma bumpK_cont (k : ℕ) : Continuous (bumpK k) :=
  bump_cont.comp (continuous_const.mul (continuous_id.sub continuous_const))

private lemma bumpK_supp {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∉ Set.Ioo (1 : ℝ) 2) :
    bumpK k x = 0 := by
  apply bump_supp
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
  have hx' : 1 / 2 ≤ |x - 3 / 2| := by
    rcases hx with h | h
    · linarith [neg_le_abs (x - 3 / 2)]
    · linarith [le_abs_self (x - 3 / 2)]
  have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
  rw [abs_mul, abs_of_pos (by positivity)]
  nlinarith

private lemma fourier_bumpK (k : ℕ) (ξ : ℝ) :
    𝓕 (bumpK k) ξ = ((2 : ℝ) ^ (-(k : ℤ))) •
      (𝐞 (-(3 / 2 * ξ)) • 𝓕 bump ((2 : ℝ) ^ (-(k : ℤ)) * ξ)) := by
  rw [Real.fourier_eq]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun v : ℝ => 𝐞 (-⟪v, ξ⟫) • bumpK k v) (3 / 2)
  rw [← hshift]
  have hinner : ∀ a b : ℝ, ⟪a, b⟫ = a * b := fun a b => mul_comm b a
  have hsimp : (fun v : ℝ => 𝐞 (-⟪v + 3 / 2, ξ⟫) • bumpK k (v + 3 / 2)) =
      fun v : ℝ => (𝐞 (-(3 / 2 * ξ)) : ℂ) *
        ((𝐞 (-(((2 : ℝ) ^ k * v) * ((2 : ℝ) ^ (-(k : ℤ)) * ξ))) : ℂ) *
          bump ((2 : ℝ) ^ k * v)) := by
    ext v
    have hpow : (2 : ℝ) ^ k * ((2 : ℝ) ^ (-(k : ℤ))) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    have harg : -⟪v + 3 / 2, ξ⟫ = -(3 / 2 * ξ) + -(((2 : ℝ) ^ k * v) * ((2 : ℝ) ^ (-(k : ℤ)) * ξ)) := by
      rw [hinner]
      calc -((v + 3 / 2) * ξ) = -(3 / 2 * ξ) + -(v * ξ) := by ring
        _ = -(3 / 2 * ξ) + -(((2 : ℝ) ^ k * ((2 : ℝ) ^ (-(k : ℤ)))) * (v * ξ)) := by rw [hpow, one_mul]
        _ = -(3 / 2 * ξ) + -(((2 : ℝ) ^ k * v) * ((2 : ℝ) ^ (-(k : ℤ)) * ξ)) := by ring
    rw [bumpK, add_sub_cancel_right, harg, AddChar.map_add_eq_mul, Circle.smul_def,
      Circle.coe_mul, smul_eq_mul, mul_assoc]
  rw [hsimp, integral_const_mul, Circle.smul_def, smul_eq_mul]
  have hsmul_comm : ∀ (r : ℝ) (a b : ℂ), r • (a * b) = a * (r • b) := fun r a b => by
    simp [Algebra.smul_def]; ring
  rw [hsmul_comm]
  congr 1
  have hcont : Continuous (fun w : ℝ => (𝐞 (-(w * ((2 : ℝ) ^ (-(k : ℤ)) * ξ))) : ℂ) * bump w) :=
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_neg.comp (continuous_id.mul continuous_const)))).mul bump_cont
  have hscale := integral_comp_mul_left_real
    (fun w : ℝ => (𝐞 (-(w * ((2 : ℝ) ^ (-(k : ℤ)) * ξ))) : ℂ) * bump w)
    hcont.aestronglyMeasurable (by positivity : (2 : ℝ) ^ k ≠ 0)
  have hpow_inv : |(2 ^ k : ℝ)⁻¹| = (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [abs_of_pos (by positivity), ← zpow_natCast, ← zpow_neg]
  rw [hscale, hpow_inv, Real.fourier_eq]
  congr 1; congr 1; ext w
  rw [Circle.smul_def, smul_eq_mul, hinner]

private lemma fourier_bumpK_cont (k : ℕ) : Continuous (𝓕 (bumpK k)) := by
  have heq : 𝓕 (bumpK k) = fun ξ : ℝ => ((2 : ℝ) ^ (-(k : ℤ))) •
      ((𝐞 (-(3 / 2 * ξ)) : ℂ) * 𝓕 bump ((2 : ℝ) ^ (-(k : ℤ)) * ξ)) := by
    ext ξ
    rw [fourier_bumpK, Circle.smul_def, smul_eq_mul]
  rw [heq]
  have h1 : Continuous (fun ξ : ℝ => -(3 / 2 * ξ)) := by fun_prop
  have h2 : Continuous (fun ξ : ℝ => (2 : ℝ) ^ (-(k : ℤ)) * ξ) := by fun_prop
  exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp h1)).mul
    (fourier_bump_cont.comp h2)).const_smul ((2 : ℝ) ^ (-(k : ℤ)))

private lemma norm_fourier_bumpK (k : ℕ) (ξ : ℝ) :
    ‖𝓕 (bumpK k) ξ‖ = (2 : ℝ) ^ (-(k : ℤ)) * ‖𝓕 bump ((2 : ℝ) ^ (-(k : ℤ)) * ξ)‖ := by
  rw [fourier_bumpK, norm_smul, Real.norm_of_nonneg (by positivity),
    Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]

private lemma sq_fourier_bumpK_eq (k : ℕ) : (fun ξ : ℝ => ‖𝓕 (bumpK k) ξ‖ ^ 2) =
    fun ξ : ℝ => (2 : ℝ) ^ (-2 * (k : ℤ)) * ‖𝓕 bump ((2 : ℝ) ^ (-(k : ℤ)) * ξ)‖ ^ 2 := by
  ext ξ
  rw [norm_fourier_bumpK, mul_pow, ← zpow_natCast, ← zpow_mul]
  ring_nf

private lemma xi_sq_fourier_bumpK_eq (k : ℕ) :
    (fun ξ : ℝ => |ξ| ^ 2 * ‖𝓕 (bumpK k) ξ‖ ^ 2) =
      fun ξ : ℝ => |(2 : ℝ) ^ (-(k : ℤ)) * ξ| ^ 2 * ‖𝓕 bump ((2 : ℝ) ^ (-(k : ℤ)) * ξ)‖ ^ 2 := by
  ext ξ
  rw [norm_fourier_bumpK, mul_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ))), mul_pow]
  ring

private lemma integrable_fourier_bumpK_sq (k : ℕ) :
    Integrable (fun ξ : ℝ => ‖𝓕 (bumpK k) ξ‖ ^ 2) := by
  rw [sq_fourier_bumpK_eq]
  exact (integrable_comp_mul_left_real fourier_bump_sq_int
    (by positivity : (2 : ℝ) ^ (-(k : ℤ)) ≠ 0)).const_mul _

private lemma integrable_xi_sq_fourier_bumpK_sq (k : ℕ) :
    Integrable (fun ξ : ℝ => |ξ| ^ 2 * ‖𝓕 (bumpK k) ξ‖ ^ 2) := by
  rw [xi_sq_fourier_bumpK_eq]
  exact integrable_comp_mul_left_real xi_sq_fourier_bump_sq_int
    (by positivity : (2 : ℝ) ^ (-(k : ℤ)) ≠ 0)

private lemma integral_fourier_bumpK_sq (k : ℕ) :
    ∫ ξ : ℝ, ‖𝓕 (bumpK k) ξ‖ ^ 2 = (2 : ℝ) ^ (-(k : ℤ)) * ∫ η : ℝ, ‖𝓕 bump η‖ ^ 2 := by
  rw [sq_fourier_bumpK_eq, integral_const_mul]
  have hcomp := integral_comp_mul_left_real (fun η : ℝ => ‖𝓕 bump η‖ ^ 2)
    (fourier_bump_cont.norm.pow 2).aestronglyMeasurable
    (by positivity : (2 : ℝ) ^ (-(k : ℤ)) ≠ 0)
  rw [hcomp, abs_of_pos (by positivity), ← zpow_neg, neg_neg, smul_eq_mul, ← mul_assoc,
    ← zpow_add₀ (by norm_num)]
  ring_nf

private lemma integral_xi_sq_fourier_bumpK_sq (k : ℕ) :
    ∫ ξ : ℝ, |ξ| ^ 2 * ‖𝓕 (bumpK k) ξ‖ ^ 2 =
      (2 : ℝ) ^ (k : ℤ) * ∫ η : ℝ, |η| ^ 2 * ‖𝓕 bump η‖ ^ 2 := by
  rw [xi_sq_fourier_bumpK_eq]
  have hcomp := integral_comp_mul_left_real (fun η : ℝ => |η| ^ 2 * ‖𝓕 bump η‖ ^ 2)
    ((continuous_abs.pow 2).mul (fourier_bump_cont.norm.pow 2)).aestronglyMeasurable
    (by positivity : (2 : ℝ) ^ (-(k : ℤ)) ≠ 0)
  rw [hcomp, abs_of_pos (by positivity), ← zpow_neg, neg_neg, smul_eq_mul]

private lemma harmonic_geom_lower (m : ℕ) :
    (1 : ℝ) + (m : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (k : ℝ)⁻¹ := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow2 : (2 ^ m : ℕ) < 2 ^ (m + 1) := by
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m))
        (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (k : ℝ)⁻¹ := by
      have hcard : (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
        rw [Nat.card_Icc]
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      have hterm : ∀ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)),
          ((2 ^ (m + 1) : ℕ) : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        exact inv_anti₀ (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk.2)
      calc (1 / 2 : ℝ) = ((2 ^ m : ℕ) : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ)⁻¹ := by
            push_cast; rw [pow_succ]; field_simp
        _ = ∑ _k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), ((2 ^ (m + 1) : ℕ) : ℝ)⁻¹ := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (k : ℝ)⁻¹ := Finset.sum_le_sum hterm
    push_cast
    linarith

private lemma inv_sq_sum_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) N, (k : ℝ)⁻¹ ^ 2 ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN
    · norm_num
    · have h1N : 1 ≤ N := Nat.pos_of_ne_zero hN
      have hsplit : Finset.Icc (1 : ℕ) (N + 1) = insert (N + 1) (Finset.Icc (1 : ℕ) N) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htelescope : ∀ n : ℕ, 1 ≤ n →
          ∑ k ∈ Finset.Icc (1 : ℕ) n, (k : ℝ)⁻¹ ^ 2 ≤ 2 - (n : ℝ)⁻¹ := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m hm ihm =>
          have hsp : Finset.Icc (1 : ℕ) (m + 1) = insert (m + 1) (Finset.Icc (1 : ℕ) m) := by
            ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
          have hterm : ((m + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ (m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ := by
            push_cast
            have hdiff : (m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹ - ((m : ℝ) + 1)⁻¹ ^ 2 =
                1 / ((m : ℝ) * ((m : ℝ) + 1) ^ 2) := by field_simp; ring
            have hpos : 0 ≤ 1 / ((m : ℝ) * ((m : ℝ) + 1) ^ 2) := by positivity
            linarith
          linarith
      have hres := htelescope (N + 1) (by omega)
      rw [hsplit, Finset.sum_insert (by simp)] at hres
      have hnonneg : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith

private lemma part2_counterexample (C : ℝ) :
    ∃ u : ℝ → ℂ, Continuous u ∧ (∀ x, x ∉ Set.Ioo (1 : ℝ) 2 → u x = 0) ∧
      Integrable (fun ξ : ℝ => (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2) ∧
      ∃ x : ℝ, C * Real.sqrt (∫ ξ : ℝ, (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2) < ‖u x‖ := by
  let A0 : ℝ := ∫ η : ℝ, ‖𝓕 bump η‖ ^ 2
  let A1 : ℝ := ∫ η : ℝ, |η| ^ 2 * ‖𝓕 bump η‖ ^ 2
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    rw [inv_lt_one_iff₀]; right
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_neg_zpow : ∀ n : ℕ, Real.sqrt ((2 : ℝ) ^ (-(n : ℤ))) = r ^ n := by
    intro n
    rw [zpow_neg, zpow_natCast, Real.sqrt_inv]
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), mul_inv, ih, pow_succ]
  have hA0 : 0 ≤ A0 := integral_nonneg fun _ => sq_nonneg _
  have hA1 : 0 ≤ A1 := integral_nonneg fun _ => by positivity
  let M0 : ℝ := A0 * (2 / (1 - r)) * 2
  let M1 : ℝ := Real.sqrt (A1 * A0) * (2 / (1 - r)) * 2
  let M : ℝ := M0 + M1 + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (max C 0 * Real.sqrt M))
  let N : ℕ := 2 ^ m
  let S : Finset ℕ := Finset.Icc 1 N
  let u : ℝ → ℂ := fun x => ∑ k ∈ S, ((k : ℝ)⁻¹ : ℂ) * bumpK k x
  have hu_cont : Continuous u := continuous_finsetSum S fun k _ => continuous_const.mul (bumpK_cont k)
  have hu_supp : ∀ x, x ∉ Set.Ioo (1 : ℝ) 2 → u x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [bumpK_supp (Finset.mem_Icc.mp hk).1 hx, mul_zero]
  have hFu_eq : ∀ ξ : ℝ, 𝓕 u ξ = ∑ k ∈ S, ((k : ℝ)⁻¹ : ℂ) * 𝓕 (bumpK k) ξ := by
    intro ξ
    rw [Real.fourier_eq]
    have hterm : ∀ k ∈ S, Integrable (fun v : ℝ => 𝐞 (-⟪v, ξ⟫) • (((k : ℝ)⁻¹ : ℂ) * bumpK k v)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcont : Continuous (fun v : ℝ => 𝐞 (-⟪v, ξ⟫) • (((k : ℝ)⁻¹ : ℂ) * bumpK k v)) := by
        simp_rw [Circle.smul_def, smul_eq_mul]
        refine Continuous.mul (continuous_subtype_val.comp (Real.continuous_fourierChar.comp ?_))
          (continuous_const.mul (bumpK_cont k))
        exact continuous_neg.comp (Continuous.inner continuous_id continuous_const)
      refine hcont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
        fun x hx => ?_
      by_contra hnot
      have hxi : x ∉ Set.Ioo (1 : ℝ) 2 := fun h => hnot (Set.Ioo_subset_Icc_self h)
      exact hx (by simp [bumpK_supp hk1 hxi])
    simp only [u, Finset.smul_sum]
    rw [integral_finsetSum S hterm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.fourier_eq, ← integral_const_mul]
    congr 1; ext v
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
  have hFu_cont : Continuous (𝓕 u) := by
    have hu_csupp : HasCompactSupport u := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
        fun x hx => ?_
      by_contra hnot
      exact hx (hu_supp x fun h => hnot (Set.Ioo_subset_Icc_self h))
    change Continuous (VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) u)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
      (hu_cont.integrable_of_hasCompactSupport hu_csupp)
  have hFu_norm_le : ∀ ξ : ℝ, ‖𝓕 u ξ‖ ≤ ∑ k ∈ S, (k : ℝ)⁻¹ * ‖𝓕 (bumpK k) ξ‖ := by
    intro ξ
    rw [hFu_eq ξ]
    calc ‖∑ k ∈ S, ((k : ℝ)⁻¹ : ℂ) * 𝓕 (bumpK k) ξ‖
        ≤ ∑ k ∈ S, ‖((k : ℝ)⁻¹ : ℂ) * 𝓕 (bumpK k) ξ‖ := norm_sum_le _ _
      _ = ∑ k ∈ S, (k : ℝ)⁻¹ * ‖𝓕 (bumpK k) ξ‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
  have hsq_sum_le : ∀ (f : ℕ → ℝ),
      (∑ k ∈ S, f k) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, f k ^ 2 := by
    intro f
    calc (∑ k ∈ S, f k) ^ 2 = ∑ j ∈ S, ∑ k ∈ S, f j * f k := by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum ..
      _ ≤ ∑ j ∈ S, ∑ k ∈ S, (1 / 2 : ℝ) * (f j ^ 2 + f k ^ 2) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          linarith [sq_nonneg (f j - f k)]
      _ = (S.card : ℝ) * ∑ k ∈ S, f k ^ 2 := by
          have h1 : ∑ j ∈ S, ∑ k ∈ S, (1 / 2 : ℝ) * (f j ^ 2 + f k ^ 2) =
              (1 / 2 : ℝ) * ((∑ j ∈ S, ∑ _k ∈ S, f j ^ 2) + ∑ _j ∈ S, ∑ k ∈ S, f k ^ 2) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
          have h2 : ∑ j ∈ S, ∑ _k ∈ S, f j ^ 2 = (S.card : ℝ) * ∑ j ∈ S, f j ^ 2 := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have h3 : ∑ _j ∈ S, ∑ k ∈ S, f k ^ 2 = (S.card : ℝ) * ∑ k ∈ S, f k ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
          rw [h1, h2, h3]
          ring
  have hsq_all : ∀ ξ : ℝ, ‖𝓕 u ξ‖ ^ 2 ≤
      (N : ℝ) * ∑ k ∈ S, (k : ℝ)⁻¹ ^ 2 * ‖𝓕 (bumpK k) ξ‖ ^ 2 := by
    intro ξ
    calc ‖𝓕 u ξ‖ ^ 2 ≤ (∑ k ∈ S, (k : ℝ)⁻¹ * ‖𝓕 (bumpK k) ξ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hFu_norm_le ξ) 2
      _ ≤ (S.card : ℝ) * ∑ k ∈ S, ((k : ℝ)⁻¹ * ‖𝓕 (bumpK k) ξ‖) ^ 2 :=
          hsq_sum_le _
      _ = (N : ℝ) * ∑ k ∈ S, (k : ℝ)⁻¹ ^ 2 * ‖𝓕 (bumpK k) ξ‖ ^ 2 := by
          rw [show (S.card : ℝ) = N by simp [S, Nat.card_Icc]]; congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have hFu_sq_int : Integrable (fun ξ : ℝ => ‖𝓕 u ξ‖ ^ 2) := by
    have hdom : Integrable (fun ξ : ℝ => (N : ℝ) * ∑ k ∈ S, (k : ℝ)⁻¹ ^ 2 * ‖𝓕 (bumpK k) ξ‖ ^ 2) :=
      (integrable_finsetSum S fun k _ => (integrable_fourier_bumpK_sq k).const_mul _).const_mul _
    refine hdom.mono' (hFu_cont.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq_all ξ
  have hxi_Fu_sq_int : Integrable (fun ξ : ℝ => |ξ| * ‖𝓕 u ξ‖ ^ 2) := by
    have hdom : Integrable (fun ξ : ℝ => (N : ℝ) * ∑ k ∈ S, (k : ℝ)⁻¹ ^ 2 *
        (‖𝓕 (bumpK k) ξ‖ ^ 2 + |ξ| ^ 2 * ‖𝓕 (bumpK k) ξ‖ ^ 2)) :=
      (integrable_finsetSum S fun k _ =>
        ((integrable_fourier_bumpK_sq k).add (integrable_xi_sq_fourier_bumpK_sq k)).const_mul _).const_mul _
    refine hdom.mono' (continuous_abs.mul (hFu_cont.norm.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hxi_le : |ξ| ≤ 1 + |ξ| ^ 2 := by nlinarith [sq_abs ξ, sq_nonneg (|ξ| - 1 / 2)]
    calc |ξ| * ‖𝓕 u ξ‖ ^ 2 ≤ (1 + |ξ| ^ 2) * ((N : ℝ) * ∑ k ∈ S, (k : ℝ)⁻¹ ^ 2 * ‖𝓕 (bumpK k) ξ‖ ^ 2) :=
          mul_le_mul hxi_le (hsq_all ξ) (sq_nonneg _) (by positivity)
      _ = (N : ℝ) * ∑ k ∈ S, (k : ℝ)⁻¹ ^ 2 * (‖𝓕 (bumpK k) ξ‖ ^ 2 + |ξ| ^ 2 * ‖𝓕 (bumpK k) ξ‖ ^ 2) := by
          rw [mul_left_comm (1 + |ξ| ^ 2) (N : ℝ), Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
  have hheq : (fun ξ : ℝ => (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2) =
      fun ξ : ℝ => ‖𝓕 u ξ‖ ^ 2 + |ξ| * ‖𝓕 u ξ‖ ^ 2 := by ext ξ; ring
  have hu_sob_int : Integrable (fun ξ : ℝ => (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2) := by
    rw [hheq]
    exact hFu_sq_int.add hxi_Fu_sq_int
  have hsum_r_bound : ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * r ^ Int.natAbs ((j : ℤ) - k) ≤
      (2 / (1 - r)) * 2 := by
    have hrow : ∀ j ∈ S, ∑ k ∈ S, r ^ Int.natAbs ((j : ℤ) - k) ≤ 2 / (1 - r) := by
      intro j hj
      have hgeom : ∑ m ∈ Finset.range (N + 1), r ^ m ≤ (1 - r)⁻¹ := by
        have hmul := geom_sum_mul r (N + 1)
        have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
        have hrn : 0 ≤ r ^ (N + 1) := pow_nonneg hr_pos.le _
        have hle1 : (1 - r) * ∑ m ∈ Finset.range (N + 1), r ^ m ≤ 1 := by linarith
        rw [← one_div, le_div_iff₀ h1mr]
        linarith
      have hsplit : ∑ k ∈ S, r ^ Int.natAbs ((j : ℤ) - k) =
          (∑ k ∈ S.filter (· ≤ j), r ^ Int.natAbs ((j : ℤ) - k)) +
            (∑ k ∈ S.filter (fun k => ¬ k ≤ j), r ^ Int.natAbs ((j : ℤ) - k)) :=
        (Finset.sum_filter_add_sum_filter_not S (· ≤ j) _).symm
      have hside : ∀ (T : Finset ℕ) (g : ℕ → ℕ), Set.InjOn g T → (∀ k ∈ T, g k < N + 1) →
          ∑ k ∈ T, r ^ g k ≤ ∑ m ∈ Finset.range (N + 1), r ^ m := by
        intro T g hinj hlt
        rw [← Finset.sum_image (f := fun m => r ^ m) hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hr_pos.le _
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (hlt k hk)
      have hleft : ∑ k ∈ S.filter (· ≤ j), r ^ Int.natAbs ((j : ℤ) - k) ≤
          ∑ m ∈ Finset.range (N + 1), r ^ m := by
        have heq1 : ∑ k ∈ S.filter (· ≤ j), r ^ Int.natAbs ((j : ℤ) - k) =
            ∑ k ∈ S.filter (· ≤ j), r ^ (j - k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k ≤ j := (Finset.mem_filter.mp hk).2
          have : Int.natAbs ((j : ℤ) - k) = j - k := by omega
          rw [this]
        rw [heq1]
        refine hside _ (fun k => j - k) ?_ ?_
        · intro a ha b hb hab
          have ha' : a ≤ j := (Finset.mem_filter.mp ha).2
          have hb' : b ≤ j := (Finset.mem_filter.mp hb).2
          dsimp only at hab; omega
        · intro k hk
          have hjS := Finset.mem_Icc.mp hj
          have hkS := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
          have hkj : k ≤ j := (Finset.mem_filter.mp hk).2
          omega
      have hright : ∑ k ∈ S.filter (fun k => ¬ k ≤ j), r ^ Int.natAbs ((j : ℤ) - k) ≤
          ∑ m ∈ Finset.range (N + 1), r ^ m := by
        have heq2 : ∑ k ∈ S.filter (fun k => ¬ k ≤ j), r ^ Int.natAbs ((j : ℤ) - k) =
            ∑ k ∈ S.filter (fun k => ¬ k ≤ j), r ^ (k - j) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hjk : ¬ k ≤ j := (Finset.mem_filter.mp hk).2
          have : Int.natAbs ((j : ℤ) - k) = k - j := by omega
          rw [this]
        rw [heq2]
        refine hside _ (fun k => k - j) ?_ ?_
        · intro a ha b hb hab
          have ha' : ¬ a ≤ j := (Finset.mem_filter.mp ha).2
          have hb' : ¬ b ≤ j := (Finset.mem_filter.mp hb).2
          dsimp only at hab; omega
        · intro k hk
          have hkS := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
          omega
      calc ∑ k ∈ S, r ^ Int.natAbs ((j : ℤ) - k)
          ≤ (∑ m ∈ Finset.range (N + 1), r ^ m) + ∑ m ∈ Finset.range (N + 1), r ^ m := by
            rw [hsplit]; exact add_le_add hleft hright
        _ ≤ (1 - r)⁻¹ + (1 - r)⁻¹ := add_le_add hgeom hgeom
        _ = 2 / (1 - r) := by ring
    have hamgm : ∀ j k : ℕ, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * r ^ Int.natAbs ((j : ℤ) - k) ≤
        (1 / 2 : ℝ) * ((j : ℝ)⁻¹ ^ 2 * r ^ Int.natAbs ((j : ℤ) - k)) +
          (1 / 2 : ℝ) * ((k : ℝ)⁻¹ ^ 2 * r ^ Int.natAbs ((j : ℤ) - k)) := by
      intro j k
      have hsq : 0 ≤ ((j : ℝ)⁻¹ - (k : ℝ)⁻¹) ^ 2 := sq_nonneg _
      have hrp : 0 ≤ r ^ Int.natAbs ((j : ℤ) - k) := pow_nonneg hr_pos.le _
      have h0 : (j : ℝ)⁻¹ * (k : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * ((j : ℝ)⁻¹ ^ 2 + (k : ℝ)⁻¹ ^ 2) := by
        linarith
      calc (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * r ^ Int.natAbs ((j : ℤ) - k)
          ≤ ((1 / 2 : ℝ) * ((j : ℝ)⁻¹ ^ 2 + (k : ℝ)⁻¹ ^ 2)) * r ^ Int.natAbs ((j : ℤ) - k) :=
            mul_le_mul_of_nonneg_right h0 hrp
        _ = _ := by ring
    have hsplit_sum : ∑ j ∈ S, ∑ k ∈ S,
          ((1 / 2 : ℝ) * ((j : ℝ)⁻¹ ^ 2 * r ^ Int.natAbs ((j : ℤ) - k)) +
            (1 / 2 : ℝ) * ((k : ℝ)⁻¹ ^ 2 * r ^ Int.natAbs ((j : ℤ) - k))) =
        ∑ j ∈ S, (j : ℝ)⁻¹ ^ 2 * ∑ k ∈ S, r ^ Int.natAbs ((j : ℤ) - k) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap : (∑ j ∈ S, ∑ k ∈ S, (k : ℝ)⁻¹ ^ 2 * r ^ Int.natAbs ((j : ℤ) - k)) =
          ∑ k ∈ S, (k : ℝ)⁻¹ ^ 2 * ∑ j ∈ S, r ^ Int.natAbs ((k : ℤ) - j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcomm : Int.natAbs ((j : ℤ) - k) = Int.natAbs ((k : ℤ) - j) := by
          rw [← Int.natAbs_neg]; congr 1; ring
        rw [hcomm]
      rw [hswap]
      ring
    calc ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * r ^ Int.natAbs ((j : ℤ) - k)
        ≤ ∑ j ∈ S, ∑ k ∈ S,
            ((1 / 2 : ℝ) * ((j : ℝ)⁻¹ ^ 2 * r ^ Int.natAbs ((j : ℤ) - k)) +
              (1 / 2 : ℝ) * ((k : ℝ)⁻¹ ^ 2 * r ^ Int.natAbs ((j : ℤ) - k))) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hamgm j k
      _ = ∑ j ∈ S, (j : ℝ)⁻¹ ^ 2 * ∑ k ∈ S, r ^ Int.natAbs ((j : ℤ) - k) := hsplit_sum
      _ ≤ ∑ j ∈ S, (j : ℝ)⁻¹ ^ 2 * (2 / (1 - r)) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hrow j hj) (sq_nonneg _)
      _ = (2 / (1 - r)) * ∑ j ∈ S, (j : ℝ)⁻¹ ^ 2 := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (2 / (1 - r)) * 2 :=
          mul_le_mul_of_nonneg_left (inv_sq_sum_le_two N) (by have := sub_pos.mpr hr_lt; positivity)
  have hmem : ∀ k : ℕ, MemLp (fun ξ => ‖𝓕 (bumpK k) ξ‖) 2 := fun k =>
    (memLp_two_iff_integrable_sq_norm (fourier_bumpK_cont k).norm.aestronglyMeasurable).mpr
      (by simpa [Real.norm_of_nonneg] using integrable_fourier_bumpK_sq k)
  have hmem1 : ∀ k : ℕ, MemLp (fun ξ => |ξ| * ‖𝓕 (bumpK k) ξ‖) 2 := by
    intro k
    have hc : Continuous (fun ξ : ℝ => |ξ| * ‖𝓕 (bumpK k) ξ‖) :=
      continuous_abs.mul (fourier_bumpK_cont k).norm
    refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
    have heq : (fun ξ : ℝ => ‖|ξ| * ‖𝓕 (bumpK k) ξ‖‖ ^ 2) =
        fun ξ : ℝ => |ξ| ^ 2 * ‖𝓕 (bumpK k) ξ‖ ^ 2 := by
      ext ξ; rw [Real.norm_of_nonneg (by positivity), mul_pow]
    rw [heq]
    exact integrable_xi_sq_fourier_bumpK_sq k
  have hB0_int : ∀ j k : ℕ, Integrable (fun ξ : ℝ => ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖) := by
    intro j k
    simpa [Pi.mul_def] using (hmem j).integrable_mul (hmem k)
  have hB1_int : ∀ j k : ℕ, Integrable (fun ξ : ℝ => |ξ| * ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖) := by
    intro j k
    simpa [Pi.mul_def] using (hmem1 j).integrable_mul (hmem k)
  have hL2_u : ∫ ξ : ℝ, ‖𝓕 u ξ‖ ^ 2 ≤ M0 := by
    have hpt : ∀ ξ : ℝ, ‖𝓕 u ξ‖ ^ 2 ≤
        ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * (‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖) := by
      intro ξ
      calc ‖𝓕 u ξ‖ ^ 2 ≤ (∑ k ∈ S, (k : ℝ)⁻¹ * ‖𝓕 (bumpK k) ξ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hFu_norm_le ξ) 2
        _ = (∑ j ∈ S, (j : ℝ)⁻¹ * ‖𝓕 (bumpK j) ξ‖) * ∑ k ∈ S, (k : ℝ)⁻¹ * ‖𝓕 (bumpK k) ξ‖ := sq _
        _ = ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * (‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
    have hint_rhs : Integrable (fun ξ : ℝ =>
        ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * (‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖)) :=
      integrable_finsetSum S fun j _ =>
        integrable_finsetSum S fun k _ => (hB0_int j k).const_mul _
    have hmono := integral_mono hFu_sq_int hint_rhs hpt
    have hswap : ∫ ξ : ℝ, (∑ j ∈ S, ∑ k ∈ S,
          (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * (‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖)) =
        ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ *
          ∫ ξ : ℝ, ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖ := by
      rw [integral_finsetSum S (fun j _ => integrable_finsetSum S fun k _ => (hB0_int j k).const_mul _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum S (fun k _ => (hB0_int j k).const_mul _)]
      refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    have hB0_le : ∀ j ∈ S, ∀ k ∈ S,
        ∫ ξ : ℝ, ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖ ≤ A0 * r ^ Int.natAbs ((j : ℤ) - k) := by
      intro j _ k _
      have hcs := Real.le_sqrt_of_sq_le (cauchy_schwarz_real (hmem j) (hmem k))
      rw [Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _),
        integral_fourier_bumpK_sq j, integral_fourier_bumpK_sq k] at hcs
      have hrg : ∀ n : ℕ, Real.sqrt ((2 : ℝ) ^ (-(n : ℤ)) * A0) = Real.sqrt A0 * r ^ n :=
        fun n => by rw [Real.sqrt_mul (by positivity), mul_comm, hsqrt_neg_zpow]
      rw [hrg j, hrg k] at hcs
      have heq_r : (Real.sqrt A0 * r ^ j) * (Real.sqrt A0 * r ^ k) = A0 * r ^ (j + k) := by
        calc (Real.sqrt A0 * r ^ j) * (Real.sqrt A0 * r ^ k)
            = (Real.sqrt A0 * Real.sqrt A0) * (r ^ j * r ^ k) := by ring
          _ = A0 * r ^ (j + k) := by rw [Real.mul_self_sqrt hA0, ← pow_add]
      have hpow : r ^ (j + k) ≤ r ^ Int.natAbs ((j : ℤ) - k) :=
        pow_le_pow_of_le_one hr_pos.le hr_lt.le (by omega)
      calc ∫ ξ : ℝ, ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖
          ≤ A0 * r ^ (j + k) := hcs.trans_eq heq_r
        _ ≤ A0 * r ^ Int.natAbs ((j : ℤ) - k) := mul_le_mul_of_nonneg_left hpow hA0
    calc ∫ ξ : ℝ, ‖𝓕 u ξ‖ ^ 2
        ≤ ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ *
            ∫ ξ : ℝ, ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖ := hmono.trans_eq hswap
      _ ≤ ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * (A0 * r ^ Int.natAbs ((j : ℤ) - k)) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (hB0_le j hj k hk) (by positivity)
      _ = A0 * ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * r ^ Int.natAbs ((j : ℤ) - k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ A0 * ((2 / (1 - r)) * 2) := mul_le_mul_of_nonneg_left hsum_r_bound hA0
      _ = M0 := by ring
  have hHhalf_u : ∫ ξ : ℝ, |ξ| * ‖𝓕 u ξ‖ ^ 2 ≤ M1 := by
    have hpt : ∀ ξ : ℝ, |ξ| * ‖𝓕 u ξ‖ ^ 2 ≤
        ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * (|ξ| * ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖) := by
      intro ξ
      calc |ξ| * ‖𝓕 u ξ‖ ^ 2
          ≤ |ξ| * (∑ k ∈ S, (k : ℝ)⁻¹ * ‖𝓕 (bumpK k) ξ‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hFu_norm_le ξ) 2) (abs_nonneg _)
        _ = |ξ| * ((∑ j ∈ S, (j : ℝ)⁻¹ * ‖𝓕 (bumpK j) ξ‖) * ∑ k ∈ S, (k : ℝ)⁻¹ * ‖𝓕 (bumpK k) ξ‖) := by
            rw [sq]
        _ = ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * (|ξ| * ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
    have hint_rhs : Integrable (fun ξ : ℝ =>
        ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * (|ξ| * ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖)) :=
      integrable_finsetSum S fun j _ =>
        integrable_finsetSum S fun k _ => (hB1_int j k).const_mul _
    have hmono := integral_mono hxi_Fu_sq_int hint_rhs hpt
    have hswap : ∫ ξ : ℝ, (∑ j ∈ S, ∑ k ∈ S,
          (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * (|ξ| * ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖)) =
        ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ *
          ∫ ξ : ℝ, |ξ| * ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖ := by
      rw [integral_finsetSum S (fun j _ => integrable_finsetSum S fun k _ => (hB1_int j k).const_mul _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum S (fun k _ => (hB1_int j k).const_mul _)]
      refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    have hB1_ordered : ∀ j k : ℕ, j ≤ k →
        ∫ ξ : ℝ, |ξ| * ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖ ≤
          Real.sqrt (A1 * A0) * r ^ (k - j) := by
      intro j k hjk
      have hcs := Real.le_sqrt_of_sq_le (cauchy_schwarz_real (hmem1 j) (hmem k))
      have hsq_j : ∫ ξ : ℝ, (|ξ| * ‖𝓕 (bumpK j) ξ‖) ^ 2 = (2 : ℝ) ^ (j : ℤ) * A1 := by
        convert integral_xi_sq_fourier_bumpK_sq j using 2
        ext ξ; rw [mul_pow]
      rw [Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _), hsq_j,
        integral_fourier_bumpK_sq k] at hcs
      have hr : Real.sqrt ((2 : ℝ) ^ (j : ℤ) * A1) * Real.sqrt ((2 : ℝ) ^ (-(k : ℤ)) * A0) =
          Real.sqrt (A1 * A0) * r ^ (k - j) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hA1]
        have hpow_prod : Real.sqrt ((2 : ℝ) ^ (j : ℤ)) * Real.sqrt ((2 : ℝ) ^ (-(k : ℤ))) =
            r ^ (k - j) := by
          rw [← Real.sqrt_mul (by positivity), ← zpow_add₀ (by norm_num)]
          have hexp : (j : ℤ) + -(k : ℤ) = -((k - j : ℕ) : ℤ) := by omega
          rw [hexp, hsqrt_neg_zpow]
        calc (Real.sqrt ((2 : ℝ) ^ (j : ℤ)) * Real.sqrt A1) *
              (Real.sqrt ((2 : ℝ) ^ (-(k : ℤ))) * Real.sqrt A0)
            = (Real.sqrt A1 * Real.sqrt A0) *
                (Real.sqrt ((2 : ℝ) ^ (j : ℤ)) * Real.sqrt ((2 : ℝ) ^ (-(k : ℤ)))) := by ring
          _ = (Real.sqrt A1 * Real.sqrt A0) * r ^ (k - j) := by rw [hpow_prod]
      exact hcs.trans_eq hr
    have hB1_le : ∀ j k : ℕ,
        ∫ ξ : ℝ, |ξ| * ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖ ≤
          Real.sqrt (A1 * A0) * r ^ Int.natAbs ((j : ℤ) - k) := by
      intro j k
      rcases le_total j k with hjk | hkj
      · have hna : Int.natAbs ((j : ℤ) - k) = k - j := by omega
        rw [hna]
        exact hB1_ordered j k hjk
      · have hna : Int.natAbs ((j : ℤ) - k) = j - k := by omega
        have heq : (fun ξ : ℝ => |ξ| * ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖) =
            fun ξ : ℝ => |ξ| * ‖𝓕 (bumpK k) ξ‖ * ‖𝓕 (bumpK j) ξ‖ := by
          ext ξ; ring
        rw [hna, heq]
        exact hB1_ordered k j hkj
    calc ∫ ξ : ℝ, |ξ| * ‖𝓕 u ξ‖ ^ 2
        ≤ ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ *
            ∫ ξ : ℝ, |ξ| * ‖𝓕 (bumpK j) ξ‖ * ‖𝓕 (bumpK k) ξ‖ := hmono.trans_eq hswap
      _ ≤ ∑ j ∈ S, ∑ k ∈ S,
            (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * (Real.sqrt (A1 * A0) * r ^ Int.natAbs ((j : ℤ) - k)) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hB1_le j k) (by positivity)
      _ = Real.sqrt (A1 * A0) *
            ∑ j ∈ S, ∑ k ∈ S, (j : ℝ)⁻¹ * (k : ℝ)⁻¹ * r ^ Int.natAbs ((j : ℤ) - k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ Real.sqrt (A1 * A0) * ((2 / (1 - r)) * 2) :=
          mul_le_mul_of_nonneg_left hsum_r_bound (Real.sqrt_nonneg _)
      _ = M1 := by ring
  have hnorm_total : ∫ ξ : ℝ, (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2 ≤ M := by
    rw [hheq, integral_add hFu_sq_int hxi_Fu_sq_int]
    linarith [hL2_u, hHhalf_u]
  refine ⟨u, hu_cont, hu_supp, hu_sob_int, 3 / 2, ?_⟩
  have hu_mid : u (3 / 2) = ((∑ k ∈ S, (k : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp only [u, bumpK, sub_self, mul_zero]
    have hb0 : bump 0 = 1 := by simp [bump, bumpR]
    simp [hb0]
  have hnorm_mid : ‖u (3 / 2)‖ = ∑ k ∈ S, (k : ℝ)⁻¹ := by
    rw [hu_mid, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hharm : (1 : ℝ) + (m : ℝ) / 2 ≤ ‖u (3 / 2)‖ := by
    rw [hnorm_mid]
    exact harmonic_geom_lower m
  have hbound : C * Real.sqrt (∫ ξ : ℝ, (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2) ≤
      max C 0 * Real.sqrt M := by
    calc C * Real.sqrt (∫ ξ : ℝ, (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2)
        ≤ max C 0 * Real.sqrt (∫ ξ : ℝ, (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
      _ ≤ max C 0 * Real.sqrt M :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm_total) (le_max_right C 0)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_359831.main := by
  refine ⟨fun s hs => ?_, fun C => part2_counterexample C⟩
  refine ⟨C_sobolev s, ?_, fun u hu_cont hu_supp hu_sob => part1_ineq hs u hu_cont hu_supp hu_sob⟩
  exact Real.sqrt_pos.mpr (mul_pos (by positivity) (integral_inv_one_add_rpow_pos hs))

end Part1
