-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_52065

namespace Mo52065Proof

open MeasureTheory Complex Real ContinuousLinearMap Filter Topology
open scoped ENNReal FourierTransform SchwartzMap ComplexInnerProductSpace

noncomputable abbrev H := OMA.S_mo_52065.H
noncomputable abbrev multiply := OMA.S_mo_52065.multiply
noncomputable abbrev clip := OMA.S_mo_52065.clip
noncomputable abbrev operator := OMA.S_mo_52065.operator

/-! ### Part 1: The smooth compactly supported symbol `a` -/

noncomputable def bump1 : ContDiffBump (1 : ℝ) where
  rIn := 1 / 16
  rOut := 1 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def aFun : ℝ → ℂ := fun x ↦ (bump1 x : ℂ)

lemma aFun_hasCompactSupport : HasCompactSupport aFun :=
  bump1.hasCompactSupport.comp_left Complex.ofReal_zero

lemma aFun_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) aFun :=
  Complex.ofRealCLM.contDiff.comp bump1.contDiff

noncomputable def aS : 𝓢(ℝ, ℂ) :=
  aFun_hasCompactSupport.toSchwartzMap aFun_contDiff

noncomputable def aBCF : BoundedContinuousFunction ℝ ℂ :=
  aS.toBoundedContinuousFunction

lemma aBCF_apply (x : ℝ) : aBCF x = (bump1 x : ℂ) := rfl

lemma aS_apply (x : ℝ) : aS x = (bump1 x : ℂ) := rfl

lemma aBCF_hasCompactSupport : HasCompactSupport aBCF :=
  aFun_hasCompactSupport

lemma aBCF_one : aBCF 1 = 1 := by
  simp [aBCF_apply, bump1.one_of_mem_closedBall (Metric.mem_closedBall_self bump1.rIn_pos.le)]

lemma clip_aBCF_of_ge_one {x : ℝ} (hx : 1 ≤ x) : clip aBCF x = 1 := by
  change aBCF (max (-1) (min 1 x)) = 1
  rw [min_eq_left hx, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), aBCF_one]

lemma clip_aBCF_norm_le_one (x : ℝ) : ‖clip aBCF x‖ ≤ 1 := by
  change ‖aBCF (max (-1) (min 1 x))‖ ≤ 1
  rw [aBCF_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bump1.nonneg]
  exact bump1.le_one

lemma norm_one_sub_clip_aBCF_le_one (x : ℝ) : ‖(1 : ℂ) - clip aBCF x‖ ≤ 1 := by
  change ‖(1 : ℂ) - (bump1 (max (-1) (min 1 x)) : ℂ)‖ ≤ 1
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 ≤ bump1 (max (-1) (min 1 x)) := bump1.nonneg
  have h1 : bump1 (max (-1) (min 1 x)) ≤ 1 := bump1.le_one
  rw [abs_of_nonneg (by linarith)]
  linarith

lemma norm_clip_aBCF_le_one : ‖clip aBCF‖ ≤ 1 :=
  BoundedContinuousFunction.norm_le zero_le_one |>.mpr clip_aBCF_norm_le_one

/-! ### Part 2: Invertibility of `operator aBCF` -/

lemma coeFn_multiply (b : BoundedContinuousFunction ℝ ℂ) (f : H) :
    (multiply b f : ℝ → ℂ) =ᵐ[volume] fun x ↦ b x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
      ((b.memLp_top (μ := volume)).toLp b) f,
    (b.memLp_top (μ := volume)).coeFn_toLp] with x h1 h2
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 2
    ((b.memLp_top (μ := volume)).toLp b) f : ℝ → ℂ) x = b x * f x
  rw [h1, h2, ContinuousLinearMap.mul_apply']

lemma multiply_aBCF_toLp (f : 𝓢(ℝ, ℂ)) :
    multiply aBCF (f.toLp 2) = (SchwartzMap.smulLeftCLM ℂ (aS : ℝ → ℂ) f).toLp 2 := by
  apply Lp.ext
  filter_upwards [coeFn_multiply aBCF (f.toLp 2),
    f.coeFn_toLp 2 volume,
    (SchwartzMap.smulLeftCLM ℂ (aS : ℝ → ℂ) f).coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply aS.hasTemperateGrowth]
  rfl

lemma norm_aS_toLp_two_sq_lt_one : ‖aS.toLp 2 volume‖ ^ 2 < 1 := by
  have hnorm : ‖aS.toLp 2 volume‖ = (∫ x : ℝ, ‖aS x‖ ^ 2) ^ (2⁻¹ : ℝ) := by
    simpa using SchwartzMap.norm_toLp' (f := aS) (p := 2) (μ := volume) (by simp) (by simp)
  have hint_nonneg : 0 ≤ ∫ x : ℝ, ‖aS x‖ ^ 2 :=
    integral_nonneg fun x ↦ sq_nonneg _
  rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul hint_nonneg]
  norm_num
  have hpt : ∀ x : ℝ, ‖aS x‖ ^ 2 ≤ (Metric.ball (1 : ℝ) (1 / 8)).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ Metric.ball (1 : ℝ) (1 / 8)
    · rw [Set.indicator_of_mem hx, aS_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg bump1.nonneg]
      have h1 : bump1 x ≤ 1 := bump1.le_one
      have h0 : 0 ≤ bump1 x := bump1.nonneg
      nlinarith
    · rw [Set.indicator_of_notMem hx, aS_apply]
      have hzero : bump1 x = 0 := by
        rw [← Function.notMem_support, bump1.support_eq]
        exact hx
      simp [hzero]
  have hint1 : Integrable (fun x : ℝ ↦ ‖aS x‖ ^ 2) volume := by
    have := (aS.memLp 2 volume).integrable_norm_rpow (by simp) (by simp)
    simpa using this
  have hint2 : Integrable ((Metric.ball (1 : ℝ) (1 / 8)).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_ball
  calc
    ∫ x : ℝ, ‖aS x‖ ^ 2 ≤ ∫ x : ℝ, (Metric.ball (1 : ℝ) (1 / 8)).indicator (fun _ ↦ (1 : ℝ)) x :=
      integral_mono hint1 hint2 hpt
    _ = (volume (Metric.ball (1 : ℝ) (1 / 8))).toReal := by
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one, Measure.real]
    _ = 1 / 4 := by
      rw [Real.volume_ball, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    _ < 1 := by norm_num

lemma norm_fourierInv_schwartz_le (g : 𝓢(ℝ, ℂ)) (x : ℝ) : ‖(𝓕⁻ g) x‖ ≤ ‖g.toLp 1 volume‖ := by
  have h1 : (𝓕⁻ g) x = (𝓕 g) (-x) := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]
  rw [h1]
  exact SchwartzMap.norm_fourier_apply_le_toLp_one g (-x)

lemma norm_smul_toLp_one_le (f : 𝓢(ℝ, ℂ)) :
    ‖(SchwartzMap.smulLeftCLM ℂ (aS : ℝ → ℂ) f).toLp 1 volume‖ ≤
      ‖aS.toLp 2 volume‖ * ‖f.toLp 2 volume‖ := by
  have heq : (SchwartzMap.smulLeftCLM ℂ (aS : ℝ → ℂ) f).toLp 1 volume =
      (ContinuousLinearMap.mul ℂ ℂ).holder 1 (aS.toLp 2 volume) (f.toLp 2 volume) := by
    apply Lp.ext
    filter_upwards [(SchwartzMap.smulLeftCLM ℂ (aS : ℝ → ℂ) f).coeFn_toLp 1 volume,
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) (aS.toLp 2 volume) (f.toLp 2 volume),
      aS.coeFn_toLp 2 volume, f.coeFn_toLp 2 volume] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, SchwartzMap.smulLeftCLM_apply_apply aS.hasTemperateGrowth]
    rfl
  rw [heq]
  have hle := (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r := 1)
    (aS.toLp 2 volume) (f.toLp 2 volume)
  have hmul : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℂ ℂ
  calc
    ‖(ContinuousLinearMap.mul ℂ ℂ).holder 1 (aS.toLp 2 volume) (f.toLp 2 volume)‖
      ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖aS.toLp 2 volume‖ * ‖f.toLp 2 volume‖ := hle
    _ ≤ 1 * ‖aS.toLp 2 volume‖ * ‖f.toLp 2 volume‖ := by gcongr
    _ = ‖aS.toLp 2 volume‖ * ‖f.toLp 2 volume‖ := by rw [one_mul]

lemma isUnit_operator_aBCF : IsUnit (operator aBCF) := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  let T : H →L[ℂ] H := multiply aBCF ∘L F.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    multiply aBCF ∘L F.toContinuousLinearEquiv.toContinuousLinearMap
  change IsUnit (1 - T)
  apply isUnit_one_sub_of_norm_lt_one
  have hT_schwartz : ∀ f : 𝓢(ℝ, ℂ), ‖T (f.toLp 2 volume)‖ ≤
      ‖aS.toLp 2 volume‖ ^ 2 * ‖f.toLp 2 volume‖ := by
    intro f
    let g : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (aS : ℝ → ℂ) (𝓕 f)
    have hTf : T (f.toLp 2 volume) = (SchwartzMap.smulLeftCLM ℂ (aS : ℝ → ℂ) (𝓕⁻ g)).toLp 2 volume := by
      simp only [T, ContinuousLinearMap.comp_apply]
      have hF1 : F.toContinuousLinearEquiv.toContinuousLinearMap (f.toLp 2 volume) = (𝓕 f).toLp 2 volume :=
        SchwartzMap.toLp_fourier_eq f
      rw [hF1, multiply_aBCF_toLp]
      have hF2 : F.symm.toContinuousLinearEquiv.toContinuousLinearMap (g.toLp 2 volume) = (𝓕⁻ g).toLp 2 volume :=
        SchwartzMap.toLp_fourierInv_eq g
      rw [hF2, multiply_aBCF_toLp]
    rw [hTf]
    let C : ℝ := ‖aS.toLp 2 volume‖ * ‖f.toLp 2 volume‖
    have hC_nonneg : 0 ≤ C := by positivity
    have hg1 : ‖g.toLp 1 volume‖ ≤ C := by
      calc
        ‖g.toLp 1 volume‖ ≤ ‖aS.toLp 2 volume‖ * ‖(𝓕 f).toLp 2 volume‖ :=
          norm_smul_toLp_one_le (𝓕 f)
        _ = C := by rw [SchwartzMap.norm_fourier_toL2_eq]
    have hpt : ∀ x : ℝ, ‖(SchwartzMap.smulLeftCLM ℂ (aS : ℝ → ℂ) (𝓕⁻ g)) x‖ ≤
        ‖(C • (aS : ℝ → ℂ)) x‖ := by
      intro x
      rw [SchwartzMap.smulLeftCLM_apply_apply aS.hasTemperateGrowth, smul_eq_mul, norm_mul,
        Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC_nonneg, mul_comm C]
      gcongr
      exact (norm_fourierInv_schwartz_le g x).trans hg1
    rw [SchwartzMap.norm_toLp]
    have heLp : eLpNorm (⇑(SchwartzMap.smulLeftCLM ℂ (aS : ℝ → ℂ) (𝓕⁻ g))) 2 volume ≤
        eLpNorm (C • (aS : ℝ → ℂ)) 2 volume :=
      eLpNorm_mono hpt
    calc
      (eLpNorm (⇑(SchwartzMap.smulLeftCLM ℂ (aS : ℝ → ℂ) (𝓕⁻ g))) 2 volume).toReal
        ≤ (eLpNorm (C • (aS : ℝ → ℂ)) 2 volume).toReal :=
          ENNReal.toReal_mono (by
            rw [eLpNorm_const_smul]
            exact ENNReal.mul_ne_top ENNReal.coe_ne_top (aS.eLpNorm_lt_top 2 volume).ne) heLp
      _ = ‖C‖ * ‖aS.toLp 2 volume‖ := by
        rw [eLpNorm_const_smul, ENNReal.toReal_mul, enorm_eq_nnnorm, ENNReal.coe_toReal,
          coe_nnnorm, SchwartzMap.norm_toLp]
      _ = ‖aS.toLp 2 volume‖ ^ 2 * ‖f.toLp 2 volume‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hC_nonneg]
        dsimp only [C]
        ring
  have hT_all : ∀ f : H, ‖T f‖ ≤ ‖aS.toLp 2 volume‖ ^ 2 * ‖f‖ := by
    intro f
    refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).induction_on f ?_ ?_
    · exact isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm)
    · intro g
      exact hT_schwartz g
  have hT_op : ‖T‖ ≤ ‖aS.toLp 2 volume‖ ^ 2 :=
    ContinuousLinearMap.opNorm_le_bound T (sq_nonneg _) hT_all
  exact hT_op.trans_lt norm_aS_toLp_two_sq_lt_one

/-! ### Part 3: Wave-packet sequence and non-Fredholmness of `operator (clip aBCF)` -/

noncomputable def bump0 : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def phi0S : 𝓢(ℝ, ℂ) :=
  (bump0.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump0.contDiff)

lemma norm_phi0S_pos : 0 < ‖phi0S.toLp 2 volume‖ := by
  refine norm_pos_iff.mpr fun h ↦ ?_
  have hzero : phi0S.toLp 2 volume = (0 : 𝓢(ℝ, ℂ)).toLp 2 volume := by
    rw [h]
    exact (Lp.ext (by
      filter_upwards [(0 : 𝓢(ℝ, ℂ)).coeFn_toLp 2 volume, Lp.coeFn_zero ℂ 2 volume] with x h1 h2
      rw [h1, h2]
      rfl)).symm
  have hphi0 : phi0S = 0 := SchwartzMap.injective_toLp 2 volume hzero
  have hval : phi0S 0 = 1 := by
    change (bump0 0 : ℂ) = 1
    simp [bump0.one_of_mem_closedBall (Metric.mem_closedBall_self bump0.rIn_pos.le)]
  rw [hphi0] at hval
  exact zero_ne_one hval

noncomputable def phiS : 𝓢(ℝ, ℂ) :=
  (‖phi0S.toLp 2 volume‖⁻¹ : ℝ) • phi0S

lemma phiS_apply (x : ℝ) : phiS x = (‖phi0S.toLp 2 volume‖⁻¹ : ℝ) • (bump0 x : ℂ) := rfl

lemma phiS_hasCompactSupport : HasCompactSupport (phiS : ℝ → ℂ) :=
  (bump0.hasCompactSupport.comp_left Complex.ofReal_zero).smul_left

lemma phiS_eq_zero_of_abs_ge {x : ℝ} (hx : 1 / 2 ≤ |x|) : phiS x = 0 := by
  rw [phiS_apply]
  have hb : bump0 x = 0 := bump0.zero_of_le_dist (by simpa [bump0, Real.dist_eq] using hx)
  simp [hb]

lemma norm_phiS_toLp_two : ‖phiS.toLp 2 volume‖ = 1 := by
  have hsmul : phiS.toLp 2 volume = (‖phi0S.toLp 2 volume‖⁻¹ : ℝ) • phi0S.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [phiS.coeFn_toLp 2 volume,
      Lp.coeFn_smul (‖phi0S.toLp 2 volume‖⁻¹ : ℝ) (phi0S.toLp 2 volume),
      phi0S.coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]
    rfl
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ norm_phi0S_pos.ne']

noncomputable def waveFun (ξ₀ x₀ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (↑(2 * π * x * ξ₀) * Complex.I) * phiS (x - x₀)

lemma waveFun_hasCompactSupport (ξ₀ x₀ : ℝ) : HasCompactSupport (waveFun ξ₀ x₀) := by
  have h1 : HasCompactSupport (fun x : ℝ ↦ phiS (x - x₀)) :=
    phiS_hasCompactSupport.comp_homeomorph (Homeomorph.subRight x₀)
  exact h1.mul_left

lemma waveFun_contDiff (ξ₀ x₀ : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (waveFun ξ₀ x₀) := by
  have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ ↦ 2 * π * x * ξ₀) :=
    ((contDiff_const.mul contDiff_id).mul contDiff_const)
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ ↦ Complex.exp (↑(2 * π * x * ξ₀) * Complex.I)) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hlin).mul contDiff_const)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ ↦ phiS (x - x₀)) :=
    phiS.smooth'.comp (contDiff_id.sub contDiff_const)
  exact h1.mul h2

noncomputable def waveS (ξ₀ x₀ : ℝ) : 𝓢(ℝ, ℂ) :=
  (waveFun_hasCompactSupport ξ₀ x₀).toSchwartzMap (waveFun_contDiff ξ₀ x₀)

lemma waveS_apply (ξ₀ x₀ x : ℝ) :
    waveS ξ₀ x₀ x = Complex.exp (↑(2 * π * x * ξ₀) * Complex.I) * phiS (x - x₀) := rfl

lemma norm_waveS_apply (ξ₀ x₀ x : ℝ) : ‖waveS ξ₀ x₀ x‖ = ‖phiS (x - x₀)‖ := by
  rw [waveS_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma norm_waveS_toLp_two (ξ₀ x₀ : ℝ) : ‖(waveS ξ₀ x₀).toLp 2 volume‖ = 1 := by
  have h1 : ‖(waveS ξ₀ x₀).toLp 2 volume‖ = (∫ x : ℝ, ‖waveS ξ₀ x₀ x‖ ^ 2) ^ (2⁻¹ : ℝ) := by
    simpa using SchwartzMap.norm_toLp' (f := waveS ξ₀ x₀) (p := 2) (μ := volume)
      (by simp) (by simp)
  have h2 : ‖phiS.toLp 2 volume‖ = (∫ x : ℝ, ‖phiS x‖ ^ 2) ^ (2⁻¹ : ℝ) := by
    simpa using SchwartzMap.norm_toLp' (f := phiS) (p := 2) (μ := volume) (by simp) (by simp)
  rw [h1, ← norm_phiS_toLp_two, h2]
  congr 1
  simp_rw [norm_waveS_apply]
  exact integral_sub_right_eq_self (fun y : ℝ ↦ ‖phiS y‖ ^ 2) x₀

lemma inner_waveS_eq_zero {ξ₀ x₀ x₁ : ℝ} (hsep : 1 ≤ |x₀ - x₁|) :
    ⟪(waveS ξ₀ x₀).toLp 2 volume, (waveS ξ₀ x₁).toLp 2 volume⟫ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [(waveS ξ₀ x₀).coeFn_toLp 2 volume,
    (waveS ξ₀ x₁).coeFn_toLp 2 volume] with x h1 h2
  rw [h1, h2]
  by_cases hx : |x - x₀| < 1 / 2
  · have hx1 : 1 / 2 ≤ |x - x₁| := by
      have htri : |x₀ - x₁| ≤ |x - x₀| + |x - x₁| := by
        have := abs_sub_le x₀ x x₁
        rw [abs_sub_comm x₀ x] at this
        exact this
      linarith
    simp [waveS_apply, phiS_eq_zero_of_abs_ge hx1]
  · push Not at hx
    simp [waveS_apply, phiS_eq_zero_of_abs_ge hx]

lemma multiply_clip_waveS_eq_self {ξ₀ x₀ : ℝ} (hx₀ : 3 / 2 ≤ x₀) :
    multiply (clip aBCF) ((waveS ξ₀ x₀).toLp 2 volume) = (waveS ξ₀ x₀).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [coeFn_multiply (clip aBCF) ((waveS ξ₀ x₀).toLp 2 volume),
    (waveS ξ₀ x₀).coeFn_toLp 2 volume] with x h1 h2
  rw [h1, h2]
  by_cases hx : 1 ≤ x
  · rw [clip_aBCF_of_ge_one hx, one_mul]
  · push Not at hx
    have hge : 1 / 2 ≤ |x - x₀| := by
      rw [abs_of_neg (by linarith)]
      linarith
    simp [waveS_apply, phiS_eq_zero_of_abs_ge hge]

lemma norm_fourier_waveS_apply (ξ₀ x₀ w : ℝ) :
    ‖(𝓕 (waveS ξ₀ x₀)) w‖ = ‖(𝓕 phiS) (w - ξ₀)‖ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h1 : ∀ v : ℝ,
      Complex.exp (↑(-2 * π * v * w) * Complex.I) • waveS ξ₀ x₀ v =
        Complex.exp (↑(-2 * π * v * (w - ξ₀)) * Complex.I) * phiS (v - x₀) := by
    intro v
    rw [smul_eq_mul, waveS_apply, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [h1]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun v : ℝ ↦ Complex.exp (↑(-2 * π * v * (w - ξ₀)) * Complex.I) * phiS (v - x₀)) x₀
  rw [← hshift]
  have h2 : ∀ v : ℝ,
      Complex.exp (↑(-2 * π * (v + x₀) * (w - ξ₀)) * Complex.I) * phiS (v + x₀ - x₀) =
        Complex.exp (↑(-2 * π * x₀ * (w - ξ₀)) * Complex.I) *
          (Complex.exp (↑(-2 * π * v * (w - ξ₀)) * Complex.I) • phiS v) := by
    intro v
    rw [add_sub_cancel_right, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [h2]
  rw [integral_const_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma norm_multiply_clip_le_one : ‖multiply (clip aBCF)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  have h1 := (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r := 2)
    (((clip aBCF).memLp_top (μ := volume)).toLp (clip aBCF)) f
  have h2 : ‖((clip aBCF).memLp_top (μ := volume)).toLp (clip aBCF)‖ ≤ 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((clip aBCF).memLp_top (μ := volume)).coeFn_toLp]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall clip_aBCF_norm_le_one)
  have hmul : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℂ ℂ
  change ‖(ContinuousLinearMap.mul ℂ ℂ).holder 2
    (((clip aBCF).memLp_top (μ := volume)).toLp (clip aBCF)) f‖ ≤ ‖f‖
  calc
    ‖(ContinuousLinearMap.mul ℂ ℂ).holder 2
        (((clip aBCF).memLp_top (μ := volume)).toLp (clip aBCF)) f‖
      ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ *
          ‖((clip aBCF).memLp_top (μ := volume)).toLp (clip aBCF)‖ * ‖f‖ := h1
    _ ≤ 1 * 1 * ‖f‖ := by gcongr
    _ = ‖f‖ := by simp

lemma exists_freq_operator_clip_waveS_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ₀ : ℝ, ∀ x₀ : ℝ, 3 / 2 ≤ x₀ → ‖operator (clip aBCF) ((waveS ξ₀ x₀).toLp 2 volume)‖ < ε := by
  obtain ⟨C, hC⟩ := (𝓕 phiS).decay' 1 0
  let R : ℝ := max 1 (C ^ 2 / ε ^ 2 + 1)
  have hR_ge_one : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  have hR_gt : C ^ 2 / ε ^ 2 < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  refine ⟨1 + R, fun x₀ hx₀ ↦ ?_⟩
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  let v : H := (waveS (1 + R) x₀).toLp 2 volume
  have hv_fix : multiply (clip aBCF) v = v := multiply_clip_waveS_eq_self hx₀
  have hop : operator (clip aBCF) v =
      multiply (clip aBCF) (F.symm (F v - multiply (clip aBCF) (F v))) := by
    change v - multiply (clip aBCF) (F.symm (multiply (clip aBCF) (F v))) = _
    rw [map_sub, map_sub, F.symm_apply_apply, hv_fix]
  have hnorm_le : ‖operator (clip aBCF) v‖ ≤ ‖F v - multiply (clip aBCF) (F v)‖ := by
    rw [hop]
    calc
      ‖multiply (clip aBCF) (F.symm (F v - multiply (clip aBCF) (F v)))‖
        ≤ ‖multiply (clip aBCF)‖ * ‖F.symm (F v - multiply (clip aBCF) (F v))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖F.symm (F v - multiply (clip aBCF) (F v))‖ := by
        gcongr
        exact norm_multiply_clip_le_one
      _ = ‖F v - multiply (clip aBCF) (F v)‖ := by
        rw [one_mul, F.symm.norm_map]
  have hFv : F v = (𝓕 (waveS (1 + R) x₀)).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq (waveS (1 + R) x₀)
  let diff : H := F v - multiply (clip aBCF) (F v)
  have hdiff_ae : (diff : ℝ → ℂ) =ᵐ[volume]
      fun w ↦ (1 - clip aBCF w) * (𝓕 (waveS (1 + R) x₀)) w := by
    filter_upwards [Lp.coeFn_sub (F v) (multiply (clip aBCF) (F v)),
      coeFn_multiply (clip aBCF) (F v),
      hFv ▸ (𝓕 (waveS (1 + R) x₀)).coeFn_toLp 2 volume] with w h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    ring
  have hdiff_sq : ‖diff‖ ^ 2 = ∫ w : ℝ, ‖(1 - clip aBCF w) * (𝓕 (waveS (1 + R) x₀)) w‖ ^ 2 := by
    have hnorm_def : ‖diff‖ = (∫ w : ℝ, ‖(diff : ℝ → ℂ) w‖ ^ 2) ^ (2⁻¹ : ℝ) := by
      rw [Lp.norm_def, (Lp.memLp diff).eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
        ENNReal.toReal_ofReal (by positivity)]
      simp
    have hnonneg : 0 ≤ ∫ w : ℝ, ‖(diff : ℝ → ℂ) w‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hnorm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg,
      show (2⁻¹ : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    refine integral_congr_ae ?_
    filter_upwards [hdiff_ae] with w hw
    rw [hw]
  have hint_diff : Integrable (fun w : ℝ ↦ ‖(1 - clip aBCF w) * (𝓕 (waveS (1 + R) x₀)) w‖ ^ 2) volume := by
    have hmem : MemLp (fun w : ℝ ↦ (1 - clip aBCF w) * (𝓕 (waveS (1 + R) x₀)) w) 2 volume :=
      (Lp.memLp diff).ae_eq hdiff_ae
    simpa using hmem.integrable_norm_rpow (by simp) (by simp)
  have hint_bound : Integrable (fun w : ℝ ↦
      (Set.Iio (1 : ℝ)).indicator (fun w ↦ C ^ 2 * (1 + R - w) ^ (-2 : ℝ)) w) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ C ^ 2 * t ^ (-2 : ℝ)) (Set.Ioi R) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR_pos).const_mul (C ^ 2)
    have h2 : IntegrableOn (fun w : ℝ ↦ C ^ 2 * (1 + R - w) ^ (-2 : ℝ)) (Set.Iio 1) volume := by
      have hcomp := ((Measure.measurePreserving_sub_left volume (1 + R)).integrableOn_comp_preimage
        (Homeomorph.subLeft (1 + R)).measurableEmbedding
        (f := fun t : ℝ ↦ C ^ 2 * t ^ (-2 : ℝ)) (s := Set.Ioi R)).mpr h1
      have hpre : (fun w : ℝ ↦ 1 + R - w) ⁻¹' Set.Ioi R = Set.Iio 1 := by
        ext w
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
        constructor <;> intro hw <;> linarith
      rwa [hpre] at hcomp
    exact h2.integrable_indicator measurableSet_Iio
  have hpt_le : ∀ w : ℝ,
      ‖(1 - clip aBCF w) * (𝓕 (waveS (1 + R) x₀)) w‖ ^ 2 ≤
        (Set.Iio (1 : ℝ)).indicator (fun w ↦ C ^ 2 * (1 + R - w) ^ (-2 : ℝ)) w := by
    intro w
    by_cases hw : w < 1
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hw), norm_mul, mul_pow, norm_fourier_waveS_apply]
      have h1sub : ‖(1 : ℂ) - clip aBCF w‖ ^ 2 ≤ 1 := by
        have hle := norm_one_sub_clip_aBCF_le_one w
        have hnn := norm_nonneg ((1 : ℂ) - clip aBCF w)
        nlinarith
      have hpos : 0 < 1 + R - w := by linarith
      have hdecay : (1 + R - w) * ‖(𝓕 phiS) (w - (1 + R))‖ ≤ C := by
        have hd := hC (w - (1 + R))
        simp only [pow_one, Real.norm_eq_abs, iteratedFDeriv_zero_eq_comp,
          Function.comp_apply, LinearIsometryEquiv.norm_map] at hd
        have habs : |w - (1 + R)| = 1 + R - w := by
          rw [abs_of_neg (by linarith)]
          ring
        rw [habs] at hd
        exact hd
      have hdiv : ‖(𝓕 phiS) (w - (1 + R))‖ ≤ C / (1 + R - w) :=
        (le_div_iff₀' hpos).mpr hdecay
      have hsq : ‖(𝓕 phiS) (w - (1 + R))‖ ^ 2 ≤ C ^ 2 * (1 + R - w) ^ (-2 : ℝ) := by
        calc
          ‖(𝓕 phiS) (w - (1 + R))‖ ^ 2 ≤ (C / (1 + R - w)) ^ 2 := by
            gcongr
          _ = C ^ 2 * ((1 + R - w) ^ (2 : ℝ))⁻¹ := by
            rw [div_pow, div_eq_mul_inv]
            norm_cast
          _ = C ^ 2 * (1 + R - w) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hpos.le]
      calc
        ‖(1 : ℂ) - clip aBCF w‖ ^ 2 * ‖(𝓕 phiS) (w - (1 + R))‖ ^ 2
          ≤ 1 * ‖(𝓕 phiS) (w - (1 + R))‖ ^ 2 := by gcongr
        _ = ‖(𝓕 phiS) (w - (1 + R))‖ ^ 2 := one_mul _
        _ ≤ C ^ 2 * (1 + R - w) ^ (-2 : ℝ) := hsq
    · push Not at hw
      rw [Set.indicator_of_notMem (Set.notMem_Iio.mpr hw), clip_aBCF_of_ge_one hw]
      simp
  have hint_eval : ∫ w : ℝ, (Set.Iio (1 : ℝ)).indicator (fun w ↦ C ^ 2 * (1 + R - w) ^ (-2 : ℝ)) w =
      C ^ 2 / R := by
    rw [integral_indicator measurableSet_Iio]
    have hpre : (fun w : ℝ ↦ 1 + R - w) ⁻¹' Set.Ioi R = Set.Iio 1 := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro hw <;> linarith
    rw [← hpre, (Measure.measurePreserving_sub_left volume (1 + R)).setIntegral_preimage_emb
      (Homeomorph.subLeft (1 + R)).measurableEmbedding
      (fun t : ℝ ↦ C ^ 2 * t ^ (-2 : ℝ)) (Set.Ioi R)]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR_pos]
    have hrpow : R ^ ((-2 : ℝ) + 1) = R⁻¹ := by
      norm_num [Real.rpow_neg_one]
    rw [hrpow]
    ring
  have hdiff_sq_lt : ‖diff‖ ^ 2 < ε ^ 2 := by
    calc
      ‖diff‖ ^ 2 = ∫ w : ℝ, ‖(1 - clip aBCF w) * (𝓕 (waveS (1 + R) x₀)) w‖ ^ 2 := hdiff_sq
      _ ≤ ∫ w : ℝ, (Set.Iio (1 : ℝ)).indicator (fun w ↦ C ^ 2 * (1 + R - w) ^ (-2 : ℝ)) w :=
        integral_mono hint_diff hint_bound hpt_le
      _ = C ^ 2 / R := hint_eval
      _ < ε ^ 2 := by
        rw [div_lt_iff₀ hR_pos]
        have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hR_gt
        linarith
  have hdiff_lt : ‖diff‖ < ε := by
    nlinarith [norm_nonneg diff]
  exact hnorm_le.trans_lt hdiff_lt

lemma not_isFredholm_operator_clip_aBCF : ¬ (operator (clip aBCF)).IsFredholm := by
  intro hFred
  obtain ⟨pkg⟩ := hFred.nonempty_fredholmPackage
  have : FiniteDimensional ℂ pkg.decDom.X₀ := pkg.decDom.finite_X₀
  let d : ℕ := Module.finrank ℂ pkg.decDom.X₀
  let S : H →L[ℂ] pkg.decDom.X₁ := pkg.equiv.symm.toContinuousLinearMap ∘L pkg.decCodom.proj
  let K : ℝ := ‖S‖
  have hK_nonneg : 0 ≤ K := norm_nonneg S
  let ε : ℝ := 1 / ((K + 1) * (d + 1 : ℝ))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨ξ₀, hξ₀⟩ := exists_freq_operator_clip_waveS_lt hε_pos
  let v : Fin (d + 1) → H := fun k ↦ (waveS ξ₀ (2 + 2 * (k : ℝ))).toLp 2 volume
  have hv_norm : ∀ k : Fin (d + 1), ‖v k‖ = 1 := fun k ↦ norm_waveS_toLp_two _ _
  have hv_orth : ∀ i j : Fin (d + 1), i ≠ j → ⟪v i, v j⟫ = 0 := by
    intro i j hij
    apply inner_waveS_eq_zero
    have hdiff : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · have : (i : ℕ) + 1 ≤ (j : ℕ) := h
        have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast this
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (j : ℕ) + 1 ≤ (i : ℕ) := h
        have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast this
        rw [abs_of_nonneg (by linarith)]
        linarith
    have heq : (2 + 2 * (i : ℝ)) - (2 + 2 * (j : ℝ)) = 2 * ((i : ℝ) - (j : ℝ)) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hv_op : ∀ k : Fin (d + 1), ‖operator (clip aBCF) (v k)‖ < ε := by
    intro k
    apply hξ₀
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    linarith
  let P₀ : H →L[ℂ] pkg.decDom.X₀ :=
    pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm
  let L : (Fin (d + 1) → ℂ) →ₗ[ℂ] pkg.decDom.X₀ :=
    { toFun := fun c ↦ P₀ (∑ k : Fin (d + 1), c k • v k)
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
          RingHom.id_apply] }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun ℂ] at hle
    exact Nat.not_succ_le_self d hle
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨c, hLc, hc_ne⟩ := hnot_inj
  let w : H := ∑ k : Fin (d + 1), c k • v k
  have hw_mem : w ∈ pkg.decDom.X₁ :=
    (Submodule.projectionOntoL_apply_eq_zero_iff pkg.decDom.isTopCompl.symm).mp hLc
  have hw_norm_sq : ‖w‖ ^ 2 = ∑ k : Fin (d + 1), ‖c k‖ ^ 2 := by
    have hinner : ⟪w, w⟫ = ∑ k : Fin (d + 1), (‖c k‖ ^ 2 : ℂ) := by
      dsimp only [w]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm i,
          RCLike.ofReal_one, one_pow, mul_one, Complex.conj_mul']
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, hv_orth i j hji.symm, mul_zero, mul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hre := congrArg Complex.re hinner
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.re_sum] at hre
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hre
  have hw_pos : 0 < ‖w‖ := by
    have hsum_pos : 0 < ∑ k : Fin (d + 1), ‖c k‖ ^ 2 := by
      obtain ⟨k₀, hk₀⟩ : ∃ k₀, c k₀ ≠ 0 := Function.ne_iff.mp hc_ne
      exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀,
        sq_pos_of_pos (norm_pos_iff.mpr hk₀)⟩
    have hsq_pos : 0 < ‖w‖ ^ 2 := hw_norm_sq.symm ▸ hsum_pos
    nlinarith [norm_nonneg w]
  have hc_le : ∀ k : Fin (d + 1), ‖c k‖ ≤ ‖w‖ := by
    intro k
    have hle : ‖c k‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [hw_norm_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖c j‖)) (Finset.mem_univ k)
    nlinarith [norm_nonneg (c k), norm_nonneg w]
  have hS_apply : S (operator (clip aBCF) w) = ⟨w, hw_mem⟩ := by
    simp only [S, ContinuousLinearMap.comp_apply, pkg.eq_equiv, Submodule.coe_subtypeL,
      Submodule.coe_subtype, ContinuousLinearEquiv.coe_coe]
    rw [Submodule.projectionOntoL_apply_left pkg.decCodom.isTopCompl,
      pkg.equiv.symm_apply_apply]
    exact Submodule.projectionOntoL_apply_left pkg.decDom.isTopCompl ⟨w, hw_mem⟩
  have hlower : ‖w‖ ≤ K * ‖operator (clip aBCF) w‖ := by
    have h1 : ‖(⟨w, hw_mem⟩ : pkg.decDom.X₁)‖ = ‖w‖ := rfl
    rw [← h1, ← hS_apply]
    exact ContinuousLinearMap.le_opNorm S _
  have hupper : ‖operator (clip aBCF) w‖ < (d + 1 : ℝ) * ε * ‖w‖ := by
    have hmap : operator (clip aBCF) w = ∑ k : Fin (d + 1), c k • operator (clip aBCF) (v k) := by
      simp only [w, map_sum, map_smul]
    rw [hmap]
    have htri : ‖∑ k : Fin (d + 1), c k • operator (clip aBCF) (v k)‖ ≤
        ∑ k : Fin (d + 1), ‖c k‖ * ‖operator (clip aBCF) (v k)‖ := by
      calc
        ‖∑ k : Fin (d + 1), c k • operator (clip aBCF) (v k)‖
          ≤ ∑ k : Fin (d + 1), ‖c k • operator (clip aBCF) (v k)‖ := norm_sum_le _ _
        _ = ∑ k : Fin (d + 1), ‖c k‖ * ‖operator (clip aBCF) (v k)‖ := by
          simp_rw [norm_smul]
    have hstrict : ∑ k : Fin (d + 1), ‖c k‖ * ‖operator (clip aBCF) (v k)‖ <
        ∑ _k : Fin (d + 1), ‖w‖ * ε := by
      apply Finset.sum_lt_sum
      · intro k _
        exact mul_le_mul (hc_le k) (hv_op k).le (norm_nonneg _) (norm_nonneg w)
      · refine ⟨⟨0, Nat.succ_pos d⟩, Finset.mem_univ _, ?_⟩
        calc
          ‖c ⟨0, Nat.succ_pos d⟩‖ * ‖operator (clip aBCF) (v ⟨0, Nat.succ_pos d⟩)‖
            ≤ ‖w‖ * ‖operator (clip aBCF) (v ⟨0, Nat.succ_pos d⟩)‖ := by
              gcongr
              exact hc_le _
          _ < ‖w‖ * ε := mul_lt_mul_of_pos_left (hv_op _) hw_pos
    have hconst : ∑ _k : Fin (d + 1), ‖w‖ * ε = (d + 1 : ℝ) * ε * ‖w‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      ring
    exact (htri.trans_lt hstrict).trans_eq hconst
  have hK_lt : K * ((d + 1 : ℝ) * ε * ‖w‖) < ‖w‖ := by
    have hmul : (d + 1 : ℝ) * ε = 1 / (K + 1) := by
      dsimp only [ε]
      field_simp
    rw [hmul]
    have hfrac : K * (1 / (K + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by linarith)]
      linarith
    have h1 : K * (1 / (K + 1) * ‖w‖) = K * (1 / (K + 1)) * ‖w‖ := by ring
    rw [h1]
    nlinarith
  have hcontra : ‖w‖ < ‖w‖ := by
    by_cases hK0 : K = 0
    · rw [hK0, zero_mul] at hlower
      linarith
    · have hK_pos : 0 < K := lt_of_le_of_ne hK_nonneg (Ne.symm hK0)
      exact hlower.trans_lt ((mul_lt_mul_of_pos_left hupper hK_pos).trans hK_lt)
  exact lt_irrefl _ hcontra

lemma solution_aux :
    ∃ a : BoundedContinuousFunction ℝ ℂ, HasCompactSupport a ∧ IsUnit (operator a) ∧
      ¬ (operator (clip a)).IsFredholm :=
  ⟨aBCF, aBCF_hasCompactSupport, isUnit_operator_aBCF, not_isFredholm_operator_clip_aBCF⟩

end Mo52065Proof

theorem OMA.solution : type_of% @OMA.S_mo_52065.main := Mo52065Proof.solution_aux
