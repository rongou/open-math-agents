import OMAStatements.S_mo_194231
import Mathlib
-- Credit: @pankajarm
open MeasureTheory FourierTransform Filter Topology
open scoped ContDiff

namespace OMA.X194231

abbrev PL := EuclideanSpace ℝ (Fin 2)

theorem fourier_cont (g : PL → ℂ) (hg : Integrable g) : Continuous (𝓕 g) := by
  have h1 : MemLp g 1 := memLp_one_iff_integrable.2 hg
  rw [← Real.fourierTransform_toLp h1]
  exact (Real.Lp.fourierTransform h1.toLp).continuous

theorem flip_inner : (innerₗ PL).flip = innerₗ PL := by
  ext x y
  simp

theorem self_adj (ψ : SchwartzMap PL ℂ) (g : PL → ℂ) (hg : Integrable g) :
    ∫ x, (𝓕 ψ) x • g x = ∫ x, ψ x • 𝓕 g x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ PL)
    (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner
    ψ.integrable hg
  rw [flip_inner] at this
  exact this

theorem key (g : PL → ℂ) (hg1 : Integrable g) (hg2 : MemLp g 2) :
    (𝓕 (hg2.toLp g) : Lp ℂ 2 (volume : Measure PL)) =ᵐ[volume] 𝓕 g := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (fourier_cont g hg1).locallyIntegrable
  · intro φ hφ hφc
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφc.comp_left rfl
    have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) :=
      Complex.ofRealCLM.contDiff.comp hφ
    let ψ := hg₁.toSchwartzMap hg₂
    have e1 : ∀ h : PL → ℂ, ∫ x, φ x • h x = ∫ x, ψ x • h x := by
      intro h
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [ψ, Complex.real_smul]
    rw [e1, e1]
    have e2 := congrArg (fun T => T ψ)
      (Lp.fourier_toTemperedDistribution_eq (hg2.toLp g))
    rw [← Lp.toTemperedDistribution_apply, ← e2, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    rw [← self_adj ψ g hg1]
    apply integral_congr_ae
    filter_upwards [hg2.coeFn_toLp] with x hx
    rw [hx]

end OMA.X194231

namespace OMA.X194231

theorem integ_ball (f : PL → ℂ) (hf : MemLp f 2) (r : ℝ) :
    Integrable f (volume.restrict (Metric.closedBall (0 : PL) r)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : PL) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  exact (hf.restrict _).integrable (by norm_num)

theorem hasSum_mom (f : PL → ℂ) (hf : MemLp f 2) (r : ℝ) (w : PL) :
    HasSum (fun k : ℕ => ∫ x in Metric.closedBall (0 : PL) r,
        ((-((inner ℝ x w : ℝ) : ℂ) * Complex.I) ^ k / k.factorial) * f x)
      (∫ x in Metric.closedBall (0 : PL) r,
        Complex.exp (-((inner ℝ x w : ℝ) : ℂ) * Complex.I) * f x) := by
  have hfB := integ_ball f hf r
  apply hasSum_integral_of_dominated_convergence
    (fun k x => (|r| * ‖w‖) ^ k / k.factorial * ‖f x‖)
  · intro k
    have : Continuous (fun x : PL => (-((inner ℝ x w : ℝ) : ℂ) * Complex.I) ^ k /
        (k.factorial : ℂ)) := by fun_prop
    exact this.aestronglyMeasurable.mul hfB.aestronglyMeasurable
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [mem_closedBall_zero_iff] at hx
    have h1 : |inner ℝ x w| ≤ |r| * ‖w‖ := by
      calc |inner ℝ x w| ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
        _ ≤ |r| * ‖w‖ := by gcongr; exact hx.trans (le_abs_self r)
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
    gcongr
  · exact Eventually.of_forall fun x => (Real.summable_pow_div_factorial _).mul_right _
  · have : (fun x => ∑' k : ℕ, (|r| * ‖w‖) ^ k / k.factorial * ‖f x‖) =
        fun x => (∑' k : ℕ, (|r| * ‖w‖) ^ k / k.factorial) * ‖f x‖ := by
      funext x; exact tsum_mul_right
    rw [this]
    exact hfB.norm.const_mul _
  · refine Eventually.of_forall fun x => ?_
    have := (NormedSpace.expSeries_div_hasSum_exp (-((inner ℝ x w : ℝ) : ℂ) * Complex.I)).mul_right
      (f x)
    rw [← Complex.exp_eq_exp_ℂ] at this
    exact this

theorem l2sq (h : PL → ℂ) (hh : MemLp h 2) : ‖hh.toLp h‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
  rw [Lp.norm_toLp, hh.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have hX : 0 ≤ ∫ x, ‖h x‖ ^ (2 : ℝ) := integral_nonneg fun x => by positivity
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
  norm_num

theorem gen (f : PL → ℂ) (hf : MemLp f 2) :
    (∀ (n : ℕ) (w : PL), Summable (fun k : ℕ => ∫ x in Metric.closedBall (0 : PL) (n : ℝ),
        ((-((inner ℝ x w : ℝ) : ℂ) * Complex.I) ^ k / k.factorial) * f x)) ∧
    ∃ P : ℕ → Lp ℂ 2 (volume : Measure PL), (∀ n, ∀ᵐ ξ : PL, P n ξ =
      ∑' k : ℕ, ∫ x in Metric.closedBall (0 : PL) (n : ℝ),
        ((-((inner ℝ x ((2 * Real.pi) • ξ) : ℝ) : ℂ) * Complex.I) ^ k / k.factorial) * f x) ∧
    (∀ n : ℕ, ‖P n - 𝓕 (hf.toLp f)‖ ^ 2 =
      ∫ x in (Metric.closedBall (0 : PL) (n : ℝ))ᶜ, ‖f x‖ ^ 2) ∧
    Tendsto P atTop (𝓝 (𝓕 (hf.toLp f))) := by
  have ms : ∀ r : ℝ, MeasurableSet (Metric.closedBall (0 : PL) r) :=
    fun r => measurableSet_closedBall
  have hg2 : ∀ n : ℕ, MemLp ((Metric.closedBall (0 : PL) (n : ℝ)).indicator f) 2 :=
    fun n => hf.indicator (ms n)
  have hg1 : ∀ n : ℕ, Integrable ((Metric.closedBall (0 : PL) (n : ℝ)).indicator f) :=
    fun n => (integrable_indicator_iff (ms n)).2 (integ_ball f hf n)
  have hnorm : ∀ n : ℕ, ‖𝓕 ((hg2 n).toLp _) - 𝓕 (hf.toLp f)‖ ^ 2 =
      ∫ x in (Metric.closedBall (0 : PL) (n : ℝ))ᶜ, ‖f x‖ ^ 2 := by
    intro n
    have e1 : 𝓕 ((hg2 n).toLp _) - 𝓕 (hf.toLp f) = 𝓕 ((hg2 n).toLp _ - hf.toLp f) :=
      (map_sub (Lp.fourierTransformₗᵢ PL ℂ) _ _).symm
    rw [e1, Lp.norm_fourier_eq, ← MemLp.toLp_sub, l2sq, ← integral_indicator (ms n).compl]
    congr 1; funext x
    by_cases hx : x ∈ Metric.closedBall (0 : PL) (n : ℝ)
    · simp [hx]
    · simp [hx]
  refine ⟨fun n w => (hasSum_mom f hf n w).summable,
    fun n => 𝓕 ((hg2 n).toLp _), ?_, hnorm, ?_⟩
  · intro n
    filter_upwards [key _ (hg1 n) (hg2 n)] with ξ hξ
    rw [hξ, (hasSum_mom f hf n _).tsum_eq, Real.fourier_eq', ← integral_indicator (ms n)]
    congr 1; funext x
    by_cases hx : x ∈ Metric.closedBall (0 : PL) (n : ℝ)
    · simp only [Set.indicator_of_mem hx, smul_eq_mul]
      congr 2
      rw [real_inner_smul_right]
      push_cast; ring
    · simp [hx]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hI : Tendsto (fun n : ℕ => ∫ x in (Metric.closedBall (0 : PL) (n : ℝ))ᶜ, ‖f x‖ ^ 2)
        atTop (𝓝 0) := by
      have hint : Integrable (fun x => ‖f x‖ ^ 2) :=
        (memLp_two_iff_integrable_sq_norm hf.1).1 hf
      simp_rw [← integral_indicator (ms _).compl]
      have := tendsto_integral_of_dominated_convergence (μ := volume)
        (F := fun (n : ℕ) x => (Metric.closedBall (0 : PL) (n : ℝ))ᶜ.indicator
          (fun x => ‖f x‖ ^ 2) x) (f := fun _ => (0 : ℝ)) (fun x => ‖f x‖ ^ 2)
        (fun n => (hint.indicator (ms n).compl).aestronglyMeasurable) hint
        (fun n => Eventually.of_forall fun x => by
          by_cases hx : x ∈ (Metric.closedBall (0 : PL) (n : ℝ))ᶜ
          · simp [hx]
          · simp [hx])
        (Eventually.of_forall fun x => by
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
          have : x ∈ Metric.closedBall (0 : PL) (n : ℝ) := by
            rw [mem_closedBall_zero_iff]
            exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
          simp [this])
      simpa using this
    have := (Real.continuous_sqrt.tendsto 0).comp hI
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← hnorm n, Real.sqrt_sq (norm_nonneg _)]

end OMA.X194231

theorem OMA.solution : type_of% @OMA.S_mo_194231.main := by
  intro a b t _ _ _ hf
  exact OMA.X194231.gen _ hf
