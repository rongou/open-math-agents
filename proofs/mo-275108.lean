import OMAStatements.S_mo_275108

open OMA.S_mo_275108
open MeasureTheory
open scoped FourierTransform SchwartzMap

namespace OMA.P_mo_275108

theorem freq_mem (C K : ℝ) (hK : 1 ≤ K) (p : ℝ × ℝ) (hp : p ∈ strip C K) :
    frequency p ∈ slab (C ^ 2 / K) := by
  obtain ⟨h1, h2, h3⟩ := hp
  have e0 : (frequency p) 0 = p.1 := by simp [frequency]
  have e1 : (frequency p) 1 = p.1 ^ 2 + p.2 ^ 2 := by simp [frequency]
  refine ⟨by rw [e0]; exact h1, ?_⟩
  rw [e0, e1]
  have hK0 : 0 < K := by linarith
  have hp2 : 0 ≤ p.2 := h2.1
  have hsq : p.2 ^ 2 ≤ (C / K) ^ 2 := by
    apply pow_le_pow_left₀ hp2 h3.le
  have hle : (C / K) ^ 2 ≤ C ^ 2 / K := by
    rw [div_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg C) hK0
    nlinarith
  constructor <;> nlinarith [sq_nonneg p.2]

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp_ofReal_mul_I]

theorem phase_cont : Continuous phase := by
  unfold phase
  fun_prop

theorem freq_cont : Continuous frequency := by
  unfold frequency
  fun_prop

end OMA.P_mo_275108

open OMA.P_mo_275108 in
theorem OMA.solution : type_of% @OMA.S_mo_275108.main := by
  intro C K y hC hK g hg φ hφ
  unfold extension
  have step1 : ∀ q : Plane, (𝓕 φ) q * ∫ p in strip C K,
      g p * phase (p.2 * y) * phase (inner ℝ q (frequency p)) =
      ∫ p in strip C K, (𝓕 φ) q * (g p * phase (p.2 * y) * phase (inner ℝ q (frequency p))) :=
    fun q => (integral_const_mul _ _).symm
  simp_rw [step1]
  rw [integral_integral_swap]
  · apply setIntegral_eq_zero_of_forall_eq_zero
    intro p hp
    have hre : ∫ q, (𝓕 φ) q * (g p * phase (p.2 * y) * phase (inner ℝ q (frequency p))) =
        g p * phase (p.2 * y) * ∫ q, phase (inner ℝ q (frequency p)) * (𝓕 φ) q := by
      rw [← integral_const_mul]
      congr 1
      ext q
      ring
    have hinv : ∫ q, phase (inner ℝ q (frequency p)) * (𝓕 φ) q = φ (frequency p) := by
      have h : (𝓕⁻ (𝓕 φ) : 𝓢(Plane, ℂ)) (frequency p) = φ (frequency p) := by
        rw [FourierPair.fourierInv_fourier_eq (F := 𝓢(Plane, ℂ)) φ]
      rw [← h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      rfl
    rw [hre, hinv, hφ _ (freq_mem C K hK p hp), mul_zero]
  · have hF : Integrable (fun q : Plane => (𝓕 φ) q) := (𝓕 φ).integrable
    have hbase : Integrable (fun z : Plane × (ℝ × ℝ) => (𝓕 φ) z.1 * g z.2)
        ((volume : Measure Plane).prod (volume.restrict (strip C K))) :=
      hF.mul_prod hg
    refine hbase.mono ?_ ?_
    · have hc : Continuous (fun z : Plane × (ℝ × ℝ) => phase (inner ℝ z.1 (frequency z.2))) := by
        have := phase_cont
        have := freq_cont
        fun_prop
      have hm : AEStronglyMeasurable (fun z : Plane × (ℝ × ℝ) =>
          (𝓕 φ) z.1 * (g z.2 * phase (z.2.2 * y) * phase (inner ℝ z.1 (frequency z.2))))
          ((volume : Measure Plane).prod (volume.restrict (strip C K))) := by
        have hc2 : Continuous (fun z : Plane × (ℝ × ℝ) => phase (z.2.2 * y)) := by
          have := phase_cont
          fun_prop
        exact hF.aestronglyMeasurable.comp_fst.mul
          ((hg.aestronglyMeasurable.comp_snd.mul hc2.aestronglyMeasurable).mul hc.aestronglyMeasurable)
      exact hm
    · refine Filter.Eventually.of_forall (fun z => ?_)
      show ‖(𝓕 φ) z.1 * (g z.2 * phase (z.2.2 * y) * phase (inner ℝ z.1 (frequency z.2)))‖ ≤
        ‖(𝓕 φ) z.1 * g z.2‖
      rw [norm_mul, norm_mul, norm_mul, norm_mul, phase_norm, phase_norm, mul_one, mul_one]
