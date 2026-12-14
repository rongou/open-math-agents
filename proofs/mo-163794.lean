import OMAStatements.S_mo_163794
import Mathlib

-- Problem: mo-163794. Example: μ₀ uniform on [0,1], μ₁ uniform on [1,2]. For t ∈ [0,1] the energy of
-- μ_t expands bilinearly into the four cross energies ∫∫(x-y)² dU_a dU_b = (a-b)² + 1/6, giving
-- E(t) = 1/6 + 2t - 2t², so E''(t) = -4 < 0 (in general E'' = -4 |mean μ₀ - mean μ₁|²).

open MeasureTheory Set OMA.S_mo_163794

noncomputable def U (a : ℝ) : Measure ℝ := volume.restrict (Icc a (a + 1))

instance (a : ℝ) : IsProbabilityMeasure (U a) := ⟨by simp [U]⟩

lemma integrable_U (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) ((U a).prod (U b)) := by
  unfold U
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) ^ 2).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

lemma inner_int (b x : ℝ) : ∫ y in Icc b (b + 1), (x - y) ^ 2 = (x - b) ^ 2 - (x - b) + 1 / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [intervalIntegral.integral_comp_sub_left (fun u => u ^ 2)]
  rw [integral_pow]
  ring

lemma I_U (a b : ℝ) : ∫ p, (p.1 - p.2) ^ 2 ∂((U a).prod (U b)) = (a - b) ^ 2 + 1 / 6 := by
  rw [integral_prod _ (integrable_U a b)]
  simp only [U, inner_int]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [intervalIntegral.integral_comp_sub_right (fun u => u ^ 2 - u + 1 / 3)]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, integral_pow, integral_id,
    intervalIntegral.integral_const]
  · simp; ring
  all_goals (apply Continuous.intervalIntegrable; fun_prop)


lemma int_sm (a b : ℝ) (c d : ENNReal) (hc : c ≠ ⊤) (hd : d ≠ ⊤) :
    Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) ((c • U a).prod (d • U b)) := by
  rw [Measure.prod_smul_left, Measure.prod_smul_right]
  exact ((integrable_U a b).smul_measure hd).smul_measure hc

lemma key (a b : ℝ) (c d : ENNReal) :
    ∫ p, (p.1 - p.2) ^ 2 ∂((c • U a).prod (d • U b)) = c.toReal * (d.toReal * ((a - b) ^ 2 + 1 / 6)) := by
  rw [Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure, integral_smul_measure,
    I_U]
  simp [smul_eq_mul]

lemma energy_mix (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    energy (mix (U 0) (U 1) s) = 1 / 6 + 2 * s - 2 * s ^ 2 := by
  unfold energy mix
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add]
  rw [integral_add_measure, integral_add_measure, integral_add_measure, key, key, key, key]
  · rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]
    ring
  all_goals first
    | exact int_sm _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    | exact (int_sm _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).add_measure
        (int_sm _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

lemma deriv_f : deriv (fun s : ℝ => 1 / 6 + 2 * s - 2 * s ^ 2) = fun s => 2 - 4 * s := by
  funext s
  have h := (((hasDerivAt_id' s).const_mul (2 : ℝ)).const_add (1 / 6 : ℝ)).sub
    ((hasDerivAt_pow 2 s).const_mul (2 : ℝ))
  rw [show (fun s : ℝ => 1 / 6 + 2 * s - 2 * s ^ 2) = ((fun x : ℝ => 1 / 6 + 2 * x) - fun y : ℝ => 2 * y ^ 2) from rfl, h.deriv]
  norm_num
  ring

lemma deriv_g (t : ℝ) : deriv (fun s : ℝ => 2 - 4 * s) t = -4 := by
  have h := ((hasDerivAt_id' t).const_mul (4 : ℝ)).const_sub (2 : ℝ)
  rw [h.deriv]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_163794.main := by
  refine ⟨U 0, U 1, inferInstance, inferInstance, Measure.restrict_le_self.absolutelyContinuous,
    Measure.restrict_le_self.absolutelyContinuous, ?_, ?_, ?_⟩
  · exact (continuous_pow 2).continuousOn.integrableOn_compact isCompact_Icc
  · exact (continuous_pow 2).continuousOn.integrableOn_compact isCompact_Icc
  intro t ht
  have hev : (fun s => energy (mix (U 0) (U 1) s)) =ᶠ[nhds t]
      (fun s : ℝ => 1 / 6 + 2 * s - 2 * s ^ 2) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact energy_mix s hs.1.le hs.2.le
  rw [hev.deriv.deriv_eq, deriv_f, deriv_g]
  norm_num

