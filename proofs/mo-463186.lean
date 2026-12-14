import OMAStatements.S_mo_463186
import Mathlib

namespace OMA.Mo463186Proof

open MeasureTheory
open OMA.S_mo_463186

theorem withDensity_ac {α : Type*} [MeasurableSpace α] (ρ : Measure α) (f : α → ENNReal) :
    ρ.withDensity f ≪ ρ :=
  Measure.AbsolutelyContinuous.mk fun s hs hs0 => by
    rw [withDensity_apply _ hs, setLIntegral_measure_zero s f hs0]

theorem two_point_prob {E : Type*} [MeasurableSpace E] (v0 v1 : E) (p0 p1 : ENNReal)
    (hp : p0 + p1 = 1) :
    IsProbabilityMeasure (p0 • Measure.dirac v0 + p1 • Measure.dirac v1) :=
  ⟨by simp [hp]⟩

theorem integral_two_point {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (v0 v1 : E) (p0 p1 : ENNReal) (hp0 : p0 ≠ ⊤) (hp1 : p1 ≠ ⊤) (h : E → ℝ) :
    ∫ y, h y ∂(p0 • Measure.dirac v0 + p1 • Measure.dirac v1) =
      p0.toReal * h v0 + p1.toReal * h v1 := by
  have hi0 : Integrable h (p0 • Measure.dirac v0) :=
    (integrable_dirac (a := v0) (by simp)).smul_measure hp0
  have hi1 : Integrable h (p1 • Measure.dirac v1) :=
    (integrable_dirac (a := v1) (by simp)).smul_measure hp1
  rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]

theorem renyiDiv_withDensity_eq {α : Type*} [MeasurableSpace α] (ρ : Measure α) [SigmaFinite ρ]
    (a : ℝ) (f : α → ENNReal) (hf : Measurable f) :
    renyiDiv a (ρ.withDensity f) ρ =
      (a - 1)⁻¹ * Real.log (∫ x, (f x).toReal ^ a ∂ρ) := by
  rw [renyiDiv]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity ρ hf] with x hx
  rw [hx]

theorem case_lt_one (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (d : ℕ) (hd : 0 < d) :
    ¬ ∃ c : ℝ, ∀ (n : ℕ), 0 < n →
      ∀ (ν : Fin n → Measure (Fin d → ℝ)) (μ : Measure (Fin n → Fin d → ℝ)),
        (∀ i, IsProbabilityMeasure (ν i)) →
        IsProbabilityMeasure μ →
        μ ≪ Measure.pi ν →
        (∀ i, μ.map (fun x => x i) ≪ ν i) →
        ∑ i : Fin n, renyiDiv a (μ.map (fun x => x i)) (ν i) ≤
          c * renyiDiv a μ (Measure.pi ν) := by
  rintro ⟨c, hc⟩
  classical
  let E := Fin d → ℝ
  let v0 : E := fun _ => 0
  let v1 : E := fun _ => 1
  have hv01 : v0 ≠ v1 := by
    intro h
    have h0 := congr_fun h ⟨0, hd⟩
    norm_num [v0, v1] at h0
  let ν0 : Measure E := (1 / 2 : ENNReal) • Measure.dirac v0 + (1 / 2 : ENNReal) • Measure.dirac v1
  have hν0_prob : IsProbabilityMeasure ν0 := by
    refine two_point_prob v0 v1 (1 / 2) (1 / 2) ?_
    simpa using ENNReal.add_halves 1
  have hν0_v1 : ν0 {v1} = (1 / 2 : ENNReal) := by
    have h01 : v1 ∉ ({v0} : Set E) := by simp [hv01.symm]
    simp [ν0, Measure.dirac_apply' _ (MeasurableSet.singleton v1), hv01.symm]
  let g : E → ENNReal := fun y => if y = v1 then (3 / 2 : ENNReal) else (1 / 2 : ENNReal)
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_eq measurable_const measurable_const
  let K_int : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ a
  have hK_lt : K_int < 1 := by
    have hsc := Real.strictConcaveOn_rpow ha0 ha1
    have h1 := hsc.2 (by norm_num : (1 / 2 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (3 / 2 : ℝ) ∈ Set.Ici 0) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at h1
    have hsum : (1 / 2 : ℝ) * (1 / 2 : ℝ) + (1 / 2 : ℝ) * (3 / 2 : ℝ) = 1 := by norm_num
    rw [hsum, Real.one_rpow] at h1
    exact h1
  have hK_pos : 0 < K_int := by positivity
  let K_a : ℝ := (a - 1)⁻¹ * Real.log K_int
  have hKa_pos : 0 < K_a := by
    have hlog : Real.log K_int < 0 := Real.log_neg hK_pos hK_lt
    have ha_neg : (a - 1)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    exact mul_pos_of_neg_of_neg ha_neg hlog
  let U_a : ℝ := (1 - a)⁻¹ * (a + 1) * Real.log 2
  have hUa_nonneg : 0 ≤ U_a := by
    have h1 : 0 < (1 - a)⁻¹ := inv_pos.mpr (by linarith)
    have h2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    positivity
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (max c 0 * U_a / K_a) 1)
  have hn1 : 0 < n := by
    have : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn_gt
    exact_mod_cast (by linarith : (0 : ℝ) < n)
  let ν : Fin n → Measure E := fun _ => ν0
  let w : Fin n → E := fun _ => v1
  let f : (Fin n → E) → ENNReal :=
    fun x => if x = w then (1 / 2 : ENNReal) + (1 / 2 : ENNReal) * (2 : ENNReal) ^ n else (1 / 2 : ENNReal)
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_eq measurable_const measurable_const
  have hf_split : ∀ x, f x = (1 / 2 : ENNReal) + ({w} : Set (Fin n → E)).indicator
      (fun _ => (1 / 2 : ENNReal) * (2 : ENNReal) ^ n) x := by
    intro x
    by_cases hx : x = w <;> simp [f, hx]
  have hpi_w : (Measure.pi ν) {w} = (1 / 2 : ENNReal) ^ n := by
    rw [Measure.pi_singleton]
    simp [ν, w, hν0_v1]
  have hf_int_univ : ∫⁻ x, f x ∂(Measure.pi ν) = 1 := by
    have hfun : f = fun x => (1 / 2 : ENNReal) + ({w} : Set (Fin n → E)).indicator
        (fun _ => (1 / 2 : ENNReal) * (2 : ENNReal) ^ n) x := funext hf_split
    rw [hfun, lintegral_add_left measurable_const,
      lintegral_indicator (MeasurableSet.singleton w), setLIntegral_const, hpi_w]
    simp only [lintegral_const, measure_univ, mul_one]
    have hpow : (2 : ENNReal) ^ n * (1 / 2 : ENNReal) ^ n = 1 := by
      rw [← mul_pow]
      have h2 : (2 : ENNReal) * (1 / 2 : ENNReal) = 1 := by
        rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      rw [h2, one_pow]
    rw [mul_assoc, hpow, mul_one]
    simpa using ENNReal.add_halves 1
  let μ : Measure (Fin n → E) := (Measure.pi ν).withDensity f
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hf_int_univ⟩
  have hμ_ac : μ ≪ Measure.pi ν := withDensity_ac _ _
  have hμ_marg : ∀ i : Fin n, μ.map (fun x => x i) = ν0.withDensity g := by
    intro i
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply i) hs,
      withDensity_apply _ ((measurable_pi_apply i) hs),
      withDensity_apply _ hs]
    have hfun : f = fun x => (1 / 2 : ENNReal) + ({w} : Set (Fin n → E)).indicator
        (fun _ => (1 / 2 : ENNReal) * (2 : ENNReal) ^ n) x := funext hf_split
    rw [hfun, lintegral_add_left measurable_const, setLIntegral_const,
      (measurePreserving_eval ν i).measure_preimage hs.nullMeasurableSet]
    have hset : (fun x : Fin n → E => x i) ⁻¹' s = {x | x i ∈ s} := rfl
    have hind : ∫⁻ a in (fun x : Fin n → E => x i) ⁻¹' s,
        ({w} : Set (Fin n → E)).indicator (fun _ => (1 / 2 : ENNReal) * (2 : ENNReal) ^ n) a
          ∂(Measure.pi ν) =
        if v1 ∈ s then (1 / 2 : ENNReal) else 0 := by
      rw [← lintegral_indicator ((measurable_pi_apply i) hs),
        Set.indicator_indicator, Set.inter_comm]
      by_cases hvs : v1 ∈ s
      · rw [if_pos hvs]
        have hsub : ({w} : Set (Fin n → E)) ∩ (fun x => x i) ⁻¹' s = {w} := by
          ext x; simp [w, hvs]
        rw [hsub, lintegral_indicator (MeasurableSet.singleton w), setLIntegral_const, hpi_w,
          mul_assoc]
        have hpow : (2 : ENNReal) ^ n * (1 / 2 : ENNReal) ^ n = 1 := by
          rw [← mul_pow, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
        rw [hpow, mul_one]
      · rw [if_neg hvs]
        have hsub : ({w} : Set (Fin n → E)) ∩ (fun x => x i) ⁻¹' s = ∅ := by
          ext x; simp [w, hvs]
        rw [hsub, Set.indicator_empty, lintegral_zero]
    have hg_split : ∀ y, g y = (1 / 2 : ENNReal) + ({v1} : Set E).indicator (fun _ => (1 : ENNReal)) y := by
      intro y
      by_cases hy : y = v1
      · simp only [g, hy, ↓reduceIte, Set.indicator_of_mem (Set.mem_singleton _)]
        have h3 : (3 : ENNReal) = 1 + 2 := by norm_num
        rw [h3, div_eq_mul_inv, add_mul, one_mul,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_div]
      · simp [g, hy]
    have hgfun : g = fun y => (1 / 2 : ENNReal) + ({v1} : Set E).indicator (fun _ => (1 : ENNReal)) y :=
      funext hg_split
    rw [hind, hgfun, lintegral_add_left measurable_const, setLIntegral_const,
      ← lintegral_indicator hs, Set.indicator_indicator, Set.inter_comm]
    by_cases hvs : v1 ∈ s
    · rw [if_pos hvs]
      have hsub : ({v1} : Set E) ∩ s = {v1} := by ext y; simp [hvs]
      rw [hsub, lintegral_indicator (MeasurableSet.singleton v1), setLIntegral_const, one_mul,
        hν0_v1]
    · rw [if_neg hvs]
      have hsub : ({v1} : Set E) ∩ s = ∅ := by ext y; simp [hvs]
      rw [hsub, Set.indicator_empty, lintegral_zero]
  have hmarg_div : ∀ i : Fin n, renyiDiv a (μ.map (fun x => x i)) (ν i) = K_a := by
    intro i
    change renyiDiv a (μ.map (fun x => x i)) ν0 = K_a
    rw [hμ_marg i, renyiDiv_withDensity_eq ν0 a g hg_meas]
    have hint : ∫ y, (g y).toReal ^ a ∂ν0 = K_int := by
      rw [integral_two_point v0 v1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
      have hg0 : (g v0).toReal = (1 / 2 : ℝ) := by
        simp [g, hv01]
      have hg1 : (g v1).toReal = (3 / 2 : ℝ) := by
        simp [g]
      rw [hg0, hg1]
      simp [K_int]
    rw [hint]
  have hf_toReal : ∀ x, (f x).toReal =
      if x = w then (1 / 2 : ℝ) + (1 / 2 : ℝ) * (2 : ℝ) ^ n else (1 / 2 : ℝ) := by
    intro x
    by_cases hx : x = w
    · simp only [f, hx, ↓reduceIte]
      rw [ENNReal.toReal_add (by norm_num)
        (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by norm_num))), ENNReal.toReal_mul]
      norm_num
    · simp [f, hx]
  have hjoint_ge0 : 0 ≤ renyiDiv a μ (Measure.pi ν) := by
    rw [show μ = (Measure.pi ν).withDensity f from rfl,
      renyiDiv_withDensity_eq (Measure.pi ν) a f hf_meas]
    have ha_neg : (a - 1)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    refine mul_nonneg_of_nonpos_of_nonpos ha_neg.le ?_
    refine Real.log_nonpos ?_ ?_
    · have hpos : ∀ x, 0 ≤ (f x).toReal ^ a := fun x => Real.rpow_nonneg ENNReal.toReal_nonneg a
      exact integral_nonneg hpos
    · have hle : ∀ x, (f x).toReal ^ a ≤ a * (f x).toReal + (1 - a) := by
        intro x
        have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := a) (w₂ := 1 - a)
          (p₁ := (f x).toReal) (p₂ := 1) ha0.le (by linarith) ENNReal.toReal_nonneg zero_le_one
          (by ring)
        simpa [Real.one_rpow] using hgm
      have hf_int_real : Integrable (fun x => (f x).toReal) (Measure.pi ν) := by
        have hfn : (fun x => (f x).toReal) = fun x =>
            (1 / 2 : ℝ) + ({w} : Set (Fin n → E)).indicator
              (fun _ => (1 / 2 : ℝ) * (2 : ℝ) ^ n) x := by
          ext x
          rw [hf_toReal x]
          by_cases hx : x = w <;> simp [hx]
        rw [hfn]
        exact (integrable_const _).add ((integrable_const _).indicator (MeasurableSet.singleton w))
      have hpow_int : Integrable (fun x => (f x).toReal ^ a) (Measure.pi ν) := by
        have hfn : (fun x => (f x).toReal ^ a) = fun x =>
            (1 / 2 : ℝ) ^ a + ({w} : Set (Fin n → E)).indicator
              (fun _ => ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (2 : ℝ) ^ n) ^ a - (1 / 2 : ℝ) ^ a) x := by
          ext x
          rw [hf_toReal x]
          by_cases hx : x = w <;> simp [hx]
        rw [hfn]
        exact (integrable_const _).add ((integrable_const _).indicator (MeasurableSet.singleton w))
      have hrhs_int : Integrable (fun x => a * (f x).toReal + (1 - a)) (Measure.pi ν) :=
        (hf_int_real.const_mul a).add (integrable_const _)
      have hmono := integral_mono_ae hpow_int hrhs_int (Filter.Eventually.of_forall hle)
      have h1 : ∫ x, (f x).toReal ∂(Measure.pi ν) = 1 := by
        have hfn : (fun x => (f x).toReal) = fun x =>
            (1 / 2 : ℝ) + ({w} : Set (Fin n → E)).indicator
              (fun _ => (1 / 2 : ℝ) * (2 : ℝ) ^ n) x := by
          ext x
          rw [hf_toReal x]
          by_cases hx : x = w <;> simp [hx]
        rw [hfn, integral_add (integrable_const _)
          ((integrable_const _).indicator (MeasurableSet.singleton w)),
          integral_const, smul_eq_mul]
        dsimp only [Measure.real]
        rw [measure_univ, ENNReal.toReal_one, one_mul,
          integral_indicator (MeasurableSet.singleton w), setIntegral_const]
        dsimp only [Measure.real]
        rw [hpi_w]
        simp only [smul_eq_mul, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one,
          ENNReal.toReal_ofNat]
        have h2p : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
          rw [← mul_pow]; norm_num
        linarith [show (1 / 2 : ℝ) * (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 / 2 by
          rw [mul_assoc, h2p, mul_one]]
      rw [integral_add (hf_int_real.const_mul a) (integrable_const _),
        integral_const_mul, h1, integral_const, smul_eq_mul] at hmono
      dsimp only [Measure.real] at hmono
      rw [measure_univ, ENNReal.toReal_one, one_mul] at hmono
      linarith
  have hjoint_le : renyiDiv a μ (Measure.pi ν) ≤ U_a := by
    rw [show μ = (Measure.pi ν).withDensity f from rfl,
      renyiDiv_withDensity_eq (Measure.pi ν) a f hf_meas]
    have hge : (1 / 2 : ℝ) ^ (a + 1) ≤ ∫ x, (f x).toReal ^ a ∂(Measure.pi ν) := by
      have hfn : (fun x => (f x).toReal ^ a) = fun x =>
          (1 / 2 : ℝ) ^ a + ({w} : Set (Fin n → E)).indicator
            (fun _ => ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (2 : ℝ) ^ n) ^ a - (1 / 2 : ℝ) ^ a) x := by
        ext x
        rw [hf_toReal x]
        by_cases hx : x = w <;> simp [hx]
      rw [hfn, integral_add (integrable_const _)
        ((integrable_const _).indicator (MeasurableSet.singleton w)),
        integral_const, smul_eq_mul]
      dsimp only [Measure.real]
      rw [measure_univ, ENNReal.toReal_one, one_mul,
        integral_indicator (MeasurableSet.singleton w), setIntegral_const]
      dsimp only [Measure.real]
      rw [hpi_w]
      simp only [smul_eq_mul, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat]
      have hhalf : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
        calc
          (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hn1
          _ = 1 / 2 := pow_one _
      have hdiff_ge : (1 / 2 : ℝ) ^ a * (1 - (1 / 2 : ℝ) ^ n) ≤
          (1 / 2 : ℝ) ^ a + (((1 / 2 : ℝ) + (1 / 2 : ℝ) * (2 : ℝ) ^ n) ^ a - (1 / 2 : ℝ) ^ a) *
            (1 / 2 : ℝ) ^ n := by
        have hterm2 : 0 ≤ ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (2 : ℝ) ^ n) ^ a * (1 / 2 : ℝ) ^ n := by
          positivity
        linarith
      have hpow_eq : (1 / 2 : ℝ) ^ (a + 1) = (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
      have h1 : (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ a * (1 - (1 / 2 : ℝ) ^ n) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have ha_neg : (a - 1)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    have hlog : Real.log ((1 / 2 : ℝ) ^ (a + 1)) ≤ Real.log (∫ x, (f x).toReal ^ a ∂(Measure.pi ν)) :=
      Real.log_le_log (by positivity) hge
    have hlog_eq : (a - 1)⁻¹ * Real.log ((1 / 2 : ℝ) ^ (a + 1)) = U_a := by
      rw [Real.log_rpow (by norm_num), show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have h1 : (a - 1)⁻¹ = -((1 - a)⁻¹) := by
        rw [← inv_neg]; congr 1; ring
      rw [h1]
      dsimp only [U_a]
      ring
    calc
      (a - 1)⁻¹ * Real.log (∫ x, (f x).toReal ^ a ∂(Measure.pi ν)) ≤
          (a - 1)⁻¹ * Real.log ((1 / 2 : ℝ) ^ (a + 1)) :=
        mul_le_mul_of_nonpos_left hlog ha_neg.le
      _ = U_a := hlog_eq
  have hhc := hc n hn1 ν μ (fun _ => hν0_prob) hμ_prob hμ_ac (fun i => by
    rw [hμ_marg i]
    exact withDensity_ac _ _)
  rw [Finset.sum_congr rfl (fun i _ => hmarg_div i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hhc
  have hcu : c * renyiDiv a μ (Measure.pi ν) ≤ max c 0 * U_a := by
    calc
      c * renyiDiv a μ (Measure.pi ν) ≤ max c 0 * renyiDiv a μ (Measure.pi ν) :=
        mul_le_mul_of_nonneg_right (le_max_left c 0) hjoint_ge0
      _ ≤ max c 0 * U_a := mul_le_mul_of_nonneg_left hjoint_le (le_max_right c 0)
  have hgt : max c 0 * U_a < (n : ℝ) * K_a := by
    have h1 := lt_of_le_of_lt (le_max_left _ _) hn_gt
    exact (div_lt_iff₀ hKa_pos).mp h1
  linarith

theorem two_mul_le_two_pow : ∀ M : ℕ, 2 ≤ M → 2 * M ≤ 2 ^ M
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by norm_num
  | M + 3, _ => by
    have ih := two_mul_le_two_pow (M + 2) (by omega)
    have h2 : 2 ≤ 2 ^ (M + 2) := by
      calc
        2 ≤ 2 * (M + 2) := by omega
        _ ≤ 2 ^ (M + 2) := ih
    rw [pow_succ']
    omega

theorem case_gt_one (a : ℝ) (ha1 : 1 < a) (d : ℕ) (hd : 0 < d) :
    ¬ ∃ c : ℝ, ∀ (n : ℕ), 0 < n →
      ∀ (ν : Fin n → Measure (Fin d → ℝ)) (μ : Measure (Fin n → Fin d → ℝ)),
        (∀ i, IsProbabilityMeasure (ν i)) →
        IsProbabilityMeasure μ →
        μ ≪ Measure.pi ν →
        (∀ i, μ.map (fun x => x i) ≪ ν i) →
        ∑ i : Fin n, renyiDiv a (μ.map (fun x => x i)) (ν i) ≤
          c * renyiDiv a μ (Measure.pi ν) := by
  rintro ⟨c, hc⟩
  classical
  let E := Fin d → ℝ
  let v0 : E := fun _ => 0
  let v1 : E := fun _ => 1
  have hv01 : v0 ≠ v1 := by
    intro h
    have h0 := congr_fun h ⟨0, hd⟩
    norm_num [v0, v1] at h0
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (2 * c) 2)
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn_gt
    exact_mod_cast (by linarith : (1 : ℝ) < n)
  have hn1 : 0 < n := by omega
  let C_n : ℝ := (a / (a - 1)) * Real.log (n : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (n : ℝ) (2 * C_n / Real.log 2))
  have hMn : n ≤ M := by
    have : (n : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM_gt
    exact_mod_cast this.le
  have hM2 : 2 ≤ M := le_trans hn2 hMn
  have hCn_le : C_n ≤ (1 / 2 : ℝ) * (M : ℝ) * Real.log 2 := by
    have h1 := lt_of_le_of_lt (le_max_right _ _) hM_gt
    have h2 : 2 * C_n < (M : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp h1
    linarith
  let δ : ENNReal := (1 / 2 : ENNReal) ^ M
  have hδ_lt : δ < 1 := by
    dsimp only [δ]
    have h1 : (1 / 2 : ENNReal) ^ M ≤ (1 / 2 : ENNReal) ^ 1 :=
      pow_le_pow_right_of_le_one' (by norm_num) (by omega)
    rw [pow_one] at h1
    exact lt_of_le_of_lt h1 (by norm_num)
  have hδ_pos : 0 < δ := ENNReal.pow_pos (by norm_num) M
  have hδ_ne_top : δ ≠ ⊤ := hδ_lt.ne_top
  have h1δ_ne_top : (1 - δ) ≠ ⊤ := (lt_of_le_of_lt tsub_le_self (by norm_num : (1 : ENNReal) < ⊤)).ne
  let ν0 : Measure E := (1 - δ) • Measure.dirac v0 + δ • Measure.dirac v1
  have hν0_prob : IsProbabilityMeasure ν0 := by
    refine two_point_prob v0 v1 (1 - δ) δ ?_
    exact tsub_add_cancel_of_le hδ_lt.le
  have hν0_v0 : ν0 {v0} = 1 - δ := by
    simp [ν0, Measure.dirac_apply' _ (MeasurableSet.singleton v0), hv01]
  have hν0_v1 : ν0 {v1} = δ := by
    simp [ν0, Measure.dirac_apply' _ (MeasurableSet.singleton v1), hv01.symm]
  let ν : Fin n → Measure E := fun _ => ν0
  let e : Fin n → (Fin n → E) := fun j k => if k = j then v1 else v0
  have he_inj : Function.Injective e := by
    intro j1 j2 h
    by_contra hne
    have h1 := congr_fun h j1
    simp [e, hne, hv01.symm] at h1
  let p_joint : ENNReal := (1 - δ) ^ (n - 1) * δ
  have hpj_pos : 0 < p_joint := by
    dsimp only [p_joint]
    have h1 : 0 < 1 - δ := tsub_pos_of_lt hδ_lt
    positivity
  have hpj_ne_top : p_joint ≠ ⊤ := by
    dsimp only [p_joint]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top h1δ_ne_top) hδ_ne_top
  have hpi_e : ∀ j : Fin n, (Measure.pi ν) {e j} = p_joint := by
    intro j
    rw [Measure.pi_singleton]
    have hprod : (∏ i : Fin n, ν i {e j i}) =
        (ν0 {v1}) * ∏ i ∈ Finset.univ.erase j, ν0 {v0} := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ν i {e j i}) (Finset.mem_univ j)]
      congr 1
      · simp [ν, e]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [ν, e, hne]
    rw [hprod, hν0_v1, hν0_v0, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, mul_comm]
  let f : (Fin n → E) → ENNReal :=
    fun x => ∑ j : Fin n, ({e j} : Set (Fin n → E)).indicator (fun _ => (1 / (n : ENNReal)) / p_joint) x
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.indicator (MeasurableSet.singleton (e j))
  have hf_int_univ : ∫⁻ x, f x ∂(Measure.pi ν) = 1 := by
    dsimp only [f]
    rw [lintegral_finsetSum Finset.univ fun j _ =>
      measurable_const.indicator (MeasurableSet.singleton (e j))]
    have hterm : ∀ j : Fin n,
        ∫⁻ x, ({e j} : Set (Fin n → E)).indicator (fun _ => (1 / (n : ENNReal)) / p_joint) x
            ∂(Measure.pi ν) =
          1 / (n : ENNReal) := by
      intro j
      rw [lintegral_indicator (MeasurableSet.singleton (e j)), setLIntegral_const, hpi_e j,
        ENNReal.div_mul_cancel hpj_pos.ne' hpj_ne_top]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div, ENNReal.mul_inv_cancel (by exact_mod_cast hn1.ne') (ENNReal.natCast_ne_top n)]
  let μ : Measure (Fin n → E) := (Measure.pi ν).withDensity f
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hf_int_univ⟩
  have hμ_ac : μ ≪ Measure.pi ν := withDensity_ac _ _
  let g : E → ENNReal := fun y =>
    ({v0} : Set E).indicator (fun _ => (((n - 1 : ℕ) : ENNReal) / (n : ENNReal)) / (1 - δ)) y +
      ({v1} : Set E).indicator (fun _ => (1 / (n : ENNReal)) / δ) y
  have hg_meas : Measurable g :=
    (measurable_const.indicator (MeasurableSet.singleton v0)).add
      (measurable_const.indicator (MeasurableSet.singleton v1))
  have hμ_marg : ∀ i : Fin n, μ.map (fun x => x i) = ν0.withDensity g := by
    intro i
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply i) hs,
      withDensity_apply _ ((measurable_pi_apply i) hs),
      withDensity_apply _ hs]
    have hL :
        ∫⁻ x in (fun x : Fin n → E => x i) ⁻¹' s, f x ∂(Measure.pi ν) =
          (if v0 ∈ s then (((n - 1 : ℕ) : ENNReal) / (n : ENNReal)) else 0) +
            (if v1 ∈ s then (1 / (n : ENNReal)) else 0) := by
      dsimp only [f]
      rw [← lintegral_indicator ((measurable_pi_apply i) hs)]
      have hsum :
          (fun x => ((fun x : Fin n → E => x i) ⁻¹' s).indicator
              (fun x => ∑ j : Fin n,
                ({e j} : Set (Fin n → E)).indicator (fun _ => (1 / (n : ENNReal)) / p_joint) x) x) =
            fun x => ∑ j : Fin n,
              (((fun x : Fin n → E => x i) ⁻¹' s) ∩ {e j}).indicator
                (fun _ => (1 / (n : ENNReal)) / p_joint) x := by
        ext x
        by_cases hx : x ∈ (fun x : Fin n → E => x i) ⁻¹' s
        · rw [Set.indicator_of_mem hx]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : x = e j
          · subst hj; simp [hx]
          · simp [hj]
        · rw [Set.indicator_of_notMem hx]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Set.indicator_of_notMem (fun h => hx h.1)]
      rw [hsum, lintegral_finsetSum Finset.univ fun j _ =>
        measurable_const.indicator (((measurable_pi_apply i) hs).inter (MeasurableSet.singleton (e j)))]
      have hterm : ∀ j : Fin n,
          ∫⁻ x, (((fun x : Fin n → E => x i) ⁻¹' s) ∩ {e j}).indicator
              (fun _ => (1 / (n : ENNReal)) / p_joint) x ∂(Measure.pi ν) =
            if e j i ∈ s then 1 / (n : ENNReal) else 0 := by
        intro j
        by_cases hjs : e j i ∈ s
        · rw [if_pos hjs]
          have hsub : ((fun x : Fin n → E => x i) ⁻¹' s) ∩ {e j} = {e j} := by
            ext x; simp [hjs]
          rw [hsub, lintegral_indicator (MeasurableSet.singleton (e j)), setLIntegral_const,
            hpi_e j, ENNReal.div_mul_cancel hpj_pos.ne' hpj_ne_top]
        · rw [if_neg hjs]
          have hsub : ((fun x : Fin n → E => x i) ⁻¹' s) ∩ {e j} = ∅ := by
            ext x; simp [hjs]
          rw [hsub, Set.indicator_empty, lintegral_zero]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ (fun j => if e j i ∈ s then (1 / (n : ENNReal)) else 0)
        (Finset.mem_univ i)]
      have hi1 : e i i = v1 := by simp [e]
      have hi0 : ∀ j ∈ Finset.univ.erase i, e j i = v0 := by
        intro j hj
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [e, hne]
      rw [hi1, add_comm]
      congr 1
      have hsum0 :
          ∑ j ∈ Finset.univ.erase i, (if e j i ∈ s then (1 / (n : ENNReal)) else 0) =
            ∑ _j ∈ Finset.univ.erase i, (if v0 ∈ s then (1 / (n : ENNReal)) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hi0 j hj]
      rw [hsum0, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases hvs : v0 ∈ s
      · rw [if_pos hvs, if_pos hvs, mul_one_div]
      · rw [if_neg hvs, if_neg hvs, mul_zero]
    have hR :
        ∫⁻ y in s, g y ∂ν0 =
          (if v0 ∈ s then (((n - 1 : ℕ) : ENNReal) / (n : ENNReal)) else 0) +
            (if v1 ∈ s then (1 / (n : ENNReal)) else 0) := by
      dsimp only [g]
      rw [lintegral_add_left (measurable_const.indicator (MeasurableSet.singleton v0)),
        ← lintegral_indicator hs, ← lintegral_indicator hs,
        Set.indicator_indicator, Set.indicator_indicator]
      congr 1
      · by_cases hvs : v0 ∈ s
        · rw [if_pos hvs]
          have hsub : s ∩ {v0} = {v0} := by ext y; simp [hvs]
          rw [hsub, lintegral_indicator (MeasurableSet.singleton v0), setLIntegral_const, hν0_v0,
            ENNReal.div_mul_cancel (tsub_pos_of_lt hδ_lt).ne' h1δ_ne_top]
        · rw [if_neg hvs]
          have hsub : s ∩ {v0} = ∅ := by ext y; simp [hvs]
          rw [hsub, Set.indicator_empty, lintegral_zero]
      · by_cases hvs : v1 ∈ s
        · rw [if_pos hvs]
          have hsub : s ∩ {v1} = {v1} := by ext y; simp [hvs]
          rw [hsub, lintegral_indicator (MeasurableSet.singleton v1), setLIntegral_const, hν0_v1,
            ENNReal.div_mul_cancel hδ_pos.ne' hδ_ne_top]
        · rw [if_neg hvs]
          have hsub : s ∩ {v1} = ∅ := by ext y; simp [hvs]
          rw [hsub, Set.indicator_empty, lintegral_zero]
    rw [hL, hR]
  have hδR_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ_pos.ne' hδ_ne_top
  have hδR_eq : δ.toReal = (1 / 2 : ℝ) ^ M := by
    simp [δ]
  have hpjR_ge : δ.toReal ≤ (n : ℝ) * p_joint.toReal := by
    have h1d : (1 - δ).toReal = 1 - δ.toReal := ENNReal.toReal_sub_of_le hδ_lt.le (by norm_num)
    have hbern : 1 - ((n - 1 : ℕ) : ℝ) * δ.toReal ≤ (1 - δ.toReal) ^ (n - 1) := by
      have hle : (-2 : ℝ) ≤ -δ.toReal := by
        have : δ.toReal ≤ 1 := by
          rw [hδR_eq]
          exact pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hb := one_add_mul_le_pow hle (n - 1)
      rw [show (1 : ℝ) + -δ.toReal = 1 - δ.toReal by ring] at hb
      linarith
    have h2M : 2 * M ≤ 2 ^ M := two_mul_le_two_pow M hM2
    have hnm_le : ((n - 1 : ℕ) : ℝ) * δ.toReal ≤ 1 / 2 := by
      rw [hδR_eq, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h1 : 2 * (n - 1 : ℕ) ≤ 2 ^ M := by omega
      have h2 : (2 : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    have hhalf : (1 / 2 : ℝ) ≤ (1 - δ.toReal) ^ (n - 1) := by linarith
    have hpj_eq : p_joint.toReal = (1 - δ.toReal) ^ (n - 1) * δ.toReal := by
      dsimp only [p_joint]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, h1d]
    rw [hpj_eq]
    calc
      δ.toReal = 2 * (1 / 2 : ℝ) * δ.toReal := by ring
      _ ≤ (n : ℝ) * (1 - δ.toReal) ^ (n - 1) * δ.toReal := by
        refine mul_le_mul_of_nonneg_right ?_ hδR_pos.le
        exact mul_le_mul (by exact_mod_cast hn2) hhalf (by norm_num) (by positivity)
      _ = (n : ℝ) * ((1 - δ.toReal) ^ (n - 1) * δ.toReal) := by ring
  have hjoint_le : renyiDiv a μ (Measure.pi ν) ≤ (M : ℝ) * Real.log 2 := by
    rw [show μ = (Measure.pi ν).withDensity f from rfl,
      renyiDiv_withDensity_eq (Measure.pi ν) a f hf_meas]
    have hpjR_pos : 0 < p_joint.toReal := ENNReal.toReal_pos hpj_pos.ne' hpj_ne_top
    have hf_pow : ∀ x, (f x).toReal ^ a =
        ∑ j : Fin n, ({e j} : Set (Fin n → E)).indicator
          (fun _ => ((1 / (n : ℝ)) / p_joint.toReal) ^ a) x := by
      intro x
      by_cases hx : ∃ j0 : Fin n, x = e j0
      · obtain ⟨j0, rfl⟩ := hx
        have hfx : f (e j0) = (1 / (n : ENNReal)) / p_joint := by
          dsimp only [f]
          rw [Finset.sum_eq_single j0]
          · simp
          · intro j _ hjne
            have hne : e j0 ≠ e j := fun h => hjne (he_inj h).symm
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ j0) hmem
        have hrhs :
            (∑ j : Fin n, ({e j} : Set (Fin n → E)).indicator
                (fun _ => ((1 / (n : ℝ)) / p_joint.toReal) ^ a) (e j0)) =
              ((1 / (n : ℝ)) / p_joint.toReal) ^ a := by
          rw [Finset.sum_eq_single j0]
          · simp
          · intro j _ hjne
            have hne : e j0 ≠ e j := fun h => hjne (he_inj h).symm
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ j0) hmem
        rw [hfx, hrhs, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one,
          ENNReal.toReal_natCast]
      · have hfx : f x = 0 := by
          dsimp only [f]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : x ≠ e j := fun h => hx ⟨j, h⟩
          simp [hne]
        have hrhs :
            (∑ j : Fin n, ({e j} : Set (Fin n → E)).indicator
                (fun _ => ((1 / (n : ℝ)) / p_joint.toReal) ^ a) x) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : x ≠ e j := fun h => hx ⟨j, h⟩
          simp [hne]
        rw [hfx, hrhs, ENNReal.toReal_zero, Real.zero_rpow (by linarith)]
    have hint_eq :
        ∫ x, (f x).toReal ^ a ∂(Measure.pi ν) = ((n : ℝ) * p_joint.toReal) ^ (1 - a) := by
      simp_rw [hf_pow]
      rw [integral_finsetSum Finset.univ fun j _ =>
        (integrable_const _).indicator (MeasurableSet.singleton (e j))]
      have hterm : ∀ j : Fin n,
          ∫ x, ({e j} : Set (Fin n → E)).indicator
              (fun _ => ((1 / (n : ℝ)) / p_joint.toReal) ^ a) x ∂(Measure.pi ν) =
            ((1 / (n : ℝ)) / p_joint.toReal) ^ a * p_joint.toReal := by
        intro j
        rw [integral_indicator (MeasurableSet.singleton (e j)), setIntegral_const]
        dsimp only [Measure.real]
        rw [hpi_e j, smul_eq_mul, mul_comm]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnR : (n : ℝ) ≠ 0 := by positivity
      have hdiv : (1 / (n : ℝ)) / p_joint.toReal = ((n : ℝ) * p_joint.toReal)⁻¹ := by
        field_simp [hnR, hpjR_pos.ne']
      rw [hdiv, Real.inv_rpow (by positivity),
        show (1 - a : ℝ) = -a + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one,
        Real.rpow_neg (by positivity)]
      ring
    rw [hint_eq]
    have hpow_le : ((n : ℝ) * p_joint.toReal) ^ (1 - a) ≤ (δ.toReal) ^ (1 - a) := by
      have hbase : 0 < δ.toReal := hδR_pos
      have hexp : 1 - a < 0 := by linarith
      exact (Real.rpow_le_rpow_iff_of_neg (by positivity) hbase hexp).mpr hpjR_ge
    have ha_pos : 0 < (a - 1)⁻¹ := inv_pos.mpr (by linarith)
    have hlog_le :
        Real.log (((n : ℝ) * p_joint.toReal) ^ (1 - a)) ≤ Real.log ((δ.toReal) ^ (1 - a)) :=
      Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hpow_le
    have hlog_eq : (a - 1)⁻¹ * Real.log ((δ.toReal) ^ (1 - a)) = (M : ℝ) * Real.log 2 := by
      rw [hδR_eq, Real.log_rpow (by positivity), Real.log_pow,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have hne : a - 1 ≠ 0 := by linarith
      field_simp [hne]
      ring
    calc
      (a - 1)⁻¹ * Real.log (((n : ℝ) * p_joint.toReal) ^ (1 - a)) ≤
          (a - 1)⁻¹ * Real.log ((δ.toReal) ^ (1 - a)) :=
        mul_le_mul_of_nonneg_left hlog_le ha_pos.le
      _ = (M : ℝ) * Real.log 2 := hlog_eq
  have hjoint_ge0 : 0 ≤ renyiDiv a μ (Measure.pi ν) := by
    rw [show μ = (Measure.pi ν).withDensity f from rfl,
      renyiDiv_withDensity_eq (Measure.pi ν) a f hf_meas]
    have hpjR_pos : 0 < p_joint.toReal := ENNReal.toReal_pos hpj_pos.ne' hpj_ne_top
    have hf_pow : ∀ x, (f x).toReal ^ a =
        ∑ j : Fin n, ({e j} : Set (Fin n → E)).indicator
          (fun _ => ((1 / (n : ℝ)) / p_joint.toReal) ^ a) x := by
      intro x
      by_cases hx : ∃ j0 : Fin n, x = e j0
      · obtain ⟨j0, rfl⟩ := hx
        have hfx : f (e j0) = (1 / (n : ENNReal)) / p_joint := by
          dsimp only [f]
          rw [Finset.sum_eq_single j0]
          · simp
          · intro j _ hjne
            have hne : e j0 ≠ e j := fun h => hjne (he_inj h).symm
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ j0) hmem
        have hrhs :
            (∑ j : Fin n, ({e j} : Set (Fin n → E)).indicator
                (fun _ => ((1 / (n : ℝ)) / p_joint.toReal) ^ a) (e j0)) =
              ((1 / (n : ℝ)) / p_joint.toReal) ^ a := by
          rw [Finset.sum_eq_single j0]
          · simp
          · intro j _ hjne
            have hne : e j0 ≠ e j := fun h => hjne (he_inj h).symm
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ j0) hmem
        rw [hfx, hrhs, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one,
          ENNReal.toReal_natCast]
      · have hfx : f x = 0 := by
          dsimp only [f]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : x ≠ e j := fun h => hx ⟨j, h⟩
          simp [hne]
        have hrhs :
            (∑ j : Fin n, ({e j} : Set (Fin n → E)).indicator
                (fun _ => ((1 / (n : ℝ)) / p_joint.toReal) ^ a) x) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : x ≠ e j := fun h => hx ⟨j, h⟩
          simp [hne]
        rw [hfx, hrhs, ENNReal.toReal_zero, Real.zero_rpow (by linarith)]
    have hint_eq :
        ∫ x, (f x).toReal ^ a ∂(Measure.pi ν) = ((n : ℝ) * p_joint.toReal) ^ (1 - a) := by
      simp_rw [hf_pow]
      rw [integral_finsetSum Finset.univ fun j _ =>
        (integrable_const _).indicator (MeasurableSet.singleton (e j))]
      have hterm : ∀ j : Fin n,
          ∫ x, ({e j} : Set (Fin n → E)).indicator
              (fun _ => ((1 / (n : ℝ)) / p_joint.toReal) ^ a) x ∂(Measure.pi ν) =
            ((1 / (n : ℝ)) / p_joint.toReal) ^ a * p_joint.toReal := by
        intro j
        rw [integral_indicator (MeasurableSet.singleton (e j)), setIntegral_const]
        dsimp only [Measure.real]
        rw [hpi_e j, smul_eq_mul, mul_comm]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnR : (n : ℝ) ≠ 0 := by positivity
      have hdiv : (1 / (n : ℝ)) / p_joint.toReal = ((n : ℝ) * p_joint.toReal)⁻¹ := by
        field_simp [hnR, hpjR_pos.ne']
      rw [hdiv, Real.inv_rpow (by positivity),
        show (1 - a : ℝ) = -a + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one,
        Real.rpow_neg (by positivity)]
      ring
    rw [hint_eq]
    have hpj_le_one : (n : ℝ) * p_joint.toReal ≤ 1 := by
      have h1d : (1 - δ).toReal = 1 - δ.toReal := ENNReal.toReal_sub_of_le hδ_lt.le (by norm_num)
      have hle1 : (1 - δ.toReal) ^ (n - 1) ≤ 1 := by
        apply pow_le_one₀
        · have : δ.toReal ≤ 1 := by rw [hδR_eq]; exact pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        · linarith
      have hpj_eq : p_joint.toReal = (1 - δ.toReal) ^ (n - 1) * δ.toReal := by
        dsimp only [p_joint]
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, h1d]
      have h2M : 2 * M ≤ 2 ^ M := two_mul_le_two_pow M hM2
      have hn_le : (n : ℝ) * δ.toReal ≤ 1 := by
        rw [hδR_eq, one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
        have : n ≤ 2 ^ M := by omega
        exact_mod_cast this
      calc
        (n : ℝ) * p_joint.toReal = (n : ℝ) * ((1 - δ.toReal) ^ (n - 1) * δ.toReal) := by rw [hpj_eq]
        _ ≤ (n : ℝ) * (1 * δ.toReal) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hle1 hδR_pos.le
        _ ≤ 1 := by linarith
    have hpow_ge : 1 ≤ ((n : ℝ) * p_joint.toReal) ^ (1 - a) := by
      have hexp : 1 - a ≤ 0 := by linarith
      calc
        (1 : ℝ) = ((n : ℝ) * p_joint.toReal) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ ((n : ℝ) * p_joint.toReal) ^ (1 - a) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) hpj_le_one hexp
    have ha_pos : 0 < (a - 1)⁻¹ := inv_pos.mpr (by linarith)
    exact mul_nonneg ha_pos.le (Real.log_nonneg hpow_ge)
  have hmarg_ge : ∀ i : Fin n,
      (1 / 2 : ℝ) * (M : ℝ) * Real.log 2 ≤ renyiDiv a (μ.map (fun x => x i)) (ν i) := by
    intro i
    change (1 / 2 : ℝ) * (M : ℝ) * Real.log 2 ≤ renyiDiv a (μ.map (fun x => x i)) ν0
    rw [hμ_marg i, renyiDiv_withDensity_eq ν0 a g hg_meas]
    have hi_int : Integrable (fun y => (g y).toReal ^ a) ν0 := by
      have h1 : Integrable (fun y => (g y).toReal ^ a) ((1 - δ) • Measure.dirac v0) :=
        (integrable_dirac (a := v0) (by simp)).smul_measure h1δ_ne_top
      have h2 : Integrable (fun y => (g y).toReal ^ a) (δ • Measure.dirac v1) :=
        (integrable_dirac (a := v1) (by simp)).smul_measure hδ_ne_top
      exact h1.add_measure h2
    have hset_le : ∫ y in ({v1} : Set E), (g y).toReal ^ a ∂ν0 ≤
        ∫ y, (g y).toReal ^ a ∂ν0 :=
      setIntegral_le_integral hi_int (Filter.Eventually.of_forall fun y =>
        Real.rpow_nonneg ENNReal.toReal_nonneg a)
    have hset_eq : ∫ y in ({v1} : Set E), (g y).toReal ^ a ∂ν0 =
        (n : ℝ) ^ (-a) * (δ.toReal) ^ (1 - a) := by
      have hconst : Set.EqOn (fun y => (g y).toReal ^ a)
          (fun _ => ((1 / (n : ℝ)) / δ.toReal) ^ a) {v1} := by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        have hg1 : g v1 = (1 / (n : ENNReal)) / δ := by
          simp [g, hv01.symm]
        dsimp only
        rw [hg1, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one,
          ENNReal.toReal_natCast]
      rw [setIntegral_congr_fun (MeasurableSet.singleton v1) hconst, setIntegral_const]
      dsimp only [Measure.real]
      rw [hν0_v1, smul_eq_mul]
      have hnR : (n : ℝ) ≠ 0 := by positivity
      have hdiv : (1 / (n : ℝ)) / δ.toReal = (n : ℝ)⁻¹ * (δ.toReal)⁻¹ := by
        field_simp [hnR, hδR_pos.ne']
      rw [hdiv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by positivity), Real.inv_rpow hδR_pos.le, Real.rpow_neg (by positivity),
        show (1 - a : ℝ) = -a + 1 by ring, Real.rpow_add hδR_pos, Real.rpow_one,
        Real.rpow_neg hδR_pos.le]
      ring
    rw [hset_eq] at hset_le
    have ha_pos : 0 < (a - 1)⁻¹ := inv_pos.mpr (by linarith)
    have hlog_le : Real.log ((n : ℝ) ^ (-a) * (δ.toReal) ^ (1 - a)) ≤
        Real.log (∫ y, (g y).toReal ^ a ∂ν0) :=
      Real.log_le_log (by positivity) hset_le
    have hlog_eq :
        (a - 1)⁻¹ * Real.log ((n : ℝ) ^ (-a) * (δ.toReal) ^ (1 - a)) =
          (M : ℝ) * Real.log 2 - C_n := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
        hδR_eq, Real.log_rpow (by positivity), Real.log_pow,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have hne : a - 1 ≠ 0 := by linarith
      dsimp only [C_n]
      field_simp [hne]
      ring
    calc
      (1 / 2 : ℝ) * (M : ℝ) * Real.log 2 ≤ (M : ℝ) * Real.log 2 - C_n := by linarith
      _ = (a - 1)⁻¹ * Real.log ((n : ℝ) ^ (-a) * (δ.toReal) ^ (1 - a)) := hlog_eq.symm
      _ ≤ (a - 1)⁻¹ * Real.log (∫ y, (g y).toReal ^ a ∂ν0) :=
        mul_le_mul_of_nonneg_left hlog_le ha_pos.le
  have hhc := hc n hn1 ν μ (fun _ => hν0_prob) hμ_prob hμ_ac (fun i => by
    rw [hμ_marg i]
    exact withDensity_ac _ _)
  have hsum_ge :
      (n : ℝ) * ((1 / 2 : ℝ) * (M : ℝ) * Real.log 2) ≤
        ∑ i : Fin n, renyiDiv a (μ.map (fun x => x i)) (ν i) := by
    calc
      (n : ℝ) * ((1 / 2 : ℝ) * (M : ℝ) * Real.log 2) =
          ∑ _i : Fin n, ((1 / 2 : ℝ) * (M : ℝ) * Real.log 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, renyiDiv a (μ.map (fun x => x i)) (ν i) :=
        Finset.sum_le_sum fun i _ => hmarg_ge i
  have hcu : c * renyiDiv a μ (Measure.pi ν) ≤ max c 0 * ((M : ℝ) * Real.log 2) := by
    calc
      c * renyiDiv a μ (Measure.pi ν) ≤ max c 0 * renyiDiv a μ (Measure.pi ν) :=
        mul_le_mul_of_nonneg_right (le_max_left c 0) hjoint_ge0
      _ ≤ max c 0 * ((M : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_left hjoint_le (le_max_right c 0)
  have hgt : max c 0 * ((M : ℝ) * Real.log 2) < (n : ℝ) * ((1 / 2 : ℝ) * (M : ℝ) * Real.log 2) := by
    have h1 : 2 * max c 0 < (n : ℝ) := by
      have h2c : 2 * c < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
      have h2 : (2 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_gt
      rcases le_total c 0 with hc0 | hc0
      · rw [max_eq_right hc0]; linarith
      · rw [max_eq_left hc0]; exact h2c
    have hML : 0 < (M : ℝ) * Real.log 2 := by
      have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      exact mul_pos this hlog2_pos
    nlinarith
  linarith

theorem main_proof :
    ∀ (a : ℝ), 0 < a → a ≠ 1 → ∀ (d : ℕ), 0 < d →
      ¬ ∃ c : ℝ, ∀ (n : ℕ), 0 < n →
        ∀ (ν : Fin n → Measure (Fin d → ℝ)) (μ : Measure (Fin n → Fin d → ℝ)),
          (∀ i, IsProbabilityMeasure (ν i)) →
          IsProbabilityMeasure μ →
          μ ≪ Measure.pi ν →
          (∀ i, μ.map (fun x => x i) ≪ ν i) →
          ∑ i : Fin n, renyiDiv a (μ.map (fun x => x i)) (ν i) ≤
            c * renyiDiv a μ (Measure.pi ν) := by
  intro a ha0 hne d hd
  rcases lt_or_gt_of_ne hne with ha1 | ha1
  · exact case_lt_one a ha0 ha1 d hd
  · exact case_gt_one a ha1 d hd

end OMA.Mo463186Proof

open OMA.S_mo_463186 in
theorem OMA.solution : type_of% @OMA.S_mo_463186.main :=
  OMA.Mo463186Proof.main_proof
