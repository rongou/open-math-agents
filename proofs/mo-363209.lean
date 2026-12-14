import OMAStatements.S_mo_363209
import Mathlib

-- Problem: mo-363209
-- Upstream: https://mathoverflow.net/questions/363209
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

namespace OMA.Aux_mo_363209

open OMA.S_mo_363209
open scoped ProbabilityTheory

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

private def bridge (B : ℝ≥0 → Ω → ℝ) (t : unitInterval) (ω : Ω) : ℝ :=
  B (time t) ω - t.val * B 1 ω

private def path (B : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t => B t ω)
    (ω : Ω) : C(unitInterval, ℝ) where
  toFun t := bridge B t ω
  continuous_toFun := by
    have ht : Continuous time := continuous_induced_rng.mpr continuous_subtype_val
    exact ((hc ω).comp ht).sub (continuous_subtype_val.mul continuous_const)

scoped instance : MeasurableSpace C(unitInterval, ℝ) :=
  MeasurableSpace.comap (fun f : C(unitInterval, ℝ) => (f : unitInterval → ℝ)) inferInstance

private lemma measurable_bridge (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (t : unitInterval) : Measurable (bridge B t) :=
  (hm _).sub ((hm _).const_mul _)

private lemma measurable_path (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω) : Measurable (path B hc) :=
  measurable_comap_iff.mpr (measurable_pi_lambda _ fun t => measurable_bridge B hm t)

private lemma eval_measurable (t : unitInterval) : Measurable fun f : C(unitInterval, ℝ) => f t :=
  fun _ hs => MeasurableSpace.measurableSet_comap.mpr
    ⟨_, (measurable_pi_apply t) hs, rfl⟩

private lemma gaussian_bridge_joint {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) :
    IsGaussianProcess (Sum.elim (bridge B) (fun _ : Unit => B 1)) P := by
  classical
  apply hB.isGaussianProcess.of_isGaussianProcess
  rintro (t | u)
  · refine ⟨{time t, 1}, ContinuousLinearMap.proj ⟨time t, by simp⟩ -
      t.val • (ContinuousLinearMap.proj ⟨1, by simp⟩), fun _ => rfl⟩
  · exact ⟨{1}, ContinuousLinearMap.proj ⟨1, by simp⟩, fun _ => rfl⟩

private lemma time_le_one (t : unitInterval) : time t ≤ 1 := t.property.2

private lemma indep_path_endpoint {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω) (σ : ℝ) :
    IndepFun (path B hc) (endpoint B σ) P := by
  have hL t := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have h : IndepFun (fun ω t => bridge B t ω) (fun ω (_ : Unit) => B 1 ω) P := by
    refine (gaussian_bridge_joint hB).indepFun_of_covariance_eq_zero
      (fun t => (measurable_bridge B hm t).aemeasurable) (fun _ => (hm 1).aemeasurable) ?_
    intro t u
    unfold bridge
    rw [covariance_fun_sub_left (hL _) ((hL _).const_mul _) (hL _),
      covariance_const_mul_left, hB.covariance_eval, hB.covariance_eval,
      min_eq_left (time_le_one t), min_self]
    change t.val - t.val * 1 = 0
    ring
  have h' : IndepFun (fun ω t => bridge B t ω) (endpoint B σ) P :=
    h.comp measurable_id (ψ := fun f : Unit → ℝ => Real.exp (σ * f ()))
      (((measurable_pi_apply (X := fun _ : Unit => ℝ) ()).const_mul σ).exp)
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h' ⊢
  intro s q hs hq
  obtain ⟨r, hr, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  exact h' r q hr hq

private def integrand (σ β : ℝ) (f : C(unitInterval, ℝ)) (z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ t : unitInterval, Real.exp (σ * f t + t.val * Real.log z)) ^
    (1 / (1 - β)))

private lemma measurable_exponential (σ : ℝ) :
    Measurable (fun p : unitInterval × (C(unitInterval, ℝ) × ℝ) =>
      Real.exp (σ * p.2.1 p.1 + p.1.val * Real.log p.2.2)) := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : unitInterval) (p : C(unitInterval, ℝ) × ℝ) =>
      Real.exp (σ * p.1 t + t.val * Real.log p.2))
  · intro p
    exact Real.continuous_exp.comp
      ((p.1.continuous.const_mul σ).add (continuous_subtype_val.mul continuous_const))
  · intro t
    exact ((((eval_measurable t).comp measurable_fst).const_mul σ).add
      (Real.measurable_log.comp measurable_snd |>.const_mul t.val)).exp

private lemma measurable_integrand (σ β : ℝ) (hb : β < 1) :
    Measurable (fun p : C(unitInterval, ℝ) × ℝ => integrand σ β p.1 p.2) := by
  have hm := (measurable_exponential σ).comp measurable_swap
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure unitInterval))
  exact ENNReal.measurable_ofReal.comp
    ((Real.continuous_rpow_const (by positivity : 0 ≤ (1 : ℝ) / (1 - β))).measurable.comp
      hi.measurable)

private lemma gaussian_lintegral {P : Measure Ω} {X : Ω → ℝ} (hX : Measurable X)
    {v : ℝ≥0} (h : P.map X = gaussianReal 0 v) (a : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (a * X ω)) ∂P) =
      ENNReal.ofReal (Real.exp ((v : ℝ) * a ^ 2 / 2)) := by
  have hh : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (a * x))) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.const_mul a).exp)
  rw [← lintegral_map hh hX, h]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal a)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  change ENNReal.ofReal (mgf id (gaussianReal 0 v) a) = _
  simp [mgf_id_gaussianReal]

private lemma bridge_law {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) (t : unitInterval) :
    P.map (bridge B t) = gaussianReal 0 (t.val - t.val ^ 2).toNNReal := by
  have hg : HasGaussianLaw (bridge B t) P :=
    (gaussian_bridge_joint hB).hasGaussianLaw_eval (Sum.inl t)
  have hG u := hB.isGaussianProcess.hasGaussianLaw_eval u
  have hL u := (hG u).memLp_two
  have hmean : ∫ ω, bridge B t ω ∂P = 0 := by
    unfold bridge
    rw [integral_sub (hG _).integrable ((hG _).integrable.const_mul _),
      integral_const_mul, hB.integral_eval, hB.integral_eval, mul_zero, sub_zero]
  have hvar : Var[bridge B t; P] = t.val - t.val ^ 2 := by
    unfold bridge
    rw [variance_fun_sub (hL _) ((hL _).const_mul _), variance_const_mul,
      covariance_const_mul_right, ← covariance_self (hm (time t)).aemeasurable,
      ← covariance_self (hm 1).aemeasurable, hB.covariance_eval, hB.covariance_eval,
      hB.covariance_eval, min_self, min_self, min_eq_left (time_le_one t)]
    change t.val - 2 * (t.val * t.val) + t.val ^ 2 * 1 = t.val - t.val ^ 2
    ring
  rw [hg.map_eq_gaussianReal, hmean, hvar]

private lemma formula_finite {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω) (σ β z : ℝ) (hb : 0 < β) (hb' : β < 1) :
    formula P B σ β z < ∞ := by
  let p : ℝ := 1 / (1 - β)
  have hp : 1 ≤ p := (le_div_iff₀ (by linarith : 0 < 1 - β)).2 (by linarith)
  let e (t : unitInterval) (ω : Ω) :=
    Real.exp (σ * bridge B t ω + t.val * Real.log z)
  have hce (ω : Ω) : Continuous fun t => e t ω :=
    Real.continuous_exp.comp (((path B hc ω).continuous.const_mul σ).add
      (continuous_subtype_val.mul continuous_const))
  have hemi : Measurable (Function.uncurry fun (t : unitInterval) (ω : Ω) =>
      ENNReal.ofReal (e t ω ^ p)) := by
    apply ENNReal.measurable_ofReal.comp
    apply (Real.continuous_rpow_const (by linarith : 0 ≤ p)).measurable.comp
    exact measurable_uncurry_of_continuous_of_measurable hce fun t =>
      (((measurable_bridge B hm t).const_mul σ).add_const (t.val * Real.log z)).exp
  have hj (ω : Ω) : (∫ t, e t ω) ^ p ≤ ∫ t, e t ω ^ p := by
    have hi : Integrable (fun t => e t ω) volume :=
      (hce ω).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hip : Integrable (fun t => e t ω ^ p) volume :=
      ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp (hce ω))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (convexOn_rpow hp).map_integral_le
      (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le) hi hip
  have hbound (t : unitInterval) :
      (∫⁻ ω, ENNReal.ofReal (e t ω ^ p) ∂P) ≤
        ENNReal.ofReal (Real.exp (|Real.log z * p| + (σ * p) ^ 2 / 2)) := by
    let v : ℝ≥0 := (t.val - t.val ^ 2).toNNReal
    have hv : (v : ℝ) ≤ 1 := by
      change ((t.val - t.val ^ 2).toNNReal : ℝ) ≤ 1
      have ht := t.property
      have hh := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
      rw [Real.coe_toNNReal _ (by nlinarith : 0 ≤ t.val - t.val ^ 2)]
      exact (sub_le_self _ (sq_nonneg _)).trans ht.2
    have he (ω : Ω) : e t ω ^ p =
        Real.exp (t.val * Real.log z * p) * Real.exp ((σ * p) * bridge B t ω) := by
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    simp_rw [he, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hh : Measurable (fun ω => ENNReal.ofReal (Real.exp ((σ * p) * bridge B t ω))) :=
      ENNReal.measurable_ofReal.comp (((measurable_bridge B hm t).const_mul (σ * p)).exp)
    rw [lintegral_const_mul _ hh,
      gaussian_lintegral (measurable_bridge B hm t) (bridge_law hB hm t),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    have ht : t.val * Real.log z * p ≤ |Real.log z * p| := by
      have hh := mul_le_mul_of_nonneg_left (le_abs_self (Real.log z * p)) t.property.1
      have hh' := mul_le_mul_of_nonneg_right t.property.2 (abs_nonneg (Real.log z * p))
      calc
        t.val * Real.log z * p = t.val * (Real.log z * p) := mul_assoc _ _ _
        _ ≤ t.val * |Real.log z * p| := hh
        _ ≤ |Real.log z * p| := by simpa using hh'
    have hvar := mul_le_mul_of_nonneg_right hv (sq_nonneg (σ * p))
    linarith
  calc
    formula P B σ β z ≤ ∫⁻ ω, (∫⁻ t : unitInterval, ENNReal.ofReal (e t ω ^ p)) ∂P := by
      apply lintegral_mono
      intro ω
      refine (ENNReal.ofReal_le_ofReal (hj ω)).trans_eq ?_
      apply ofReal_integral_eq_lintegral_ofReal
      · exact ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp (hce ω))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact Filter.Eventually.of_forall fun t => Real.rpow_nonneg (Real.exp_pos _).le _
    _ = ∫⁻ t : unitInterval, ∫⁻ ω, ENNReal.ofReal (e t ω ^ p) ∂P :=
      (lintegral_lintegral_swap hemi.aemeasurable).symm
    _ ≤ ENNReal.ofReal (Real.exp (|Real.log z * p| + (σ * p) ^ 2 / 2)) := by
      simpa using lintegral_mono (μ := (volume : Measure unitInterval)) hbound
    _ < ∞ := ENNReal.ofReal_lt_top

private lemma indep_set_lintegral {α δ : Type*} [MeasurableSpace α] [MeasurableSpace δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → δ}
    (hX : Measurable X) (hY : Measurable Y) (hI : IndepFun X Y P)
    {F : α × δ → ℝ≥0∞} (hF : Measurable F) {s : Set δ} (hs : MeasurableSet s) :
    (∫⁻ ω in Y ⁻¹' s, F (X ω, Y ω) ∂P) =
      ∫⁻ z in s, (∫⁻ ω, F (X ω, z) ∂P) ∂P.map Y := by
  have hprod := hI.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  let G := (Prod.snd ⁻¹' s).indicator F
  have hG : Measurable G := hF.indicator (hs.preimage measurable_snd)
  calc
    (∫⁻ ω in Y ⁻¹' s, F (X ω, Y ω) ∂P) = ∫⁻ ω, G (X ω, Y ω) ∂P := by
      rw [← lintegral_indicator (hs.preimage hY)]
      apply lintegral_congr
      intro ω
      by_cases hw : Y ω ∈ s <;> simp [G, Set.indicator, hw]
    _ = ∫⁻ q, G q ∂(P.map X).prod (P.map Y) := by
      rw [← hprod, lintegral_map hG (hX.prodMk hY)]
    _ = ∫⁻ z, (∫⁻ f, G (f, z) ∂P.map X) ∂P.map Y := lintegral_prod_symm' G hG
    _ = ∫⁻ z in s, (∫⁻ ω, F (X ω, z) ∂P) ∂P.map Y := by
      rw [← lintegral_indicator hs]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ s
      · have hf : Measurable (fun f => F (f, z)) :=
          hF.comp (measurable_id.prodMk measurable_const)
        simpa [G, Set.indicator, hz] using lintegral_map hf hX (μ := P)
      · simp [G, Set.indicator, hz]

end

end OMA.Aux_mo_363209

open scoped OMA.Aux_mo_363209 in
open OMA.S_mo_363209 OMA.Aux_mo_363209 in
theorem OMA.solution : type_of% @OMA.S_mo_363209.main := by
  intro Ω mΩ P hP B hB hm hc σ β hs hb hb'
  let X := path B hc
  let Y := endpoint B σ
  have hX : Measurable X := measurable_path B hm hc
  have hY : Measurable Y := ((hm 1).const_mul σ).exp
  have hF := measurable_integrand σ β hb'
  have hform (z : ℝ) : formula P B σ β z = ∫⁻ ω, integrand σ β (X ω) z ∂P := rfl
  have hmom (ω : Ω) : OMA.S_mo_363209.moment B σ β ω = integrand σ β (X ω) (Y ω) := by
    unfold OMA.S_mo_363209.moment integrand
    congr 2
    apply integral_congr_ae
    filter_upwards with t
    change Real.exp (σ * B (time t) ω) =
      Real.exp (σ * (B (time t) ω - t.val * B 1 ω) +
        t.val * Real.log (Real.exp (σ * B 1 ω)))
    rw [Real.log_exp]
    congr 1
    ring
  refine ⟨fun z _ => formula_finite hB.toIsPreBrownianReal hm hc σ β z hb hb', ?_, ?_⟩
  · rw [funext hform]
    exact (hF.comp ((hX.comp measurable_fst).prodMk measurable_snd)).lintegral_prod_left'
  intro s hs
  rw [funext hform, funext hmom]
  exact indep_set_lintegral hX hY
    (indep_path_endpoint hB.toIsPreBrownianReal hm hc σ) hF hs
