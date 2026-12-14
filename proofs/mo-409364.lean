import OMAStatements.S_mo_409364
import Mathlib
open MeasureTheory Set ProbabilityTheory OMA.S_mo_409364

theorem OMA.solution : type_of% @OMA.S_mo_409364.main := by
  intro Ω m P hP F X a b p α ha hb hab hX hp hpos hα hzero hl hm t ht f hf hc hprod
  have hm0 := hm f hf hc
  let u := fun z : ℝ × Ω => gen a b f z.1 (X z.1 z.2)
  let ν := volume.restrict (Ioc (0:ℝ) t)
  change Integrable u (ν.prod P) at hprod
  have he := integral_congr_ae (hm0.2 0 t ht)
  rw [integral_condExp (F.le 0)] at he
  simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero] at he
  have hi : Integrable (fun ω => ∫ s, u (s,ω) ∂ν) P := hprod.integral_prod_right
  have hft : Integrable (fun ω => f (X t ω)) P := by
    simpa [ν,u,Pi.add_def] using (hm0.integrable t).add hi
  have hf0 : Integrable (fun ω => f (X 0 ω)) P := by simpa using hm0.integrable 0
  rw [integral_sub hft hi] at he
  have evalLaw (s : ℝ) (hs : 0 ≤ s) (g : ℝ → ℝ) (hg : Measurable g) (ig : Integrable (fun ω => g (X s ω)) P) :
      (∫ ω, g (X s ω) ∂P) = α s * g 0 + ∫ x in Ioi 0, p s x * g x := by
    have ig' := (integrable_map_measure hg.aestronglyMeasurable (hX s hs).aemeasurable).2 ig
    rw [← integral_map (hX s hs).aemeasurable hg.aestronglyMeasurable, hl s hs, law]
    rw [hl s hs, law] at ig'
    rw [integral_add_measure (integrable_add_measure.mp ig').1 (integrable_add_measure.mp ig').2, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hα s hs), smul_eq_mul]
    congr 1
    rw [integral_withDensity_eq_integral_toReal_smul]
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp [ENNReal.toReal_ofReal (hpos s hs x hx)]
    · exact (hp s hs).ennreal_ofReal
    · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [evalLaw t ht f hf.continuous.measurable hft, evalLaw 0 le_rfl f hf.continuous.measurable hf0, hzero, zero_mul, zero_add] at he
  have hfub := integral_integral_swap (f := fun s ω => u (s,ω)) hprod
  have hr : (∫ s, ∫ ω, u (s,ω) ∂P ∂ν) = ∫ s, (∫ x in Ioi 0, p s x * (b s x * deriv f x + a s x ^ 2 / 2 * deriv (deriv f) x)) ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hprod.prod_right_ae] with s hs hig
    have hs' := hs.1.le
    have hg : Measurable (gen a b f s) := by
      unfold gen
      apply Measurable.ite measurableSet_Ioi
      · have h1 : Continuous (a s) := ha.comp (continuous_const.prodMk continuous_id)
        have h2 : Continuous (b s) := hb.comp (continuous_const.prodMk continuous_id)
        exact (h2.measurable.mul (measurable_deriv f)).add (((h1.measurable.pow_const 2).div_const 2).mul (measurable_deriv _))
      · exact measurable_const
    rw [show (∫ ω, u (s, ω) ∂P) = _ from evalLaw s hs' _ hg hig]
    simp only [gen, lt_irrefl, if_false, mul_zero, zero_add]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp [show 0 < x from hx]
  change _ = ∫ s, _ ∂ν
  linarith
