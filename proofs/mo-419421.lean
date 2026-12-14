import OMAStatements.S_mo_419421
import Mathlib
open MeasureTheory Set OMA.S_mo_419421
open scoped ENNReal BigOperators RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_419421.main := by
  intro d hd μ φ hcp hφ
  have fin (B : Set (V d)) (hm : MeasurableSet B) (hb : ∃ r > (0:ℝ), ∀ x ∈ B, r ≤ ‖x‖) : μ B < ⊤ := by
    obtain ⟨c,Q,hQ,h⟩ := hcp B hm hb
    have := congrArg (fun m : Measure (V d) => m univ) h
    simpa using (show (μ.restrict B) univ < ⊤ by rw [this]; simp)
  constructor
  · apply fin _ measurableSet_ball.compl
    exact ⟨1, zero_lt_one, fun x hx => by simpa [Metric.mem_ball,dist_zero_right] using hx⟩
  let A (n : ℕ) : Set (V d) := ann (1 / (n+1:ℝ))
  have hm (n) : MeasurableSet (A n) := (measurableSet_lt measurable_const continuous_norm.measurable).inter (measurableSet_le continuous_norm.measurable measurable_const)
  have monoA : Monotone A := by
    intro n m h x hx
    exact ⟨lt_of_le_of_lt (show 1/(m+1:ℝ) ≤ 1/(n+1:ℝ) by gcongr) hx.1,hx.2⟩
  have hu : {x : V d | 0 < ‖x‖ ∧ ‖x‖ ≤ 1} = ⋃ n, A n := by
    ext x; simp only [mem_setOf_eq, mem_iUnion]; constructor
    · rintro ⟨hp,hs⟩; obtain ⟨n,hn⟩ := exists_nat_one_div_lt hp; exact ⟨n,hn,hs⟩
    · rintro ⟨n,hn⟩; exact ⟨lt_trans (by positivity : (0:ℝ) < 1/(n+1:ℝ)) hn.1,hn.2⟩
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have he (i) : ‖e i‖ ≤ 1 := (e.orthonormal.1 i).le
  have bound (n i) : (∫⁻ x in A n, ENNReal.ofReal ((x i)^2) ∂μ) ≤ ENNReal.ofReal (-4 * Real.log ‖φ (e i)‖) := by
    have hf := fin (A n) (hm n) ⟨1/(n+1:ℝ), by positivity, fun x hx => hx.1.le⟩
    haveI : IsFiniteMeasure (μ.restrict (A n)) := ⟨by simpa using hf⟩
    have hcoord (x : V d) : inner ℝ x (e i) = x i := EuclideanSpace.inner_basisFun_real _ x i
    have hint : IntegrableOn (fun x : V d => (x i)^2) (A n) μ := by
      apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
      filter_upwards [ae_restrict_mem (μ := μ) (hm n)] with x hx
      have h := (PiLp.norm_apply_le x i).trans hx.2
      rw [Real.norm_eq_abs] at h
      rw [norm_pow, Real.norm_eq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hp,h⟩ := hφ _ (he i)
    have hh := Real.log_le_log hp (h (1/(n+1:ℝ)) (by positivity))
    simp only [Real.log_exp,hcoord] at hh
    change _ ≤ -(∫ x in A n, (x i)^2 ∂μ) / 4 at hh
    linarith
  rw [hu, setLIntegral_iUnion_of_directed _ monoA.directed_le]
  refine lt_of_le_of_lt (b := ∑ i, ENNReal.ofReal (-4 * Real.log ‖φ (e i)‖)) (iSup_le fun n => ?_) ?_
  · have hh (x : V d) : ENNReal.ofReal (‖x‖^2) = ∑ i, ENNReal.ofReal ((x i)^2) := by
      rw [EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    simp_rw [hh]
    rw [lintegral_finset_sum]; exact Finset.sum_le_sum fun i _ => bound n i
    all_goals intros; fun_prop
  · simp
