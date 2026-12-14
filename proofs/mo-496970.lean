import OMAStatements.S_mo_496970

namespace OMA.S_mo_496970

open MeasureTheory Complex

noncomputable def fourierTerm (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)

lemma fourierTerm_le_dist (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    fourierTerm μ ν t ≤ fourierDist μ ν := by
  change fourierTerm μ ν t ≤ ⨆ s : ℝ, fourierTerm μ ν s
  refine le_ciSup ?_ t
  refine ⟨2, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hden : 1 ≤ Real.exp (2 * |s|) := Real.one_le_exp (by positivity)
  unfold fourierTerm
  calc
    _ ≤ ‖charFun (μ : Measure ℝ) s - charFun (ν : Measure ℝ) s‖ :=
      div_le_self (norm_nonneg _) hden
    _ ≤ ‖charFun (μ : Measure ℝ) s‖ + ‖charFun (ν : Measure ℝ) s‖ := norm_sub_le _ _
    _ ≤ 2 := by
      simpa only [one_add_one_eq_two] using
        add_le_add (norm_charFun_le_one (μ := (μ : Measure ℝ)) s)
          (norm_charFun_le_one (μ := (ν : Measure ℝ)) s)

lemma fourierDist_le_of_testBound {ε : ℝ} {μ ν : ProbabilityMeasure ℝ}
    (h : TestBound ε μ ν) : fourierDist μ ν ≤ ε := by
  change (⨆ t : ℝ, fourierTerm μ ν t) ≤ ε
  apply ciSup_le
  intro t
  let f : ℂ → ℂ := fun z => Complex.exp ((t : ℂ) * z * I)
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 2) := by
    dsimp [f]
    fun_prop
  have hbound (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 2) :
      ‖f z‖ ≤ Real.exp (2 * |t|) := by
    have hz' : ‖z‖ < 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    calc
      ‖f z‖ ≤ Real.exp ‖(t : ℂ) * z * I‖ := Complex.norm_exp_le_exp_norm _
      _ ≤ Real.exp (2 * |t|) := by
        apply Real.exp_le_exp.mpr
        rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, mul_comm 2]
        exact mul_le_mul_of_nonneg_left hz'.le (abs_nonneg t)
  have hintegral (ρ : ProbabilityMeasure ℝ) :
      charFun (ρ : Measure ℝ) t = ∫ x : ℝ, f x ∂(ρ : Measure ℝ) := by
    simp only [charFun_apply_real, f]
  have htest := h f (Real.exp (2 * |t|)) hdiff hbound
  change ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / _ ≤ ε
  rw [div_le_iff₀ (Real.exp_pos _), hintegral μ, hintegral ν]
  exact htest

end OMA.S_mo_496970

open OMA.S_mo_496970 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    calc
      0 ≤ fourierTerm μ ν 0 := div_nonneg (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ fourierDist μ ν := fourierTerm_le_dist μ ν 0
  · intro μ ν
    constructor
    · intro h
      apply ProbabilityMeasure.toMeasure_injective
      apply Measure.ext_of_charFun
      funext t
      have ht := fourierTerm_le_dist μ ν t
      rw [h, fourierTerm, div_le_iff₀ (Real.exp_pos _), zero_mul] at ht
      exact sub_eq_zero.mp (norm_le_zero_iff.mp ht)
    · rintro rfl
      simp [fourierDist]
  · intro μ ν
    unfold fourierDist
    exact congrArg iSup (funext fun t => by rw [norm_sub_rev])
  · intro μ ν ξ
    change (⨆ t : ℝ, fourierTerm μ ξ t) ≤ fourierDist μ ν + fourierDist ν ξ
    apply ciSup_le
    intro t
    have htriangle :
        ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ ≤
          ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ +
            ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle (charFun (μ : Measure ℝ) t) (charFun (ν : Measure ℝ) t)
          (charFun (ξ : Measure ℝ) t)
    calc
      fourierTerm μ ξ t ≤ fourierTerm μ ν t + fourierTerm ν ξ t := by
        simp only [fourierTerm, ← add_div]
        exact div_le_div_of_nonneg_right htriangle (Real.exp_pos _).le
      _ ≤ fourierDist μ ν + fourierDist ν ξ :=
        add_le_add (fourierTerm_le_dist μ ν t) (fourierTerm_le_dist ν ξ t)
  · intro n C μ ν _ _ _ _ h
    exact fourierDist_le_of_testBound h
