import OMAStatements.S_mo_76857

open OMA.S_mo_76857

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_76857.main := by
  intro V _ G x y p hp N hN ε hε
  classical
  set μ := deletionLaw p hp with hμ
  set f : (Sym2 V → Bool) → ℝ := fun a => hit (retained G a) x y with hf_def
  have hf01 : ∀ a, f a ∈ Set.Icc (0:ℝ) 1 := by
    intro a
    simp only [hf_def, hit]
    split_ifs <;> simp
  have hfm : Measurable f := measurable_of_countable f
  have hfL : MemLp f 2 μ := by
    refine MemLp.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun a => ?_)
    have := hf01 a
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [this.1, this.2]
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  set T : (Fin N → Sym2 V → Bool) → ℝ := ∑ i, fun ω => f (ω i) with hT
  set S : (Fin N → Sym2 V → Bool) → ℝ := fun ω => (N:ℝ)⁻¹ * T ω with hS
  have hSm : Measurable S := measurable_of_countable S
  have hT01 : ∀ ω, |T ω| ≤ N := by
    intro ω
    rw [hT, Finset.sum_apply]
    calc |∑ i, f (ω i)| ≤ ∑ i : Fin N, |f (ω i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (1:ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := hf01 (ω i)
          rw [abs_le]; constructor <;> linarith [this.1, this.2]
      _ = N := by simp
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hSL : MemLp S 2 P := by
    refine MemLp.of_bound hSm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, hS]
    simp only
    rw [abs_mul, abs_inv, abs_of_pos hNpos]
    rw [inv_mul_le_iff₀ hNpos]
    simpa using hT01 ω
  have hVarT : variance T P = N * variance f μ := by
    rw [hT, hP]
    rw [variance_sum_pi (μ := fun _ : Fin N => μ) (X := fun _ => f) (fun _ => hfL)]
    simp
  have hVarf : variance f μ ≤ 1 / 4 := by
    have := variance_le_sq_of_bounded (μ := μ) (a := 0) (b := 1) (ae_of_all _ hf01) hfm.aemeasurable
    norm_num at this
    linarith
  have hVarS : variance S P ≤ 1 / (4 * N) := by
    rw [hS, variance_const_mul, hVarT]
    rw [show ((N:ℝ)⁻¹) ^ 2 * (N * variance f μ) = (N:ℝ)⁻¹ * variance f μ by
      field_simp]
    rw [show (1:ℝ) / (4 * N) = (N:ℝ)⁻¹ * (1/4) by field_simp]
    exact mul_le_mul_of_nonneg_left hVarf (by positivity)
  have hint : ∀ i : Fin N, ∫ ω, f (ω i) ∂P = ∫ a, f a ∂μ := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin N => μ) i
    change ∫ ω, f (Function.eval i ω) ∂P = _
    rw [← integral_map hmp.measurable.aemeasurable hfm.aestronglyMeasurable, hmp.map_eq]
  have hES : P[S] = ∫ a, f a ∂μ := by
    rw [hS]
    simp only
    rw [integral_const_mul, hT]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => ?_)]
    · simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · exact (hfL.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin N => μ) i)).integrable (by norm_num)
  have hcheb := meas_ge_le_variance_div_sq hSL hε
  rw [hES] at hcheb
  have hset : {ω : Fin N → Sym2 V → Bool | ε ≤ |(∑ i, hit (retained G (ω i)) x y) / (N : ℝ) -
      (∫ a, hit (retained G a) x y ∂deletionLaw p hp)|} = {ω | ε ≤ |S ω - ∫ a, f a ∂μ|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hS, hT, Finset.sum_apply, hf_def, hμ, div_eq_inv_mul]
  rw [hset]
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show (1:ℝ) / (4 * N * ε ^ 2) = (1 / (4 * N)) / ε ^ 2 by field_simp]
  exact div_le_div_of_nonneg_right hVarS (by positivity)
