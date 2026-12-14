import OMAStatements.S_mo_154245
import Mathlib

namespace OMA.W239

open Filter MeasureTheory ProbabilityTheory

lemma tend (c : ℝ) (hc1 : c < 1) :
    Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ c - 1) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
  have hN : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(1 - c))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp hN
  have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hN
  have := h1.sub h2
  rw [sub_zero] at this
  refine this.congr (fun n => ?_)
  have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [sub_div, Real.rpow_neg hp.le, Real.rpow_sub hp, Real.rpow_one]
  simp only [div_eq_mul_inv]
  rw [mul_inv, inv_inv]
  ring

end OMA.W239

open Filter MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_154245.main := by
  intro Ω _ P _ X m c hc0 hc1 hind hid hpos hL2 hmean hvar
  have hmeas : ∀ n j, AEMeasurable (X n j) P := fun n j => (hL2 n j).aemeasurable
  have hfun : ∀ n, OMA.S_mo_154245.rowAverage X n =
      fun ω => ((↑(n + 1) : ℝ)⁻¹) * (∑ j : Fin (n + 1), X n j) ω := by
    intro n; funext ω
    simp [OMA.S_mo_154245.rowAverage, Finset.sum_apply]
  have hsumL2 : ∀ n, MemLp (∑ j : Fin (n + 1), X n j) 2 P := fun n =>
    memLp_finsetSum' _ (fun j _ => hL2 n j)
  have hAL2 : ∀ n, MemLp (OMA.S_mo_154245.rowAverage X n) 2 P := by
    intro n; rw [hfun n]; exact (hsumL2 n).const_mul _
  have hAmeas : ∀ n, AEMeasurable (OMA.S_mo_154245.rowAverage X n) P :=
    fun n => (hAL2 n).aemeasurable
  have hEA : ∀ n, ∫ ω, OMA.S_mo_154245.rowAverage X n ω ∂P = m := by
    intro n
    rw [hfun n, integral_const_mul]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _
      (fun j _ => (hL2 n j).integrable one_le_two)]
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((↑(n + 1) : ℝ)) ≠ 0 := by positivity
    field_simp
    try push_cast
    try ring
  have hVA : ∀ n, variance (OMA.S_mo_154245.rowAverage X n) P =
      (((n + 1 : ℕ) : ℝ) ^ c - 1) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    rw [hfun n, variance_const_mul]
    rw [IndepFun.variance_sum (fun j _ => hL2 n j)]
    · have : ∀ j : Fin (n + 1), variance (X n j) P = variance (X n 0) P :=
        fun j => (hid n j).variance_eq
      simp only [this, hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : ((↑(n + 1) : ℝ)) ≠ 0 := by positivity
      field_simp
      try push_cast
      try ring
    · intro i _ j _ hij
      have hne : (⟨n, i⟩ : Σ n : ℕ, Fin (n + 1)) ≠ ⟨n, j⟩ := by
        intro h; apply hij; simpa using h
      exact hind.indepFun hne
  apply TendstoInMeasure.tendstoInDistribution _ hAmeas
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hb : ∀ n, P {ω | ε ≤ ‖OMA.S_mo_154245.rowAverage X n ω - m‖} ≤
      ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ c - 1) / ((n + 1 : ℕ) : ℝ) / ε ^ 2) := by
    intro n
    have := meas_ge_le_variance_div_sq (hAL2 n) hε
    rw [hEA n, hVA n] at this
    simpa [Real.norm_eq_abs] using this
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ c - 1) /
      ((n + 1 : ℕ) : ℝ) / ε ^ 2)) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    have := (OMA.W239.tend c hc1).div_const (ε ^ 2)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) hb
