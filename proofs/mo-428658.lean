import OMAStatements.S_mo_428658

open OMA.S_mo_428658

namespace OMA.P_mo_428658

open MeasureTheory

lemma trace_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    |Matrix.trace (R.val * M)| ≤ entrySum M := by
  have hR : ∀ i j, |R.val i j| ≤ 1 := fun i j => by
    have := entry_norm_bound_of_unitary R.2 i j
    rwa [Real.norm_eq_abs] at this
  unfold Matrix.trace entrySum
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  calc |∑ i, ∑ j, R.val i j * M j i| ≤ ∑ i, ∑ j, |R.val i j * M j i| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |M j i| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hR i j)
    _ = ∑ i, ∑ j, |M i j| := Finset.sum_comm

end OMA.P_mo_428658

theorem OMA.solution : type_of% @OMA.S_mo_428658.main := by
  intro n M μ _ _
  have hv : Continuous (fun R : Matrix.orthogonalGroup (Fin n) ℝ => R.val) :=
    continuous_induced_dom
  have hc : Continuous (fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
      Real.exp (Matrix.trace (R.val * M))) :=
    Real.continuous_exp.comp ((hv.matrix_mul continuous_const).matrix_trace)
  have hint : MeasureTheory.Integrable (fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
      Real.exp (Matrix.trace (R.val * M))) μ := by
    refine MeasureTheory.Integrable.of_bound hc.aestronglyMeasurable (Real.exp (entrySum M))
      (MeasureTheory.ae_of_all _ fun R => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (abs_le.1 (OMA.P_mo_428658.trace_bound M R)).2
  have hconst : ∀ c : ℝ, ∫ _ : Matrix.orthogonalGroup (Fin n) ℝ, c ∂μ = c := fun c => by simp
  constructor
  · calc Real.exp (-entrySum M)
        = ∫ _ : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (-entrySum M) ∂μ := (hconst _).symm
      _ ≤ _ := MeasureTheory.integral_mono (MeasureTheory.integrable_const _) hint fun R =>
          Real.exp_le_exp.2 (neg_le_of_abs_le (OMA.P_mo_428658.trace_bound M R))
  · calc _ ≤ ∫ _ : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (entrySum M) ∂μ :=
          MeasureTheory.integral_mono hint (MeasureTheory.integrable_const _) fun R =>
            Real.exp_le_exp.2 (le_of_abs_le (OMA.P_mo_428658.trace_bound M R))
      _ = Real.exp (entrySum M) := hconst _
