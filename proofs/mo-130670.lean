import OMAStatements.S_mo_130670

open OMA.S_mo_130670
open scoped NNReal Matrix BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_130670.main := by
  classical
  intro n β A B p E hcard hout hin hne
  let d : Fin n × Fin n → ℝ := fun e => (B e.1 e.2 - A e.1 e.2) * p e.2
  let v : Fin n × Fin n → Fin n → ℝ := fun e => Pi.single e.1 (d e)
  have hv : (B - A) *ᵥ p = ∑ e ∈ E, v e := by
    have hfull : (∑ e ∈ E, v e) = ∑ e : Fin n × Fin n, v e := by
      apply Finset.sum_subset (Finset.subset_univ E)
      intro e _ he
      have hd : d e = 0 := by simp [d, hout e he]
      simp [v, hd]
    rw [hfull, Fintype.sum_prod_type]
    funext i
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [Matrix.sub_apply, Finset.sum_apply]
    symm
    rw [Finset.sum_eq_single i]
    · simp [v, d]
    · intro j _ hj
      simp [v, Pi.single_eq_of_ne hj.symm]
    · simp
  have hbound (e : Fin n × Fin n) (he : e ∈ E) :
      |d e| ≤ 2 * (weight A p e : ℝ) := by
    have h := hin e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    change |d e| ≤ 2 * |A e.1 e.2 * p e.2|
    rcases h with h | h | h
    · have hd : d e = -(A e.1 e.2 * p e.2) := by simp [d, h]
      rw [hd, abs_neg]
      linarith [abs_nonneg (A e.1 e.2 * p e.2)]
    · have hd : d e = -(2 * (A e.1 e.2 * p e.2)) := by simp only [d, h]; ring
      rw [hd, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · have hd : d e = A e.1 e.2 * p e.2 := by simp only [d, h]; ring
      rw [hd]
      linarith [abs_nonneg (A e.1 e.2 * p e.2)]
  have hw : (∑ e ∈ E, weight A p e) ≤ largestWeight A p β := by
    unfold largestWeight
    apply Finset.le_sup (f := fun S => ∑ e ∈ S, weight A p e)
    simp [hcard]
  have hw' : (∑ e ∈ E, (weight A p e : ℝ)) ≤ largestWeight A p β := by
    exact_mod_cast hw
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [hv, WithLp.toLp_sum]
  calc
    ‖∑ e ∈ E, WithLp.toLp 2 (v e)‖ ≤ ∑ e ∈ E, ‖WithLp.toLp 2 (v e)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ e ∈ E, 2 * (weight A p e : ℝ) := by
      apply Finset.sum_le_sum
      intro e he
      simpa [v, PiLp.norm_toLp_single, Real.norm_eq_abs] using hbound e he
    _ = 2 * ∑ e ∈ E, (weight A p e : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 2 * largestWeight A p β := by linarith
