import OMAStatements.S_mo_443033

namespace OMA.S_mo_443033_Disproof

open Matrix Real

private def q0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private def q1 : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

private lemma q2 (z : ℂ) :
    q1 (NormedSpace.exp z) = NormedSpace.exp (q1 z) := by
  have hc : Continuous q1 := q1.toLinearMap.continuous_of_finiteDimensional
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • z ^ n) (NormedSpace.exp z) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) z
  have h2 : HasSum (fun n : ℕ => q1 (((n.factorial : ℚ)⁻¹) • z ^ n))
      (q1 (NormedSpace.exp z)) :=
    h1.map q1.toLinearMap.toAddMonoidHom hc
  have h2' : HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (q1 z) ^ n)
      (q1 (NormedSpace.exp z)) := by
    have heq : (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (q1 z) ^ n) =
        (fun n : ℕ => q1 (((n.factorial : ℚ)⁻¹) • z ^ n)) := by
      funext n
      rw [map_rat_smul, map_pow]
    rw [heq]
    exact h2
  conv_rhs => rw [NormedSpace.exp_eq_tsum_rat]
  exact h2'.tsum_eq.symm

private lemma q3 (z : ℂ) :
    NormedSpace.exp z = Complex.exp z := by
  have hlim : Filter.Tendsto (fun n => ∑ m ∈ Finset.range n, z ^ m / m.factorial)
      Filter.atTop (nhds (Complex.exp z)) := by
    rw [Complex.exp, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := CauSeq.equiv_lim (Complex.exp' z) ε hε
    exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact hN n hn⟩
  rw [NormedSpace.exp_eq_tsum_div]
  exact tendsto_nhds_unique (NormedSpace.expSeries_div_summable z).hasSum.tendsto_sum_nat hlim

private lemma q4 (r : ℝ) :
    NormedSpace.exp (-(r) • q0) = !![Real.cos r, Real.sin r; -Real.sin r, Real.cos r] := by
  have harg : q1 (-(r : ℂ) * Complex.I) = -(r) • q0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q1, q0]
  rw [← harg, ← q2, q3]
  have hcexp : Complex.exp (-(r : ℂ) * Complex.I) =
      Complex.cos (-r) + Complex.sin (-r) * Complex.I := by
    simpa [neg_mul] using Complex.exp_mul_I (-(r : ℂ))
  rw [hcexp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q1, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma q5 (r : ℝ) :
    NormedSpace.exp (-(r) • q0.transpose) =
      !![Real.cos r, -Real.sin r; Real.sin r, Real.cos r] := by
  have htr : q0.transpose = -q0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q0]
  rw [htr, smul_neg, neg_smul, neg_neg]
  have h := q4 (-r)
  simpa [Real.cos_neg, Real.sin_neg] using h

private lemma q6 {a : ℝ} (ha : 0 ≤ a) : (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

private lemma q7 : (q0 + q0.transpose).PosSemidef := by
  have h : q0 + q0.transpose = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q0]
  rw [h]
  exact Matrix.PosSemidef.zero

private lemma q8 : Real.cos (3 * (Real.pi / 2)) = 0 := by
  have h : 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

private lemma q9 : Real.sin (3 * (Real.pi / 2)) = -1 := by
  have h : 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_two]

private lemma q10 : Real.cos (5 * (Real.pi / 2)) = 0 := by
  have h : 5 * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi, Real.cos_pi_div_two]

private lemma q11 : Real.sin (5 * (Real.pi / 2)) = 1 := by
  have h : 5 * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi, Real.sin_pi_div_two]

end OMA.S_mo_443033_Disproof

open OMA.S_mo_443033 OMA.S_mo_443033_Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443033.main) := by
  intro hmain
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  set c : ℝ := (Real.pi / 2) ^ 2
  have hc : 0 < c := by positivity
  let t : Fin 3 → ℝ := ![0, 9 * c, 25 * c]
  let x : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, -1], ![0, 1]]
  have hnn := hmain 2 (by norm_num) q0 (1 / 2) (by norm_num) (by norm_num)
    q7 3 t x
  have h01_lt : t 0 < t 1 := by simp [t]; linarith
  have h12_lt : t 1 < t 2 := by simp [t]; linarith
  have h02_lt : t 0 < t 2 := by simp [t]; linarith
  have hd10 : |t 1 - t 0| ^ (1 / 2 : ℝ) = 3 * (Real.pi / 2) := by
    have h1 : |t 1 - t 0| = (3 * (Real.pi / 2)) ^ (2 : ℕ) := by
      simp only [t, c, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      rw [abs_of_nonneg (by positivity)]
      ring
    rw [h1, q6 (by positivity)]
  have hd01 : |t 0 - t 1| ^ (1 / 2 : ℝ) = 3 * (Real.pi / 2) := by
    rw [abs_sub_comm]; exact hd10
  have hd21 : |t 2 - t 1| ^ (1 / 2 : ℝ) = 2 * Real.pi := by
    have h1 : |t 2 - t 1| = (2 * Real.pi) ^ (2 : ℕ) := by
      simp only [t, c, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.tail_cons, Matrix.head_cons]
      rw [show (25 * (Real.pi / 2) ^ 2 - 9 * (Real.pi / 2) ^ 2 : ℝ) = (2 * Real.pi) ^ 2 by ring]
      rw [abs_of_nonneg (by positivity)]
    rw [h1, q6 (by positivity)]
  have hd12 : |t 1 - t 2| ^ (1 / 2 : ℝ) = 2 * Real.pi := by
    rw [abs_sub_comm]; exact hd21
  have hd20 : |t 2 - t 0| ^ (1 / 2 : ℝ) = 5 * (Real.pi / 2) := by
    have h1 : |t 2 - t 0| = (5 * (Real.pi / 2)) ^ (2 : ℕ) := by
      simp only [t, c, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons,
        sub_zero]
      rw [abs_of_nonneg (by positivity)]
      ring
    rw [h1, q6 (by positivity)]
  have hd02 : |t 0 - t 2| ^ (1 / 2 : ℝ) = 5 * (Real.pi / 2) := by
    rw [abs_sub_comm]; exact hd20
  have hk00 : kernel q0 (1 / 2) (t 0) (t 0) = 1 := by simp [kernel]
  have hk11 : kernel q0 (1 / 2) (t 1) (t 1) = 1 := by simp [kernel]
  have hk22 : kernel q0 (1 / 2) (t 2) (t 2) = 1 := by simp [kernel]
  have hk10 : kernel q0 (1 / 2) (t 1) (t 0) = !![0, -1; 1, 0] := by
    rw [kernel, if_neg (ne_of_gt h01_lt), if_pos h01_lt, hd10, q4,
      q8, q9]
    norm_num
  have hk01 : kernel q0 (1 / 2) (t 0) (t 1) = !![0, 1; -1, 0] := by
    rw [kernel, if_neg (ne_of_lt h01_lt), if_neg (not_lt.mpr (le_of_lt h01_lt)), hd01,
      q5, q8, q9]
    norm_num
  have hk21 : kernel q0 (1 / 2) (t 2) (t 1) = !![1, 0; 0, 1] := by
    rw [kernel, if_neg (ne_of_gt h12_lt), if_pos h12_lt, hd21, q4,
      Real.cos_two_pi, Real.sin_two_pi]
    norm_num
  have hk12 : kernel q0 (1 / 2) (t 1) (t 2) = !![1, 0; 0, 1] := by
    rw [kernel, if_neg (ne_of_lt h12_lt), if_neg (not_lt.mpr (le_of_lt h12_lt)), hd12,
      q5, Real.cos_two_pi, Real.sin_two_pi]
    norm_num
  have hk20 : kernel q0 (1 / 2) (t 2) (t 0) = !![0, 1; -1, 0] := by
    rw [kernel, if_neg (ne_of_gt h02_lt), if_pos h02_lt, hd20, q4,
      q10, q11]
  have hk02 : kernel q0 (1 / 2) (t 0) (t 2) = !![0, -1; 1, 0] := by
    rw [kernel, if_neg (ne_of_lt h02_lt), if_neg (not_lt.mpr (le_of_lt h02_lt)), hd02,
      q5, q10, q11]
  simp only [Fin.sum_univ_three, hk00, hk11, hk22, hk10, hk01, hk21, hk12, hk20, hk02] at hnn
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnn
  norm_num at hnn
