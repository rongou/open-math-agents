import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R40.H2.R3.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R40.H2.R3.H1.R1.H1.R1
-- Credit: @MatEE404
-- H2: for c, eps > 0 the series sum_j exp(-c j^eps) converges.
-- Proof: pick n with n eps >= 2; exp y >= y^n / n! gives exp(-c x^eps) <= n! / (c^n x^(n eps))
-- <= (n! / c^n) / x^2 for x = j + 1 >= 1; compare with sum 1/(j+1)^2.

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1_H1_R1.H2 := by
  intro c ε hc hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 / ε ≤ n := exists_nat_ge _
  have hnε : 2 ≤ (n : ℝ) * ε := by rwa [div_le_iff₀ hε] at hn
  rw [← summable_nat_add_iff 1]
  have hs : Summable (fun j : ℕ => ((n.factorial : ℝ) / c ^ n) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left _
  refine Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) (fun j => ?_) hs
  have hx1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hx0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by linarith
  have hy : 0 ≤ c * ((j + 1 : ℕ) : ℝ) ^ ε := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hy n
  have h2 : ((j + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ ((n : ℝ) * ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 hnε
  have h3 : (((j + 1 : ℕ) : ℝ) ^ ε) ^ n = ((j + 1 : ℕ) : ℝ) ^ ((n : ℝ) * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, mul_comm]
  have h4 : ((j + 1 : ℕ) : ℝ) ^ (2 : ℝ) = ((j + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
    exact Real.rpow_two _
  have hc' : 0 < c ^ n := by positivity
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hpos : 0 < (c * ((j + 1 : ℕ) : ℝ) ^ ε) ^ n / n.factorial := by positivity
  rw [neg_mul, Real.exp_neg]
  calc (Real.exp (c * ((j + 1 : ℕ) : ℝ) ^ ε))⁻¹
      ≤ ((c * ((j + 1 : ℕ) : ℝ) ^ ε) ^ n / n.factorial)⁻¹ := inv_anti₀ hpos h1
    _ = n.factorial / (c ^ n * ((j + 1 : ℕ) : ℝ) ^ ((n : ℝ) * ε)) := by
        rw [mul_pow, h3, inv_div]
    _ ≤ n.factorial / (c ^ n * ((j + 1 : ℕ) : ℝ) ^ (2 : ℕ)) := by
        apply div_le_div_of_nonneg_left hf.le (by positivity)
        exact mul_le_mul_of_nonneg_left (h4 ▸ h2) hc'.le
    _ = ((n.factorial : ℝ) / c ^ n) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
        field_simp
