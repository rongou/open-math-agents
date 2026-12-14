import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1

open MeasureTheory Set

lemma integral_exp_Icc (a t : ℝ) (ht : 0 ≤ t) (ha : 0 < a) (K : ℝ) :
    ∫ r in Icc (0:ℝ) t, K * Real.exp (a * r) = K * (Real.exp (a*t) - 1) / a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun r => Real.exp r) ha.ne', integral_exp]
  simp
  field_simp

lemma step {X : Type*} (D C U K : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hK : 0 ≤ K) (u : ℝ → X → ℝ)
    (hu : ∀ g : ℝ → ℝ, Continuous g →
        (∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤g t) →
        ∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤D+C*(∫ r in Icc (0:ℝ) t, 1+g r))
    (hb : ∀ t∈Icc (0:ℝ) U, ∀ x, u t x ≤ K * Real.exp ((2*C+1) * t) - 1) :
    ∀ t∈Icc (0:ℝ) U, ∀ x, u t x ≤ ((D+1) + K/2) * Real.exp ((2*C+1) * t) - 1 := by
  intro t ht x
  have h := hu (fun r => K * Real.exp ((2*C+1) * r) - 1) (by fun_prop) hb t ht x
  have hfun : (fun r => 1 + (K * Real.exp ((2*C+1) * r) - 1)) = fun r => K * Real.exp ((2*C+1) * r) := by
    funext r; ring
  simp only [hfun] at h
  have hl : (0:ℝ) < 2*C+1 := by linarith
  rw [integral_exp_Icc _ _ ht.1 hl] at h
  have he : 1 ≤ Real.exp ((2*C+1) * t) := Real.one_le_exp (mul_nonneg hl.le ht.1)
  have h2 : C * (K * (Real.exp ((2*C+1)*t) - 1) / (2*C+1)) ≤ K/2 * Real.exp ((2*C+1) * t) := by
    rw [mul_div_assoc', div_le_iff₀ hl]
    have : 0 ≤ K * Real.exp ((2*C+1) * t) := mul_nonneg hK (by positivity)
    nlinarith
  nlinarith

lemma iter {X : Type*} (D C U L : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hL : 0 ≤ L) (u : ℝ → X → ℝ)
    (hL' : ∀ t∈Icc (0:ℝ) U, ∀ x, u t x ≤ L)
    (hu : ∀ g : ℝ → ℝ, Continuous g →
        (∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤g t) →
        ∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤D+C*(∫ r in Icc (0:ℝ) t, 1+g r)) (n : ℕ) :
    ∀ t∈Icc (0:ℝ) U, ∀ x, u t x ≤ (2*(D+1) + (L+1)/2^n) * Real.exp ((2*C+1) * t) - 1 := by
  induction n with
  | zero =>
    intro t ht x
    have he : 1 ≤ Real.exp ((2*C+1) * t) := Real.one_le_exp (mul_nonneg (by linarith) ht.1)
    have := hL' t ht x
    simp only [pow_zero, div_one]
    nlinarith
  | succ n ih =>
    have h := step D C U _ hD hC (by positivity) u hu ih
    intro t ht x
    have e : (D+1) + (2*(D+1) + (L+1)/2^n)/2 = 2*(D+1) + (L+1)/2^(n+1) := by
      rw [pow_succ]; field_simp; ring
    rw [← e]; exact h t ht x

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro D C H hD hC
  refine ⟨2*(D+1) * Real.exp ((2*C+1) * max H 0), by positivity, ?_⟩
  intro U hU u ⟨L, hL, hL'⟩ hu t ht x
  set E := Real.exp ((2*C+1) * t)
  have hE : 0 < E := Real.exp_pos _
  have hmono : E ≤ Real.exp ((2*C+1) * max H 0) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact le_trans ht.2 (le_trans hU (le_max_left _ _))
  have key : u t x ≤ 2*(D+1) * E := by
    by_contra hc
    rw [not_le] at hc
    have hB : 0 < (L+1) * E := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hc) hB) (by norm_num : (1/2:ℝ) < 1)
    have h := iter D C U L hD hC hL u hL' hu n t ht x
    rw [lt_div_iff₀ hB] at hn
    have : (L+1)/2^n * E = (1/2)^n * ((L+1) * E) := by
      rw [one_div_pow]; field_simp
    nlinarith
  have := mul_le_mul_of_nonneg_left hmono (by linarith : (0:ℝ) ≤ 2*(D+1))
  linarith
