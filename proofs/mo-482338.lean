import OMAStatements.S_mo_482338
open Filter OMA.S_mo_482338
open scoped Topology
private lemma shiftSin (n x : ℝ) (a : ℤ) :
    |Real.sin (n * Real.pi * x)| = |Real.sin ((n*x-a)*Real.pi)| := by
  rw [show (n*x-a)*Real.pi = n*Real.pi*x-a*Real.pi by ring, Real.sin_sub_int_mul_pi, abs_mul]
  simp

private lemma dist_eq {n : ℝ} (hn : 0 < n) (x : ℝ) (a : ℤ) :
    |n*x-a| = n * |x-a/n| := by
  rw [show n*x-a = n*(x-a/n) by field_simp, abs_mul, abs_of_pos hn]

theorem OMA.solution : type_of% @OMA.S_mo_482338.main := by
  intro x
  constructor
  · rintro ⟨c, hc, h⟩
    apply Summable.of_norm_bounded_eventually_nat
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left ((2*c)⁻¹))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    let a := round ((n:ℝ)*x)
    have ha : |(n:ℝ)*x-a| ≤ 1/2 := abs_sub_round _
    have hpi := Real.pi_pos
    have hj := Real.mul_abs_le_abs_sin (x := ((n:ℝ)*x-a)*Real.pi) (by
      rw [abs_mul, abs_of_pos hpi]; nlinarith [mul_le_mul_of_nonneg_right ha hpi.le])
    rw [abs_mul, abs_of_pos hpi] at hj
    rw [← shiftSin] at hj
    have hc' := h n hn a
    have hden : 2*c*(n:ℝ)^2 ≤ (n:ℝ)^3*|Real.sin (n*Real.pi*x)| := by
      have hlow : 2 * |(n:ℝ)*x-a| ≤ |Real.sin (n*Real.pi*x)| := by
        convert hj using 1 <;> field_simp
      rw [dist_eq hn' x a] at hlow
      nlinarith [mul_le_mul_of_nonneg_right hlow (show 0 ≤ (n:ℝ)^3 by positivity),
        mul_le_mul_of_nonneg_right hc' (show 0 ≤ 2*(n:ℝ)^2 by positivity)]
    simp only [term, Real.norm_eq_abs, abs_abs, abs_div, abs_one, abs_mul, abs_pow, abs_of_pos hn']
    calc
      _ ≤ 1 / (2*c*(n:ℝ)^2) := one_div_le_one_div_of_le (by positivity) hden
      _ = _ := by ring

  · intro hx hs
    have hsmall : ∀ᶠ n in atTop, |term x n| < 1 := by
      have ht := hs.tendsto_atTop_zero
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp ht 1 (by norm_num))
    obtain ⟨n, ⟨a, ha, he⟩, hn, ht⟩ :=
      ((hx.frequently_exists_num 5).and_eventually ((eventually_ge_atTop (4:ℕ)).and hsmall)).exists
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hpi := Real.pi_pos
    have hsin : Real.sin (n * Real.pi * x) ≠ 0 := by
      intro hz
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hz
      apply hx.irrational.ne_rational k (n:ℤ)
      push_cast
      apply (eq_div_iff hn'.ne').2
      nlinarith [mul_right_cancel₀ hpi.ne' (show (x*(n:ℝ))*Real.pi = k*Real.pi by linarith [hk] <;> ring_nf at * <;> linarith)]
    have hupper : |Real.sin (n*Real.pi*x)| ≤ (n:ℝ) * |x-a/n| * Real.pi := by
      rw [shiftSin _ _ a, ← dist_eq hn']
      simpa only [abs_mul, abs_of_pos hpi] using (Real.abs_sin_le_abs (x := ((n:ℝ)*x-a)*Real.pi))
    have hval : (n:ℝ)^3*|Real.sin (n*Real.pi*x)| < 1 := by
      have he' := (lt_div_iff₀ (show 0 < (n:ℝ)^5 by positivity)).mp he
      have hp : Real.pi < (n:ℝ) := by linarith [Real.pi_lt_four, (show (4:ℝ) ≤ n by exact_mod_cast hn)]
      by_contra! hbad
      nlinarith [mul_le_mul_of_nonneg_left hupper (show 0 ≤ (n:ℝ)^4 by positivity),
        mul_le_mul_of_nonneg_left hbad hn'.le, mul_lt_mul_of_pos_right he' hpi]
    simp only [term, abs_div, abs_one, abs_mul, abs_pow, abs_of_pos hn'] at ht
    have hh := (div_lt_iff₀ (mul_pos (pow_pos hn' 3) (abs_pos.mpr hsin))).mp ht
    linarith

