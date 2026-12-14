import OMAStatements.S_mo_340060

open OMA.S_mo_340060

namespace OMA.MO340060

/-- Real Dirichlet series for the inverse of the zeta value at a natural number. -/
lemma zeta_inv_real (N : ℕ) (hN : 2 ≤ N) :
    (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ N) *
      (∑' k : ℕ, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ N) = 1 ∧
    riemannZeta (N : ℂ) = (((∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ N : ℝ)) : ℂ) := by
  have hs : (1 : ℝ) < ((N : ℂ)).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast hN
  have h1 : riemannZeta (N : ℂ) = (((∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ N : ℝ)) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one (by omega)]
    have hsum : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ N) := by
      have := Real.summable_one_div_nat_pow.mpr (show 1 < N by omega)
      exact this
    rw [Complex.ofReal_tsum]
    push_cast
    rfl
  have h2 : LSeries (fun k : ℕ => ((ArithmeticFunction.moebius k : ℤ) : ℂ)) (N : ℂ) =
      (((∑' k : ℕ, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ N : ℝ)) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr (fun k => ?_)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [LSeries.term, zero_pow (show N ≠ 0 by omega)]
    · rw [LSeries.term_of_ne_zero hk.ne']
      push_cast
      rw [Complex.cpow_natCast]
  have h3 := LSeries_one_mul_Lseries_moebius hs
  have h4 : LSeries 1 (N : ℂ) = riemannZeta (N : ℂ) := LSeries_one_eq_riemannZeta hs
  refine ⟨?_, h1⟩
  have h5 : (((∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ N : ℝ)) : ℂ) *
      (((∑' k : ℕ, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ N : ℝ)) : ℂ) = 1 := by
    rw [← h1, ← h2, ← h4]
    exact h3
  exact_mod_cast h5

/-- The double series term. -/
noncomputable def a (x : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((ArithmeticFunction.moebius p.2 : ℤ) : ℝ) *
    ((-x / (p.2 : ℝ) ^ 2) ^ (p.1 + 1) / (p.1.factorial : ℝ))

lemma a_bound (x : ℝ) (p : ℕ × ℕ) :
    ‖a x p‖ ≤ (|x| ^ (p.1 + 1) / (p.1.factorial : ℝ)) * (1 / (p.2 : ℝ) ^ 2) := by
  obtain ⟨n, k⟩ := p
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [a]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hm : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := k)
      exact_mod_cast this
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have hk21 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hpow : ((k : ℝ) ^ 2) ≤ ((k : ℝ) ^ 2) ^ (n + 1) := by
      calc ((k : ℝ) ^ 2) = ((k : ℝ) ^ 2) ^ 1 := by rw [pow_one]
        _ ≤ ((k : ℝ) ^ 2) ^ (n + 1) := pow_le_pow_right₀ hk21 (by omega)
    simp only [a, Real.norm_eq_abs]
    rw [abs_mul, abs_div, abs_pow, abs_div, abs_neg, abs_of_pos hk2, abs_of_pos hfac,
      div_pow]
    have h1 : |x| ^ (n + 1) / ((k : ℝ) ^ 2) ^ (n + 1) ≤ |x| ^ (n + 1) * (1 / (k : ℝ) ^ 2) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) hk2 hpow
    have h2 : |x| ^ (n + 1) / ((k : ℝ) ^ 2) ^ (n + 1) / (n.factorial : ℝ) ≤
        |x| ^ (n + 1) * (1 / (k : ℝ) ^ 2) / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right h1 hfac.le
    calc |((ArithmeticFunction.moebius k : ℤ) : ℝ)| *
          (|x| ^ (n + 1) / ((k : ℝ) ^ 2) ^ (n + 1) / (n.factorial : ℝ))
        ≤ 1 * (|x| ^ (n + 1) * (1 / (k : ℝ) ^ 2) / (n.factorial : ℝ)) :=
          mul_le_mul hm h2 (by positivity) zero_le_one
      _ = _ := by ring

lemma a_summable (x : ℝ) : Summable (a x) := by
  have h1 : Summable (fun n : ℕ => |x| ^ (n + 1) / (n.factorial : ℝ)) := by
    have := (Real.summable_pow_div_factorial |x|).mul_left |x|
    refine this.congr (fun n => ?_)
    rw [pow_succ]; ring
  have h2 : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h3 := Summable.mul_of_nonneg h1 h2 (fun n => by positivity) (fun k => by positivity)
  exact Summable.of_norm_bounded h3 (fun p => a_bound x p)

lemma inner_k (x : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => a x (n, k))
      (-x * (((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 *
        Real.exp (-x / (k : ℝ) ^ 2))) := by
  set y : ℝ := -x / (k : ℝ) ^ 2 with hy
  have h : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have h2 := (h.mul_left y).mul_left (((ArithmeticFunction.moebius k : ℤ) : ℝ))
  have hfun : (fun n : ℕ => a x (n, k)) = fun n : ℕ =>
      ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (y * (y ^ n / (n.factorial : ℝ))) := by
    funext n
    simp only [a]
    rw [← hy, pow_succ]
    ring
  have hval : -x * (((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 * Real.exp y) =
      ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (y * Real.exp y) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : (k : ℝ) ^ 2 ≠ 0 := by positivity
      rw [hy]; field_simp
  rw [hfun, hval]
  exact h2

lemma term_eq (x : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) /
        ((riemannZeta (2 * ((n : ℂ) + 1))).re * Real.Gamma ((n : ℝ) + 1)) =
      ∑' k : ℕ, a x (n, k) := by
  obtain ⟨hZM, hz⟩ := zeta_inv_real (2 * n + 2) (by omega)
  have hc : (2 * ((n : ℂ) + 1)) = ((2 * n + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [hc, hz, Complex.ofReal_re, Real.Gamma_nat_eq_factorial]
  have hinv : (∑' k : ℕ, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ (2 * n + 2)) =
      (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (2 * n + 2))⁻¹ :=
    eq_inv_of_mul_eq_one_right hZM
  have hpt : ∀ k : ℕ, a x (n, k) = ((-1 : ℝ) ^ (n + 1) * x ^ (n + 1) / (n.factorial : ℝ)) *
      (((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ (2 * n + 2)) := by
    intro k
    have : (-x / (k : ℝ) ^ 2) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) / (k : ℝ) ^ (2 * n + 2) := by
      rw [div_pow, ← pow_mul, show 2 * (n + 1) = 2 * n + 2 by ring, neg_pow]
    simp only [a]
    rw [this]
    ring
  rw [tsum_congr hpt, tsum_mul_left, hinv]
  ring

lemma c_summable (x : ℝ) :
    Summable (fun k : ℕ => ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 *
      Real.exp (-x / (k : ℝ) ^ 2)) := by
  have h2 : Summable (fun k : ℕ => Real.exp |x| * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  refine Summable.of_norm_bounded h2 (fun k => ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hm : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := k)
      exact_mod_cast this
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk2' : (0 : ℝ) < (k : ℝ) ^ 2 := by linarith
    have he : Real.exp (-x / (k : ℝ) ^ 2) ≤ Real.exp |x| := by
      apply Real.exp_le_exp.mpr
      have h1 : -x / (k : ℝ) ^ 2 ≤ |-x| / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (le_abs_self _) hk2'.le
      have h2 : |-x| / (k : ℝ) ^ 2 ≤ |x| := by
        rw [abs_neg]
        exact div_le_self (abs_nonneg _) hk2
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hk2', abs_of_pos (Real.exp_pos _)]
    calc |((ArithmeticFunction.moebius k : ℤ) : ℝ)| / (k : ℝ) ^ 2 * Real.exp (-x / (k : ℝ) ^ 2)
        ≤ 1 / (k : ℝ) ^ 2 * Real.exp |x| :=
          mul_le_mul (div_le_div_of_nonneg_right hm hk2'.le) he (Real.exp_pos _).le
            (by positivity)
      _ = _ := by ring

end OMA.MO340060

open OMA.MO340060
theorem OMA.solution : type_of% @OMA.S_mo_340060.main := by
  intro x
  refine ⟨c_summable x, ?_⟩
  have hs := a_summable x
  have hf : HasSum (fun n : ℕ => ∑' k : ℕ, a x (n, k)) (∑' p, a x p) :=
    hs.hasSum.prod_fiberwise (fun n => (hs.prod_factor n).hasSum)
  have hcomm : ∑' n : ℕ, ∑' k : ℕ, a x (n, k) = ∑' k : ℕ, ∑' n : ℕ, a x (n, k) :=
    (Summable.tsum_comm (f := fun n k => a x (n, k)) hs).symm
  have htot : ∑' p, a x p = ∑' n : ℕ, ∑' k : ℕ, a x (n, k) := hs.tsum_prod
  have hinner : ∑' k : ℕ, ∑' n : ℕ, a x (n, k) = -x * ∑' k : ℕ,
      ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) ^ 2 * Real.exp (-x / (k : ℝ) ^ 2) := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun k => (inner_k x k).tsum_eq)
  rw [htot, hcomm, hinner] at hf
  have hfun : (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) / ((riemannZeta (2 * ((n : ℂ) + 1))).re * Real.Gamma ((n : ℝ) + 1))) = fun n : ℕ => ∑' k : ℕ, a x (n, k) := funext (term_eq x)
  rw [hfun]
  exact hf
