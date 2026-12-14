import OMAStatements.S_mo_203826
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_203826.main := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Saks continuity for L^1 functions
    intro α _ μ f hf φ M hφ_int hφ_bdd hφ_lim
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hM_le : M ≤ M' := le_max_left M 1
    let g : ℕ → α → ℝ := fun R x => max 0 (|f x| - (R : ℝ))
    have hg_meas : ∀ R : ℕ, AEStronglyMeasurable (g R) μ := fun R =>
      (continuous_const.max (continuous_abs.sub continuous_const)).comp_aestronglyMeasurable
        hf.aestronglyMeasurable
    have hg_bdd : ∀ R : ℕ, ∀ᵐ x ∂μ, ‖g R x‖ ≤ |f x| := by
      intro R
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) R])
    have hg_lim : ∀ᵐ x ∂μ, Tendsto (fun R : ℕ => g R x) atTop (nhds 0) := by
      filter_upwards with x
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈|f x|⌉₊) fun R hR => ?_
      have hle : |f x| ≤ (R : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hR)
      exact max_eq_left (by linarith)
    have hint_g_lim : Tendsto (fun R : ℕ => ∫ x, g R x ∂μ) atTop (nhds 0) := by
      have h := tendsto_integral_of_dominated_convergence (fun x => |f x|) hg_meas hf.abs hg_bdd hg_lim
      simpa using h
    have hε1 : 0 < ε / (2 * M') := by positivity
    obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hint_g_lim (ε / (2 * M')) hε1)
    have hR_int : ∫ x, g R x ∂μ < ε / (2 * M') := by
      have h1 := hR R le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => le_max_left _ _))] at h1
      exact h1
    have hε2 : 0 < ε / (2 * ((R : ℝ) + 1)) := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / (2 * ((R : ℝ) + 1))) hε2
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hφ_n : ∫ x, |φ n x| ∂μ < ε / (2 * ((R : ℝ) + 1)) := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))] at h1
      exact h1
    have hg_int : Integrable (g R) μ := hf.abs.mono' (hg_meas R) (hg_bdd R)
    have hfφ_int : Integrable (fun x => f x * φ n x) μ := by
      have hmeas : AEStronglyMeasurable (fun x => f x * φ n x) μ :=
        hf.aestronglyMeasurable.mul (hφ_int n).aestronglyMeasurable
      refine (hf.abs.const_mul M').mono' hmeas ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |φ n x| ≤ M' := le_trans (hφ_bdd n x) hM_le
      nlinarith [abs_nonneg (f x)]
    have hpt : ∀ x, |f x * φ n x| ≤ M' * g R x + ((R : ℝ) + 1) * |φ n x| := by
      intro x
      rw [abs_mul]
      have hf_le : |f x| ≤ g R x + ((R : ℝ) + 1) := by
        have : |f x| - (R : ℝ) ≤ g R x := le_max_right _ _
        linarith
      have hφ_le : |φ n x| ≤ M' := le_trans (hφ_bdd n x) hM_le
      have hg_nn : 0 ≤ g R x := le_max_left _ _
      have hφ_nn : 0 ≤ |φ n x| := abs_nonneg _
      nlinarith
    have hbound : |∫ x, f x * φ n x ∂μ| ≤
        M' * (∫ x, g R x ∂μ) + ((R : ℝ) + 1) * (∫ x, |φ n x| ∂μ) := by
      calc |∫ x, f x * φ n x ∂μ|
          ≤ ∫ x, |f x * φ n x| ∂μ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x * φ n x)
        _ ≤ ∫ x, (M' * g R x + ((R : ℝ) + 1) * |φ n x|) ∂μ :=
            integral_mono hfφ_int.abs ((hg_int.const_mul M').add ((hφ_int n).abs.const_mul _)) hpt
        _ = M' * (∫ x, g R x ∂μ) + ((R : ℝ) + 1) * (∫ x, |φ n x| ∂μ) := by
            rw [integral_add (hg_int.const_mul M') ((hφ_int n).abs.const_mul _),
              integral_const_mul, integral_const_mul]
    have hterm1 : M' * (∫ x, g R x ∂μ) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hR_int hM'_pos
      have heq : M' * (ε / (2 * M')) = ε / 2 := by field_simp
      linarith
    have hterm2 : ((R : ℝ) + 1) * (∫ x, |φ n x| ∂μ) < ε / 2 := by
      have hR1_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
      have := mul_lt_mul_of_pos_left hφ_n hR1_pos
      have heq : ((R : ℝ) + 1) * (ε / (2 * ((R : ℝ) + 1))) = ε / 2 := by field_simp
      linarith
    linarith
  · -- Part 2: Tent functions separating δ_0
    let φ : ℕ → ℝ → ℝ := fun n x => max 0 (1 - ((n : ℝ) + 1) * |x|)
    have hcont : ∀ n, Continuous (φ n) := fun n => by fun_prop
    have hsupp : ∀ n x, x ∉ Set.Icc (-1 : ℝ) 1 → φ n x = 0 := by
      intro n x hx
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      have habs : 1 < |x| := by
        rcases hx with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hle : 1 - ((n : ℝ) + 1) * |x| ≤ 0 := by
        have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      exact max_eq_left hle
    have hbdd : ∀ n x, |φ n x| ≤ 1 := by
      intro n x
      have h0 : 0 ≤ φ n x := le_max_left _ _
      have h1 : φ n x ≤ 1 := max_le (by norm_num) (by
        have : 0 ≤ ((n : ℝ) + 1) * |x| := by positivity
        linarith)
      rw [abs_of_nonneg h0]
      exact h1
    have hdom : ∀ n x, |φ n x| ≤
        Set.indicator (Set.Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) (fun _ => (1 : ℝ)) x := by
      intro n x
      by_cases hx : x ∈ Set.Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))
      · rw [Set.indicator_of_mem hx]
        exact hbdd n x
      · rw [Set.indicator_of_notMem hx]
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        simp only [Set.mem_Icc, not_and_or, not_le] at hx
        have habs : 1 / ((n : ℝ) + 1) < |x| := by
          rcases hx with hlt | hgt
          · rw [abs_of_neg (by
              have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith)]
            linarith
          · rw [abs_of_pos (by
              have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith)]
            exact hgt
        have hmul : 1 < ((n : ℝ) + 1) * |x| := by
          have := (div_lt_iff₀ hn_pos).mp habs
          linarith
        have hφ0 : φ n x = 0 := max_eq_left (by linarith)
        simp [hφ0]
    have hint : ∀ n, Integrable (φ n) volume := by
      intro n
      have hind_int : Integrable
          (Set.indicator (Set.Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) (fun _ => (1 : ℝ)))
          volume :=
        (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      refine hind_int.mono' (hcont n).aestronglyMeasurable ?_
      filter_upwards with x
      simpa [Real.norm_eq_abs] using hdom n x
    refine ⟨φ, hcont, hint, hsupp, hbdd, fun n => by simp [φ], ?_⟩
    have hupper : ∀ n, ∫ x, |φ n x| ∂volume ≤ 2 / ((n : ℝ) + 1) := by
      intro n
      have hind_int : Integrable
          (Set.indicator (Set.Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) (fun _ => (1 : ℝ)))
          volume :=
        (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      calc ∫ x, |φ n x| ∂volume
          ≤ ∫ x, Set.indicator (Set.Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)))
              (fun _ => (1 : ℝ)) x ∂volume :=
            integral_mono (hint n).abs hind_int (hdom n)
        _ = (volume (Set.Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)))).toReal := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]; rfl
        _ = 2 / ((n : ℝ) + 1) := by
            rw [Real.volume_Icc, ENNReal.toReal_ofReal (by
              have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith)]
            ring
    refine squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) hupper ?_
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) := by
      have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv] using hinv.const_mul (2 : ℝ)
    exact h1
