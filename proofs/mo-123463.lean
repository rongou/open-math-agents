import OMAStatements.S_mo_123463
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.Basic

open OMA.S_mo_123463 Filter

theorem OMA.solution : type_of% @OMA.S_mo_123463.main := by
  intro m hm x₀ C δ c R hδ hR
  constructor
  · have hterm_lim : ∀ k : Fin m,
        Tendsto
          (fun t : ℝ => (c k / (k.val.factorial : ℝ)) * t ^ k.val / t ^ (m - 1))
          atTop
          (nhds (if k.val = m - 1 then c k / (k.val.factorial : ℝ) else 0)) := by
      intro k
      by_cases hk : k.val = m - 1
      · simp only [hk, ↓reduceIte]
        have hev : (fun t : ℝ => (c k / ((m - 1).factorial : ℝ)) * t ^ (m - 1) / t ^ (m - 1)) =ᶠ[atTop]
            fun _ => c k / ((m - 1).factorial : ℝ) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hne : t ^ (m - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt ht)
          exact mul_div_cancel_right₀ _ hne
        exact tendsto_const_nhds.congr' hev.symm
      · simp only [hk, ↓reduceIte]
        have hlt : k.val < m - 1 := by omega
        have hd : 1 ≤ m - 1 - k.val := by omega
        have hev : (fun t : ℝ => (c k / (k.val.factorial : ℝ)) * t ^ k.val / t ^ (m - 1)) =ᶠ[atTop]
            fun t => (c k / (k.val.factorial : ℝ)) * (t ^ (m - 1 - k.val))⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have htne : t ≠ 0 := ne_of_gt ht
          have hsplit : t ^ (m - 1) = t ^ k.val * t ^ (m - 1 - k.val) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hsplit]
          field_simp [htne]
        have hpow_top : Tendsto (fun t : ℝ => t ^ (m - 1 - k.val)) atTop atTop :=
          tendsto_pow_atTop (by omega)
        have hinv_zero : Tendsto (fun t : ℝ => (t ^ (m - 1 - k.val))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp hpow_top
        have hmul_zero : Tendsto
            (fun t : ℝ => (c k / (k.val.factorial : ℝ)) * (t ^ (m - 1 - k.val))⁻¹)
            atTop (nhds 0) := by
          simpa using hinv_zero.const_mul (c k / (k.val.factorial : ℝ))
        exact hmul_zero.congr' hev.symm
    have hsum_lim :
        Tendsto
          (fun t : ℝ => ∑ k : Fin m, (c k / (k.val.factorial : ℝ)) * t ^ k.val / t ^ (m - 1))
          atTop
          (nhds (∑ k : Fin m, if k.val = m - 1 then c k / (k.val.factorial : ℝ) else 0)) :=
      tendsto_finsetSum Finset.univ (fun k _ => hterm_lim k)
    have hsum_eq :
        (∑ k : Fin m, if k.val = m - 1 then c k / (k.val.factorial : ℝ) else 0) =
          c ⟨m - 1, by omega⟩ / ((m - 1).factorial : ℝ) := by
      have hite : ∀ k : Fin m,
          (if k.val = m - 1 then c k / (k.val.factorial : ℝ) else 0) =
            if k = ⟨m - 1, by omega⟩ then c k / (k.val.factorial : ℝ) else 0 := by
        intro k
        by_cases hk : k = ⟨m - 1, by omega⟩
        · subst hk; simp
        · have hk' : k.val ≠ m - 1 := fun h => hk (Fin.ext h)
          simp [hk, hk']
      simp_rw [hite]
      simp
    rw [hsum_eq] at hsum_lim
    have hrem_lim :
        Tendsto (fun t : ℝ => R t / (Real.exp (x₀ * t) * t ^ (m - 1))) atTop (nhds 0) := by
      have hexp_lim : Tendsto (fun t : ℝ => C * Real.exp (-(δ * t))) atTop (nhds 0) := by
        have hlin : Tendsto (fun t : ℝ => δ * t) atTop atTop :=
          Tendsto.const_mul_atTop hδ tendsto_id
        have hexp : Tendsto (fun t : ℝ => Real.exp (-(δ * t))) atTop (nhds 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
        simpa using hexp.const_mul C
      refine squeeze_zero_norm' ?_ hexp_lim
      filter_upwards [hR, eventually_ge_atTop (1 : ℝ)] with t hRt ht1
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _)]
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have hpow_ge : (1 : ℝ) ≤ t ^ (m - 1) := one_le_pow₀ ht1
      have hpow_pos : 0 < t ^ (m - 1) := lt_of_lt_of_le zero_lt_one hpow_ge
      rw [abs_of_pos hpow_pos]
      have hexp_eq : Real.exp ((x₀ - δ) * t) / Real.exp (x₀ * t) = Real.exp (-(δ * t)) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      calc
        |R t| / (Real.exp (x₀ * t) * t ^ (m - 1))
          ≤ (C * Real.exp ((x₀ - δ) * t)) / (Real.exp (x₀ * t) * t ^ (m - 1)) :=
            div_le_div_of_nonneg_right hRt (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hpow_pos))
        _ ≤ (C * Real.exp ((x₀ - δ) * t)) / (Real.exp (x₀ * t) * 1) := by
            have hC_nn : 0 ≤ C * Real.exp ((x₀ - δ) * t) := le_trans (abs_nonneg _) hRt
            exact div_le_div_of_nonneg_left hC_nn (by positivity)
              (mul_le_mul_of_nonneg_left hpow_ge (le_of_lt (Real.exp_pos _)))
        _ = C * Real.exp (-(δ * t)) := by
            rw [mul_one, mul_div_assoc, hexp_eq]
    have htotal :
        Tendsto
          (fun t : ℝ =>
            (∑ k : Fin m, (c k / (k.val.factorial : ℝ)) * t ^ k.val / t ^ (m - 1)) +
              R t / (Real.exp (x₀ * t) * t ^ (m - 1)))
          atTop
          (nhds (c ⟨m - 1, by omega⟩ / ((m - 1).factorial : ℝ) + 0)) :=
      hsum_lim.add hrem_lim
    rw [add_zero] at htotal
    refine htotal.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    unfold dominantPoleExpansion
    rw [add_div]
    congr 1
    rw [mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
  · intro hc
    exact div_pos hc (by exact_mod_cast Nat.factorial_pos (m - 1))
